From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ * i32; i32], i32)%ctype :=
  fun F =>
ALL (input_values: (@list Z)),
HoareFun ([ * i32; i32], i32)%ctype
  (fun '((_ as input), (_ as n)) =>
  (“ (1 <= ((@Zlength Z) (input_values))) ”
  &&  “ (((@Zlength Z) (input_values)) <= 2000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input_values)))) -> ((1 <= (Znth i input_values 0)) /\ ((Znth i input_values 0) <= 1000000000))) ”
  &&  “ (n = ((@Zlength Z) (input_values))) ”
  &&  (IntArray.full input n input_values )))
  (fun '((_ as input), (_ as n)) retval =>
  (“ (Spec input_values retval ) ”
  &&  (IntArray.full input n input_values )))
  F.
End solver.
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
  &&  “ (((@Zlength Z) (sorted)) = nmemb) ”
  &&  (IntArray.full base nmemb sorted )))
  F.
End qsort.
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
Module cmp_int.
Definition default : naive_C_Rules.Spec ([ * void;  * void], i32)%ctype :=
  fun F =>
ALL (vx: Z),
ALL (vy: Z),
HoareFun ([ * void;  * void], i32)%ctype
  (fun '((_ as x), (_ as y)) =>
  (((x) # Int  |-> vx)
  **  ((y) # Int  |-> vy)))
  (fun '((_ as x), (_ as y)) retval =>
  (“ (CompareResult vx vy retval ) ”
  &&  ((x) # Int  |-> vx)
  **  ((y) # Int  |-> vy)))
  F.
End cmp_int.
Module lcm_cap.
Definition default : naive_C_Rules.Spec ([i64; i64; i64], i64)%ctype :=
  fun F =>
HoareFun ([i64; i64; i64], i64)%ctype
  (fun '((_ as a), ((_ as b), (_ as cap))) =>
  (“ (1 <= cap) ”
  &&  “ (cap <= 1000000000) ”
  &&  “ (1 <= a) ”
  &&  “ (a <= (cap + 1 )) ”
  &&  “ (1 <= b) ”
  &&  “ (b <= cap) ”
  &&  emp))
  (fun '((_ as a), ((_ as b), (_ as cap))) retval =>
  (“ (1 <= retval) ”
  &&  “ (retval <= (cap + 1 )) ”
  &&  “ (LcmCapValue a b cap retval ) ”
  &&  emp))
  F.
End lcm_cap.
Module gcdll.
Definition default : naive_C_Rules.Spec ([i64; i64], i64)%ctype :=
  fun F =>
HoareFun ([i64; i64], i64)%ctype
  (fun '((_ as a), (_ as b)) =>
  (“ (1 <= a) ”
  &&  “ (a <= 1000000001) ”
  &&  “ (1 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  emp))
  (fun '((_ as a), (_ as b)) retval =>
  (“ (retval = (GcdValue (a) (b))) ”
  &&  emp))
  F.
End gcdll.
End Specs.

Module FnPtrSpec.
Module solver.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End solver.
Module qsort.
Definition default : Assertion :=
  func_ptr_spec ( &( "qsort" ) ) Specs.qsort.default.
End qsort.
Module free.
Definition free_int : Assertion :=
  func_ptr_spec ( &( "free" ) ) Specs.free.free_int.
End free.
Module malloc.
Definition malloc_int : Assertion :=
  func_ptr_spec ( &( "malloc" ) ) Specs.malloc.malloc_int.
End malloc.
Module cmp_int.
Definition default : Assertion :=
  func_ptr_spec ( &( "cmp_int" ) ) Specs.cmp_int.default.
End cmp_int.
Module lcm_cap.
Definition default : Assertion :=
  func_ptr_spec ( &( "lcm_cap" ) ) Specs.lcm_cap.default.
End lcm_cap.
Module gcdll.
Definition default : Assertion :=
  func_ptr_spec ( &( "gcdll" ) ) Specs.gcdll.default.
End gcdll.
End FnPtrSpec.

(*----- Function gcdll -----*)

Definition gcdll_safety_wit_1 :=
forall (a: Z) (b: Z) (a_2: Z) (b_2: Z)  (PreH1 : (1 <= a_2)) (PreH2 : (a_2 <= 1000000001)) (PreH3 : (0 <= b_2)) (PreH4 : (b_2 <= 1000000000)) (PreH5 : ((GcdValue (a_2) (b_2)) = (GcdValue (a) (b)))) (PreH6 : (b_2 <> 0)),
  ((( &( "t" ) )) # Int64  |->_)
  **  ((( &( "a" ) )) # Int64  |-> a_2)
  **  ((( &( "b" ) )) # Int64  |-> b_2)
|--
  “ ((a_2 <> (INT64_MIN)) \/ (b_2 <> (-1))) ”
  &&  “ (b_2 <> 0) ”
.

Definition gcdll_entail_wit_1 :=
forall (a: Z) (b: Z)  (PreH1 : (1 <= a)) (PreH2 : (a <= 1000000001)) (PreH3 : (1 <= b)) (PreH4 : (b <= 1000000000)),
  TT && emp 
|--
  “ (1 <= a) ”
  &&  “ (a <= 1000000001) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  “ ((GcdValue (a) (b)) = (GcdValue (a) (b))) ”
  &&  emp
.

Definition gcdll_entail_wit_2 :=
(
forall (a: Z) (b: Z) (a_2: Z) (b_2: Z)  (PreH1 : (1 <= a_2)) (PreH2 : (a_2 <= 1000000001)) (PreH3 : (0 <= b_2)) (PreH4 : (b_2 <= 1000000000)) (PreH5 : ((GcdValue (a_2) (b_2)) = (GcdValue (a) (b)))) (PreH6 : (b_2 <> 0)),
  TT && emp 
|--
  “ (1 <= b_2) ”
  &&  “ (b_2 <= 1000000001) ”
  &&  “ (0 <= (a_2 % ( b_2 ) )) ”
  &&  “ ((a_2 % ( b_2 ) ) <= 1000000000) ”
  &&  “ ((GcdValue (b_2) ((a_2 % ( b_2 ) ))) = (GcdValue (a) (b))) ”
  &&  emp
) \/
(
forall (a: Z) (b: Z) (a_2: Z) (b_2: Z)  (PreH1 : (1 <= a_2)) (PreH2 : (a_2 <= 1000000001)) (PreH3 : (0 <= b_2)) (PreH4 : (b_2 <= 1000000000)) (PreH5 : ((GcdValue (a_2) (b_2)) = (GcdValue (a) (b)))) (PreH6 : (b_2 <> 0)),
  TT && emp 
|--
  “ ((GcdValue (b_2) ((a_2 % ( b_2 ) ))) = (GcdValue (a) (b))) ”
  &&  “ ((a_2 % ( b_2 ) ) <= 1000000000) ”
  &&  “ (0 <= (a_2 % ( b_2 ) )) ”
  &&  emp
).

Definition gcdll_entail_wit_2_split_goal_1 :=
forall (a: Z) (b: Z) (a_2: Z) (b_2: Z)  (PreH1 : (1 <= a_2)) (PreH2 : (a_2 <= 1000000001)) (PreH3 : (0 <= b_2)) (PreH4 : (b_2 <= 1000000000)) (PreH5 : ((GcdValue (a_2) (b_2)) = (GcdValue (a) (b)))) (PreH6 : (b_2 <> 0)),
  ((GcdValue (b_2) ((a_2 % ( b_2 ) ))) = (GcdValue (a) (b)))
.

Definition gcdll_entail_wit_2_split_goal_2 :=
forall (a: Z) (b: Z) (a_2: Z) (b_2: Z)  (PreH1 : (1 <= a_2)) (PreH2 : (a_2 <= 1000000001)) (PreH3 : (0 <= b_2)) (PreH4 : (b_2 <= 1000000000)) (PreH5 : ((GcdValue (a_2) (b_2)) = (GcdValue (a) (b)))) (PreH6 : (b_2 <> 0)),
  ((a_2 % ( b_2 ) ) <= 1000000000)
.

Definition gcdll_entail_wit_2_split_goal_3 :=
forall (a: Z) (b: Z) (a_2: Z) (b_2: Z)  (PreH1 : (1 <= a_2)) (PreH2 : (a_2 <= 1000000001)) (PreH3 : (0 <= b_2)) (PreH4 : (b_2 <= 1000000000)) (PreH5 : ((GcdValue (a_2) (b_2)) = (GcdValue (a) (b)))) (PreH6 : (b_2 <> 0)),
  (0 <= (a_2 % ( b_2 ) ))
.

Definition gcdll_return_wit_1 :=
(
forall (a: Z) (b: Z) (a_2: Z) (b_2: Z)  (PreH1 : (1 <= a_2)) (PreH2 : (a_2 <= 1000000001)) (PreH3 : (0 <= b_2)) (PreH4 : (b_2 <= 1000000000)) (PreH5 : ((GcdValue (a_2) (b_2)) = (GcdValue (a) (b)))) (PreH6 : (b_2 = 0)),
  TT && emp 
|--
  “ (a_2 = (GcdValue (a) (b))) ”
  &&  emp
) \/
(
forall (a: Z) (b: Z) (a_2: Z) (b_2: Z)  (PreH1 : (1 <= a_2)) (PreH2 : (a_2 <= 1000000001)) (PreH3 : (0 <= b_2)) (PreH4 : (b_2 <= 1000000000)) (PreH5 : ((GcdValue (a_2) (b_2)) = (GcdValue (a) (b)))) (PreH6 : (b_2 = 0)),
  TT && emp 
|--
  “ (a_2 = (GcdValue (a) (b))) ”
  &&  emp
).

Definition gcdll_return_wit_1_split_goal_1 :=
forall (a: Z) (b: Z) (a_2: Z) (b_2: Z)  (PreH1 : (1 <= a_2)) (PreH2 : (a_2 <= 1000000001)) (PreH3 : (0 <= b_2)) (PreH4 : (b_2 <= 1000000000)) (PreH5 : ((GcdValue (a_2) (b_2)) = (GcdValue (a) (b)))) (PreH6 : (b_2 = 0)),
  (a_2 = (GcdValue (a) (b)))
.

(*----- Function lcm_cap -----*)

Definition lcm_cap_safety_wit_1 :=
forall (a: Z) (b: Z) (cap: Z) (g: Z)  (PreH1 : (1 <= cap)) (PreH2 : (cap <= 1000000000)) (PreH3 : (1 <= a)) (PreH4 : (a <= (cap + 1 ))) (PreH5 : (1 <= b)) (PreH6 : (b <= cap)) (PreH7 : (g = (GcdValue (a) (b)))) (PreH8 : (1 <= g)) (PreH9 : (g <= b)),
  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "cap" ) )) # Int64  |-> cap)
  **  ((( &( "g" ) )) # Int64  |-> g)
|--
  “ ((cap <> (INT64_MIN)) \/ (b <> (-1))) ”
  &&  “ (b <> 0) ”
.

Definition lcm_cap_safety_wit_2 :=
forall (a: Z) (b: Z) (cap: Z) (g: Z)  (PreH1 : (1 <= cap)) (PreH2 : (cap <= 1000000000)) (PreH3 : (1 <= a)) (PreH4 : (a <= (cap + 1 ))) (PreH5 : (1 <= b)) (PreH6 : (b <= cap)) (PreH7 : (g = (GcdValue (a) (b)))) (PreH8 : (1 <= g)) (PreH9 : (g <= b)),
  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "cap" ) )) # Int64  |-> cap)
  **  ((( &( "g" ) )) # Int64  |-> g)
|--
  “ ((a <> (INT64_MIN)) \/ (g <> (-1))) ”
  &&  “ (g <> 0) ”
.

Definition lcm_cap_safety_wit_3 :=
forall (a: Z) (b: Z) (cap: Z) (g: Z)  (PreH1 : ((a ÷ g ) > (cap ÷ b ))) (PreH2 : (1 <= cap)) (PreH3 : (cap <= 1000000000)) (PreH4 : (1 <= a)) (PreH5 : (a <= (cap + 1 ))) (PreH6 : (1 <= b)) (PreH7 : (b <= cap)) (PreH8 : (g = (GcdValue (a) (b)))) (PreH9 : (1 <= g)) (PreH10 : (g <= b)),
  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "cap" ) )) # Int64  |-> cap)
  **  ((( &( "g" ) )) # Int64  |-> g)
|--
  “ ((cap + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (cap + 1 )) ”
.

Definition lcm_cap_safety_wit_4 :=
forall (a: Z) (b: Z) (cap: Z) (g: Z)  (PreH1 : ((a ÷ g ) > (cap ÷ b ))) (PreH2 : (1 <= cap)) (PreH3 : (cap <= 1000000000)) (PreH4 : (1 <= a)) (PreH5 : (a <= (cap + 1 ))) (PreH6 : (1 <= b)) (PreH7 : (b <= cap)) (PreH8 : (g = (GcdValue (a) (b)))) (PreH9 : (1 <= g)) (PreH10 : (g <= b)),
  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "cap" ) )) # Int64  |-> cap)
  **  ((( &( "g" ) )) # Int64  |-> g)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition lcm_cap_safety_wit_5 :=
(
forall (a: Z) (b: Z) (cap: Z) (g: Z)  (PreH1 : ((a ÷ g ) <= (cap ÷ b ))) (PreH2 : (1 <= cap)) (PreH3 : (cap <= 1000000000)) (PreH4 : (1 <= a)) (PreH5 : (a <= (cap + 1 ))) (PreH6 : (1 <= b)) (PreH7 : (b <= cap)) (PreH8 : (g = (GcdValue (a) (b)))) (PreH9 : (1 <= g)) (PreH10 : (g <= b)),
  ((( &( "x" ) )) # Int64  |->_)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "cap" ) )) # Int64  |-> cap)
  **  ((( &( "g" ) )) # Int64  |-> g)
|--
  “ (((a ÷ g ) * b ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((a ÷ g ) * b )) ”
) \/
(
forall (a: Z) (b: Z) (cap: Z) (g: Z)  (PreH1 : ((a ÷ g ) <= (cap ÷ b ))) (PreH2 : (1 <= cap)) (PreH3 : (cap <= 1000000000)) (PreH4 : (1 <= a)) (PreH5 : (a <= (cap + 1 ))) (PreH6 : (1 <= b)) (PreH7 : (b <= cap)) (PreH8 : (g = (GcdValue (a) (b)))) (PreH9 : (1 <= g)) (PreH10 : (g <= b)),
  ((( &( "x" ) )) # Int64  |->_)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "cap" ) )) # Int64  |-> cap)
  **  ((( &( "g" ) )) # Int64  |-> g)
|--
  “ (((a ÷ g ) * b ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((a ÷ g ) * b )) ”
).

Definition lcm_cap_safety_wit_5_split_goal_1 :=
forall (a: Z) (b: Z) (cap: Z) (g: Z)  (PreH1 : ((a ÷ g ) <= (cap ÷ b ))) (PreH2 : (1 <= cap)) (PreH3 : (cap <= 1000000000)) (PreH4 : (1 <= a)) (PreH5 : (a <= (cap + 1 ))) (PreH6 : (1 <= b)) (PreH7 : (b <= cap)) (PreH8 : (g = (GcdValue (a) (b)))) (PreH9 : (1 <= g)) (PreH10 : (g <= b)),
  ((( &( "x" ) )) # Int64  |->_)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "cap" ) )) # Int64  |-> cap)
  **  ((( &( "g" ) )) # Int64  |-> g)
|--
  “ (((a ÷ g ) * b ) <= INT64_MAX) ”
.

Definition lcm_cap_safety_wit_5_split_goal_2 :=
forall (a: Z) (b: Z) (cap: Z) (g: Z)  (PreH1 : ((a ÷ g ) <= (cap ÷ b ))) (PreH2 : (1 <= cap)) (PreH3 : (cap <= 1000000000)) (PreH4 : (1 <= a)) (PreH5 : (a <= (cap + 1 ))) (PreH6 : (1 <= b)) (PreH7 : (b <= cap)) (PreH8 : (g = (GcdValue (a) (b)))) (PreH9 : (1 <= g)) (PreH10 : (g <= b)),
  ((( &( "x" ) )) # Int64  |->_)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "cap" ) )) # Int64  |-> cap)
  **  ((( &( "g" ) )) # Int64  |-> g)
|--
  “ ((INT64_MIN) <= ((a ÷ g ) * b )) ”
.

Definition lcm_cap_safety_wit_6 :=
forall (a: Z) (b: Z) (cap: Z) (g: Z)  (PreH1 : ((a ÷ g ) <= (cap ÷ b ))) (PreH2 : (1 <= cap)) (PreH3 : (cap <= 1000000000)) (PreH4 : (1 <= a)) (PreH5 : (a <= (cap + 1 ))) (PreH6 : (1 <= b)) (PreH7 : (b <= cap)) (PreH8 : (g = (GcdValue (a) (b)))) (PreH9 : (1 <= g)) (PreH10 : (g <= b)),
  ((( &( "x" ) )) # Int64  |->_)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "cap" ) )) # Int64  |-> cap)
  **  ((( &( "g" ) )) # Int64  |-> g)
|--
  “ ((a <> (INT64_MIN)) \/ (g <> (-1))) ”
  &&  “ (g <> 0) ”
.

Definition lcm_cap_safety_wit_7 :=
forall (a: Z) (b: Z) (cap: Z) (g: Z)  (PreH1 : (((a ÷ g ) * b ) > cap)) (PreH2 : ((a ÷ g ) <= (cap ÷ b ))) (PreH3 : (1 <= cap)) (PreH4 : (cap <= 1000000000)) (PreH5 : (1 <= a)) (PreH6 : (a <= (cap + 1 ))) (PreH7 : (1 <= b)) (PreH8 : (b <= cap)) (PreH9 : (g = (GcdValue (a) (b)))) (PreH10 : (1 <= g)) (PreH11 : (g <= b)),
  ((( &( "x" ) )) # Int64  |-> ((a ÷ g ) * b ))
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "cap" ) )) # Int64  |-> cap)
  **  ((( &( "g" ) )) # Int64  |-> g)
|--
  “ ((cap + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (cap + 1 )) ”
.

Definition lcm_cap_safety_wit_8 :=
forall (a: Z) (b: Z) (cap: Z) (g: Z)  (PreH1 : (((a ÷ g ) * b ) > cap)) (PreH2 : ((a ÷ g ) <= (cap ÷ b ))) (PreH3 : (1 <= cap)) (PreH4 : (cap <= 1000000000)) (PreH5 : (1 <= a)) (PreH6 : (a <= (cap + 1 ))) (PreH7 : (1 <= b)) (PreH8 : (b <= cap)) (PreH9 : (g = (GcdValue (a) (b)))) (PreH10 : (1 <= g)) (PreH11 : (g <= b)),
  ((( &( "x" ) )) # Int64  |-> ((a ÷ g ) * b ))
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "cap" ) )) # Int64  |-> cap)
  **  ((( &( "g" ) )) # Int64  |-> g)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition lcm_cap_entail_wit_1 :=
(
forall (a: Z) (b: Z) (cap: Z) (retval: Z)  (PreH1 : (retval = (GcdValue (a) (b)))) (PreH2 : (1 <= cap)) (PreH3 : (cap <= 1000000000)) (PreH4 : (1 <= a)) (PreH5 : (a <= (cap + 1 ))) (PreH6 : (1 <= b)) (PreH7 : (b <= cap)),
  TT && emp 
|--
  “ (1 <= cap) ”
  &&  “ (cap <= 1000000000) ”
  &&  “ (1 <= a) ”
  &&  “ (a <= (cap + 1 )) ”
  &&  “ (1 <= b) ”
  &&  “ (b <= cap) ”
  &&  “ (retval = (GcdValue (a) (b))) ”
  &&  “ (1 <= retval) ”
  &&  “ (retval <= b) ”
  &&  emp
) \/
(
forall (a: Z) (b: Z) (cap: Z) (retval: Z)  (PreH1 : (retval = (GcdValue (a) (b)))) (PreH2 : (1 <= cap)) (PreH3 : (cap <= 1000000000)) (PreH4 : (1 <= a)) (PreH5 : (a <= (cap + 1 ))) (PreH6 : (1 <= b)) (PreH7 : (b <= cap)),
  TT && emp 
|--
  “ (retval <= b) ”
  &&  “ (1 <= retval) ”
  &&  emp
).

Definition lcm_cap_entail_wit_1_split_goal_1 :=
forall (a: Z) (b: Z) (cap: Z) (retval: Z)  (PreH1 : (retval = (GcdValue (a) (b)))) (PreH2 : (1 <= cap)) (PreH3 : (cap <= 1000000000)) (PreH4 : (1 <= a)) (PreH5 : (a <= (cap + 1 ))) (PreH6 : (1 <= b)) (PreH7 : (b <= cap)),
  (retval <= b)
.

Definition lcm_cap_entail_wit_1_split_goal_2 :=
forall (a: Z) (b: Z) (cap: Z) (retval: Z)  (PreH1 : (retval = (GcdValue (a) (b)))) (PreH2 : (1 <= cap)) (PreH3 : (cap <= 1000000000)) (PreH4 : (1 <= a)) (PreH5 : (a <= (cap + 1 ))) (PreH6 : (1 <= b)) (PreH7 : (b <= cap)),
  (1 <= retval)
.

Definition lcm_cap_return_wit_1 :=
(
forall (a: Z) (b: Z) (cap: Z) (g: Z)  (PreH1 : (((a ÷ g ) * b ) > cap)) (PreH2 : ((a ÷ g ) <= (cap ÷ b ))) (PreH3 : (1 <= cap)) (PreH4 : (cap <= 1000000000)) (PreH5 : (1 <= a)) (PreH6 : (a <= (cap + 1 ))) (PreH7 : (1 <= b)) (PreH8 : (b <= cap)) (PreH9 : (g = (GcdValue (a) (b)))) (PreH10 : (1 <= g)) (PreH11 : (g <= b)),
  TT && emp 
|--
  “ (1 <= (cap + 1 )) ”
  &&  “ ((cap + 1 ) <= (cap + 1 )) ”
  &&  “ (LcmCapValue a b cap (cap + 1 ) ) ”
  &&  emp
) \/
(
forall (a: Z) (b: Z) (cap: Z) (g: Z)  (PreH1 : (((a ÷ g ) * b ) > cap)) (PreH2 : ((a ÷ g ) <= (cap ÷ b ))) (PreH3 : (1 <= cap)) (PreH4 : (cap <= 1000000000)) (PreH5 : (1 <= a)) (PreH6 : (a <= (cap + 1 ))) (PreH7 : (1 <= b)) (PreH8 : (b <= cap)) (PreH9 : (g = (GcdValue (a) (b)))) (PreH10 : (1 <= g)) (PreH11 : (g <= b)),
  TT && emp 
|--
  “ (LcmCapValue a b cap (cap + 1 ) ) ”
  &&  emp
).

Definition lcm_cap_return_wit_1_split_goal_1 :=
forall (a: Z) (b: Z) (cap: Z) (g: Z)  (PreH1 : (((a ÷ g ) * b ) > cap)) (PreH2 : ((a ÷ g ) <= (cap ÷ b ))) (PreH3 : (1 <= cap)) (PreH4 : (cap <= 1000000000)) (PreH5 : (1 <= a)) (PreH6 : (a <= (cap + 1 ))) (PreH7 : (1 <= b)) (PreH8 : (b <= cap)) (PreH9 : (g = (GcdValue (a) (b)))) (PreH10 : (1 <= g)) (PreH11 : (g <= b)),
  (LcmCapValue a b cap (cap + 1 ) )
.

Definition lcm_cap_return_wit_2 :=
(
forall (a: Z) (b: Z) (cap: Z) (g: Z)  (PreH1 : (((a ÷ g ) * b ) <= cap)) (PreH2 : ((a ÷ g ) <= (cap ÷ b ))) (PreH3 : (1 <= cap)) (PreH4 : (cap <= 1000000000)) (PreH5 : (1 <= a)) (PreH6 : (a <= (cap + 1 ))) (PreH7 : (1 <= b)) (PreH8 : (b <= cap)) (PreH9 : (g = (GcdValue (a) (b)))) (PreH10 : (1 <= g)) (PreH11 : (g <= b)),
  TT && emp 
|--
  “ (1 <= ((a ÷ g ) * b )) ”
  &&  “ (((a ÷ g ) * b ) <= (cap + 1 )) ”
  &&  “ (LcmCapValue a b cap ((a ÷ g ) * b ) ) ”
  &&  emp
) \/
(
forall (a: Z) (b: Z) (cap: Z) (g: Z)  (PreH1 : (((a ÷ g ) * b ) <= cap)) (PreH2 : ((a ÷ g ) <= (cap ÷ b ))) (PreH3 : (1 <= cap)) (PreH4 : (cap <= 1000000000)) (PreH5 : (1 <= a)) (PreH6 : (a <= (cap + 1 ))) (PreH7 : (1 <= b)) (PreH8 : (b <= cap)) (PreH9 : (g = (GcdValue (a) (b)))) (PreH10 : (1 <= g)) (PreH11 : (g <= b)),
  TT && emp 
|--
  “ (LcmCapValue a b cap ((a ÷ g ) * b ) ) ”
  &&  “ (1 <= ((a ÷ g ) * b )) ”
  &&  emp
).

Definition lcm_cap_return_wit_2_split_goal_1 :=
forall (a: Z) (b: Z) (cap: Z) (g: Z)  (PreH1 : (((a ÷ g ) * b ) <= cap)) (PreH2 : ((a ÷ g ) <= (cap ÷ b ))) (PreH3 : (1 <= cap)) (PreH4 : (cap <= 1000000000)) (PreH5 : (1 <= a)) (PreH6 : (a <= (cap + 1 ))) (PreH7 : (1 <= b)) (PreH8 : (b <= cap)) (PreH9 : (g = (GcdValue (a) (b)))) (PreH10 : (1 <= g)) (PreH11 : (g <= b)),
  (LcmCapValue a b cap ((a ÷ g ) * b ) )
.

Definition lcm_cap_return_wit_2_split_goal_2 :=
forall (a: Z) (b: Z) (cap: Z) (g: Z)  (PreH1 : (((a ÷ g ) * b ) <= cap)) (PreH2 : ((a ÷ g ) <= (cap ÷ b ))) (PreH3 : (1 <= cap)) (PreH4 : (cap <= 1000000000)) (PreH5 : (1 <= a)) (PreH6 : (a <= (cap + 1 ))) (PreH7 : (1 <= b)) (PreH8 : (b <= cap)) (PreH9 : (g = (GcdValue (a) (b)))) (PreH10 : (1 <= g)) (PreH11 : (g <= b)),
  (1 <= ((a ÷ g ) * b ))
.

Definition lcm_cap_return_wit_3 :=
(
forall (a: Z) (b: Z) (cap: Z) (g: Z)  (PreH1 : ((a ÷ g ) > (cap ÷ b ))) (PreH2 : (1 <= cap)) (PreH3 : (cap <= 1000000000)) (PreH4 : (1 <= a)) (PreH5 : (a <= (cap + 1 ))) (PreH6 : (1 <= b)) (PreH7 : (b <= cap)) (PreH8 : (g = (GcdValue (a) (b)))) (PreH9 : (1 <= g)) (PreH10 : (g <= b)),
  TT && emp 
|--
  “ (1 <= (cap + 1 )) ”
  &&  “ ((cap + 1 ) <= (cap + 1 )) ”
  &&  “ (LcmCapValue a b cap (cap + 1 ) ) ”
  &&  emp
) \/
(
forall (a: Z) (b: Z) (cap: Z) (g: Z)  (PreH1 : ((a ÷ g ) > (cap ÷ b ))) (PreH2 : (1 <= cap)) (PreH3 : (cap <= 1000000000)) (PreH4 : (1 <= a)) (PreH5 : (a <= (cap + 1 ))) (PreH6 : (1 <= b)) (PreH7 : (b <= cap)) (PreH8 : (g = (GcdValue (a) (b)))) (PreH9 : (1 <= g)) (PreH10 : (g <= b)),
  TT && emp 
|--
  “ (LcmCapValue a b cap (cap + 1 ) ) ”
  &&  emp
).

Definition lcm_cap_return_wit_3_split_goal_1 :=
forall (a: Z) (b: Z) (cap: Z) (g: Z)  (PreH1 : ((a ÷ g ) > (cap ÷ b ))) (PreH2 : (1 <= cap)) (PreH3 : (cap <= 1000000000)) (PreH4 : (1 <= a)) (PreH5 : (a <= (cap + 1 ))) (PreH6 : (1 <= b)) (PreH7 : (b <= cap)) (PreH8 : (g = (GcdValue (a) (b)))) (PreH9 : (1 <= g)) (PreH10 : (g <= b)),
  (LcmCapValue a b cap (cap + 1 ) )
.

Definition lcm_cap_partial_solve_wit_1 :=
forall (a: Z) (b: Z) (cap: Z)  (PreH1 : (1 <= cap)) (PreH2 : (cap <= 1000000000)) (PreH3 : (1 <= a)) (PreH4 : (a <= (cap + 1 ))) (PreH5 : (1 <= b)) (PreH6 : (b <= cap)),
  TT && emp 
|--
  “ (1 <= a) ”
  &&  “ (a <= 1000000001) ”
  &&  “ (1 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  “ (1 <= cap) ”
  &&  “ (cap <= 1000000000) ”
  &&  “ (1 <= a) ”
  &&  “ (a <= (cap + 1 )) ”
  &&  “ (1 <= b) ”
  &&  “ (b <= cap) ”
  &&  emp
.

(*----- Function cmp_int -----*)

Definition cmp_int_safety_wit_1 :=
forall (vx: Z) (vy: Z) (x: Z) (y: Z)  (PreH1 : (vx >= vy)) (PreH2 : (vx > vy)),
  ((( &( "b" ) )) # Int  |-> vy)
  **  ((( &( "a" ) )) # Int  |-> vx)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((x) # Int  |-> vx)
  **  ((y) # Int  |-> vy)
|--
  “ ((1 - 0 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (1 - 0 )) ”
.

Definition cmp_int_safety_wit_2 :=
forall (vx: Z) (vy: Z) (x: Z) (y: Z)  (PreH1 : (vx < vy)) (PreH2 : (vx <= vy)),
  ((( &( "b" ) )) # Int  |-> vy)
  **  ((( &( "a" ) )) # Int  |-> vx)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((x) # Int  |-> vx)
  **  ((y) # Int  |-> vy)
|--
  “ ((0 - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (0 - 1 )) ”
.

Definition cmp_int_safety_wit_3 :=
forall (vx: Z) (vy: Z) (x: Z) (y: Z)  (PreH1 : (vx >= vy)) (PreH2 : (vx <= vy)),
  ((( &( "b" ) )) # Int  |-> vy)
  **  ((( &( "a" ) )) # Int  |-> vx)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((x) # Int  |-> vx)
  **  ((y) # Int  |-> vy)
|--
  “ ((0 - 0 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (0 - 0 )) ”
.

Definition cmp_int_safety_wit_4 :=
forall (vx: Z) (vy: Z) (x: Z) (y: Z)  (PreH1 : (vx < vy)) (PreH2 : (vx > vy)),
  ((( &( "b" ) )) # Int  |-> vy)
  **  ((( &( "a" ) )) # Int  |-> vx)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((x) # Int  |-> vx)
  **  ((y) # Int  |-> vy)
|--
  “ False ”
.

Definition cmp_int_return_wit_1 :=
(
forall (vx: Z) (vy: Z) (x: Z) (y: Z)  (PreH1 : (vx >= vy)) (PreH2 : (vx <= vy)),
  ((x) # Int  |-> vx)
  **  ((y) # Int  |-> vy)
|--
  “ (CompareResult vx vy (0 - 0 ) ) ”
  &&  ((x) # Int  |-> vx)
  **  ((y) # Int  |-> vy)
) \/
(
forall (vx: Z) (vy: Z)  (PreH1 : (vx >= vy)) (PreH2 : (vx <= vy)),
  TT && emp 
|--
  “ (CompareResult vx vy (0 - 0 ) ) ”
  &&  emp
).

Definition cmp_int_return_wit_1_split_goal_1 :=
forall (vx: Z) (vy: Z)  (PreH1 : (vx >= vy)) (PreH2 : (vx <= vy)),
  (CompareResult vx vy (0 - 0 ) )
.

Definition cmp_int_return_wit_2 :=
(
forall (vx: Z) (vy: Z) (x: Z) (y: Z)  (PreH1 : (vx < vy)) (PreH2 : (vx <= vy)),
  ((x) # Int  |-> vx)
  **  ((y) # Int  |-> vy)
|--
  “ (CompareResult vx vy (0 - 1 ) ) ”
  &&  ((x) # Int  |-> vx)
  **  ((y) # Int  |-> vy)
) \/
(
forall (vx: Z) (vy: Z)  (PreH1 : (vx < vy)) (PreH2 : (vx <= vy)),
  TT && emp 
|--
  “ (CompareResult vx vy (0 - 1 ) ) ”
  &&  emp
).

Definition cmp_int_return_wit_2_split_goal_1 :=
forall (vx: Z) (vy: Z)  (PreH1 : (vx < vy)) (PreH2 : (vx <= vy)),
  (CompareResult vx vy (0 - 1 ) )
.

Definition cmp_int_return_wit_3 :=
(
forall (vx: Z) (vy: Z) (x: Z) (y: Z)  (PreH1 : (vx >= vy)) (PreH2 : (vx > vy)),
  ((x) # Int  |-> vx)
  **  ((y) # Int  |-> vy)
|--
  “ (CompareResult vx vy (1 - 0 ) ) ”
  &&  ((x) # Int  |-> vx)
  **  ((y) # Int  |-> vy)
) \/
(
forall (vx: Z) (vy: Z)  (PreH1 : (vx >= vy)) (PreH2 : (vx > vy)),
  TT && emp 
|--
  “ (CompareResult vx vy (1 - 0 ) ) ”
  &&  emp
).

Definition cmp_int_return_wit_3_split_goal_1 :=
forall (vx: Z) (vy: Z)  (PreH1 : (vx >= vy)) (PreH2 : (vx > vy)),
  (CompareResult vx vy (1 - 0 ) )
.

(*----- Function solver -----*)

Definition solver_safety_wit_1 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (original = input_values)) (PreH3 : (n = ((@Zlength Z) (original)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  ((( &( "mx" ) )) # Int  |->_)
  **  (IntArray.undef_full retval n )
  **  ((( &( "a" ) )) # Ptr  |-> retval)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full input n original )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (original = input_values)) (PreH3 : (n = ((@Zlength Z) (original)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  ((( &( "all" ) )) # Int64  |->_)
  **  ((( &( "mx" ) )) # Int  |-> 0)
  **  (IntArray.undef_full retval n )
  **  ((( &( "a" ) )) # Ptr  |-> retval)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full input n original )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_3 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (original = input_values)) (PreH3 : (n = ((@Zlength Z) (original)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "all" ) )) # Int64  |-> 1)
  **  ((( &( "mx" ) )) # Int  |-> 0)
  **  (IntArray.undef_full retval n )
  **  ((( &( "a" ) )) # Ptr  |-> retval)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full input n original )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_4 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (retval: Z) (copied: (@list Z)) (a: Z) (i: Z) (mx: Z)  (PreH1 : ((Znth (i - 0 ) ((@app Z) (copied) (((@cons Z) ((Znth i original 0)) ((@nil Z))))) 0) > mx)) (PreH2 : (i < n)) (PreH3 : (a <> 0)) (PreH4 : (n = ((@Zlength Z) (original)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= mx)) (PreH11 : (mx <= 1000000000)) (PreH12 : (CopyMaxState original copied i mx )) (PreH13 : (retval <> 0)) (PreH14 : (original = input_values)) (PreH15 : (n = ((@Zlength Z) (original)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 2000)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  (IntArray.seg a 0 (i + 1 ) ((@app Z) (copied) (((@cons Z) ((Znth i original 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg a (i + 1 ) n )
  **  (IntArray.full input n original )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "mx" ) )) # Int  |-> (Znth (i - 0 ) ((@app Z) (copied) (((@cons Z) ((Znth i original 0)) ((@nil Z))))) 0))
  **  ((( &( "all" ) )) # Int64  |-> 1)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_5 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (retval: Z) (copied: (@list Z)) (a: Z) (i: Z) (mx: Z)  (PreH1 : ((Znth (i - 0 ) ((@app Z) (copied) (((@cons Z) ((Znth i original 0)) ((@nil Z))))) 0) > mx)) (PreH2 : (i < n)) (PreH3 : (a <> 0)) (PreH4 : (n = ((@Zlength Z) (original)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= mx)) (PreH11 : (mx <= 1000000000)) (PreH12 : (CopyMaxState original copied i mx )) (PreH13 : (retval <> 0)) (PreH14 : (original = input_values)) (PreH15 : (n = ((@Zlength Z) (original)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 2000)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  (IntArray.seg a 0 (i + 1 ) ((@app Z) (copied) (((@cons Z) ((Znth i original 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg a (i + 1 ) n )
  **  (IntArray.full input n original )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "mx" ) )) # Int  |-> (Znth (i - 0 ) ((@app Z) (copied) (((@cons Z) ((Znth i original 0)) ((@nil Z))))) 0))
  **  ((( &( "all" ) )) # Int64  |-> 1)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_6 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (retval: Z) (copied: (@list Z)) (a: Z) (i: Z) (mx: Z)  (PreH1 : ((Znth (i - 0 ) ((@app Z) (copied) (((@cons Z) ((Znth i original 0)) ((@nil Z))))) 0) <= mx)) (PreH2 : (i < n)) (PreH3 : (a <> 0)) (PreH4 : (n = ((@Zlength Z) (original)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= mx)) (PreH11 : (mx <= 1000000000)) (PreH12 : (CopyMaxState original copied i mx )) (PreH13 : (retval <> 0)) (PreH14 : (original = input_values)) (PreH15 : (n = ((@Zlength Z) (original)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 2000)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  (IntArray.seg a 0 (i + 1 ) ((@app Z) (copied) (((@cons Z) ((Znth i original 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg a (i + 1 ) n )
  **  (IntArray.full input n original )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "mx" ) )) # Int  |-> mx)
  **  ((( &( "all" ) )) # Int64  |-> 1)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_7 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (retval: Z) (copied: (@list Z)) (a: Z) (i: Z) (mx: Z)  (PreH1 : ((Znth (i - 0 ) ((@app Z) (copied) (((@cons Z) ((Znth i original 0)) ((@nil Z))))) 0) <= mx)) (PreH2 : (i < n)) (PreH3 : (a <> 0)) (PreH4 : (n = ((@Zlength Z) (original)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= mx)) (PreH11 : (mx <= 1000000000)) (PreH12 : (CopyMaxState original copied i mx )) (PreH13 : (retval <> 0)) (PreH14 : (original = input_values)) (PreH15 : (n = ((@Zlength Z) (original)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 2000)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  (IntArray.seg a 0 (i + 1 ) ((@app Z) (copied) (((@cons Z) ((Znth i original 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg a (i + 1 ) n )
  **  (IntArray.full input n original )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "mx" ) )) # Int  |-> mx)
  **  ((( &( "all" ) )) # Int64  |-> 1)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_8 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (retval: Z) (a: Z) (mx: Z)  (PreH1 : (finished_i >= n)) (PreH2 : (a <> 0)) (PreH3 : (n = ((@Zlength Z) (original)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH7 : (0 <= finished_i)) (PreH8 : (finished_i <= n)) (PreH9 : (0 <= mx)) (PreH10 : (mx <= 1000000000)) (PreH11 : (CopyMaxState original copied finished_i mx )) (PreH12 : (retval <> 0)) (PreH13 : (original = input_values)) (PreH14 : (n = ((@Zlength Z) (original)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 2000)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  (IntArray.full a n copied )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "mx" ) )) # Int  |-> mx)
  **  (IntArray.full input n original )
  **  ((( &( "all" ) )) # Int64  |-> 1)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_9 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (retval_2: Z)  (PreH1 : (1 <= retval_2)) (PreH2 : (retval_2 <= (mx_2 + 1 ))) (PreH3 : (LcmCapValue all (Znth i copied 0) mx_2 retval_2 )) (PreH4 : (i < n)) (PreH5 : (a_2 <> 0)) (PreH6 : (n = ((@Zlength Z) (original)))) (PreH7 : (((@Zlength Z) (copied)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH12 : (1 <= mx_2)) (PreH13 : (mx_2 <= 1000000000)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (1 <= all)) (PreH17 : (all <= (mx_2 + 1 ))) (PreH18 : (CopyMaxState original copied n mx_2 )) (PreH19 : (LcmPrefixState copied i mx_2 all )) (PreH20 : (finished_i >= n)) (PreH21 : (a <> 0)) (PreH22 : (n = ((@Zlength Z) (original)))) (PreH23 : (1 <= n)) (PreH24 : (n <= 2000)) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH26 : (0 <= finished_i)) (PreH27 : (finished_i <= n)) (PreH28 : (0 <= mx)) (PreH29 : (mx <= 1000000000)) (PreH30 : (CopyMaxState original copied finished_i mx )) (PreH31 : (retval <> 0)) (PreH32 : (original = input_values)) (PreH33 : (n = ((@Zlength Z) (original)))) (PreH34 : (1 <= n)) (PreH35 : (n <= 2000)) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  (IntArray.full a_2 n copied )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a_2)
  **  ((( &( "mx" ) )) # Int  |-> mx_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "all" ) )) # Int64  |-> retval_2)
  **  (IntArray.full input n original )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_10 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (retval_2: Z)  (PreH1 : (1 <= retval_2)) (PreH2 : (retval_2 <= (mx_2 + 1 ))) (PreH3 : (LcmCapValue all (Znth i copied 0) mx_2 retval_2 )) (PreH4 : (i < n)) (PreH5 : (a_2 <> 0)) (PreH6 : (n = ((@Zlength Z) (original)))) (PreH7 : (((@Zlength Z) (copied)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH12 : (1 <= mx_2)) (PreH13 : (mx_2 <= 1000000000)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (1 <= all)) (PreH17 : (all <= (mx_2 + 1 ))) (PreH18 : (CopyMaxState original copied n mx_2 )) (PreH19 : (LcmPrefixState copied i mx_2 all )) (PreH20 : (finished_i >= n)) (PreH21 : (a <> 0)) (PreH22 : (n = ((@Zlength Z) (original)))) (PreH23 : (1 <= n)) (PreH24 : (n <= 2000)) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH26 : (0 <= finished_i)) (PreH27 : (finished_i <= n)) (PreH28 : (0 <= mx)) (PreH29 : (mx <= 1000000000)) (PreH30 : (CopyMaxState original copied finished_i mx )) (PreH31 : (retval <> 0)) (PreH32 : (original = input_values)) (PreH33 : (n = ((@Zlength Z) (original)))) (PreH34 : (1 <= n)) (PreH35 : (n <= 2000)) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  (IntArray.full a_2 n copied )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a_2)
  **  ((( &( "mx" ) )) # Int  |-> mx_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "all" ) )) # Int64  |-> retval_2)
  **  (IntArray.full input n original )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_11 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z)  (PreH1 : (a_2 <> 0)) (PreH2 : (n = ((@Zlength Z) (original)))) (PreH3 : (((@Zlength Z) (copied)) = n)) (PreH4 : (((@Zlength Z) (sorted)) = n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000)) (PreH7 : (1 <= all)) (PreH8 : (all <= 1000000000)) (PreH9 : (all = all)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH12 : (CopyMaxState original copied n all )) (PreH13 : (LcmPrefixState copied n all all )) (PreH14 : (Permutation copied sorted )) (PreH15 : (Permutation copied sorted )) (PreH16 : (((@Zlength Z) (sorted)) = n)) (PreH17 : (all = mx_2)) (PreH18 : (i >= n)) (PreH19 : (a_2 <> 0)) (PreH20 : (n = ((@Zlength Z) (original)))) (PreH21 : (((@Zlength Z) (copied)) = n)) (PreH22 : (1 <= n)) (PreH23 : (n <= 2000)) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH26 : (1 <= mx_2)) (PreH27 : (mx_2 <= 1000000000)) (PreH28 : (0 <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= all)) (PreH31 : (all <= (mx_2 + 1 ))) (PreH32 : (CopyMaxState original copied n mx_2 )) (PreH33 : (LcmPrefixState copied i mx_2 all )) (PreH34 : (finished_i >= n)) (PreH35 : (a <> 0)) (PreH36 : (n = ((@Zlength Z) (original)))) (PreH37 : (1 <= n)) (PreH38 : (n <= 2000)) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH40 : (0 <= finished_i)) (PreH41 : (finished_i <= n)) (PreH42 : (0 <= mx)) (PreH43 : (mx <= 1000000000)) (PreH44 : (CopyMaxState original copied finished_i mx )) (PreH45 : (retval <> 0)) (PreH46 : (original = input_values)) (PreH47 : (n = ((@Zlength Z) (original)))) (PreH48 : (1 <= n)) (PreH49 : (n <= 2000)) (PreH50 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  ((( &( "ans" ) )) # Int  |->_)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a_2)
  **  ((( &( "mx" ) )) # Int  |-> all)
  **  ((( &( "all" ) )) # Int64  |-> all)
  **  (IntArray.full input n original )
  **  (IntArray.full a_2 n sorted )
&&
(FnPtrSpec.cmp_int.default))
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_12 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z)  (PreH1 : (a_2 <> 0)) (PreH2 : (n = ((@Zlength Z) (original)))) (PreH3 : (((@Zlength Z) (copied)) = n)) (PreH4 : (((@Zlength Z) (sorted)) = n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000)) (PreH7 : (1 <= all)) (PreH8 : (all <= 1000000000)) (PreH9 : (all = all)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH12 : (CopyMaxState original copied n all )) (PreH13 : (LcmPrefixState copied n all all )) (PreH14 : (Permutation copied sorted )) (PreH15 : (Permutation copied sorted )) (PreH16 : (((@Zlength Z) (sorted)) = n)) (PreH17 : (all = mx_2)) (PreH18 : (i >= n)) (PreH19 : (a_2 <> 0)) (PreH20 : (n = ((@Zlength Z) (original)))) (PreH21 : (((@Zlength Z) (copied)) = n)) (PreH22 : (1 <= n)) (PreH23 : (n <= 2000)) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH26 : (1 <= mx_2)) (PreH27 : (mx_2 <= 1000000000)) (PreH28 : (0 <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= all)) (PreH31 : (all <= (mx_2 + 1 ))) (PreH32 : (CopyMaxState original copied n mx_2 )) (PreH33 : (LcmPrefixState copied i mx_2 all )) (PreH34 : (finished_i >= n)) (PreH35 : (a <> 0)) (PreH36 : (n = ((@Zlength Z) (original)))) (PreH37 : (1 <= n)) (PreH38 : (n <= 2000)) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH40 : (0 <= finished_i)) (PreH41 : (finished_i <= n)) (PreH42 : (0 <= mx)) (PreH43 : (mx <= 1000000000)) (PreH44 : (CopyMaxState original copied finished_i mx )) (PreH45 : (retval <> 0)) (PreH46 : (original = input_values)) (PreH47 : (n = ((@Zlength Z) (original)))) (PreH48 : (1 <= n)) (PreH49 : (n <= 2000)) (PreH50 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |-> 0)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a_2)
  **  ((( &( "mx" ) )) # Int  |-> all)
  **  ((( &( "all" ) )) # Int64  |-> all)
  **  (IntArray.full input n original )
  **  (IntArray.full a_2 n sorted )
&&
(FnPtrSpec.cmp_int.default))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_13 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z)  (PreH1 : (a_3 <> 0)) (PreH2 : (n = ((@Zlength Z) (original)))) (PreH3 : (((@Zlength Z) (copied)) = n)) (PreH4 : (((@Zlength Z) (sorted)) = n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000)) (PreH7 : (1 <= mx_3)) (PreH8 : (mx_3 <= 1000000000)) (PreH9 : (all_2 = mx_3)) (PreH10 : (1 <= q)) (PreH11 : (q <= 31624)) (PreH12 : (0 <= ans)) (PreH13 : (ans <= n)) (PreH14 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH17 : (CopyMaxState original copied n mx_3 )) (PreH18 : (LcmPrefixState copied n mx_3 all_2 )) (PreH19 : (Permutation copied sorted )) (PreH20 : (DivisorBestState original mx_3 q 0 ans )) (PreH21 : (a_2 <> 0)) (PreH22 : (n = ((@Zlength Z) (original)))) (PreH23 : (((@Zlength Z) (copied)) = n)) (PreH24 : (((@Zlength Z) (sorted)) = n)) (PreH25 : (1 <= n)) (PreH26 : (n <= 2000)) (PreH27 : (1 <= all)) (PreH28 : (all <= 1000000000)) (PreH29 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH30 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH31 : (CopyMaxState original copied n all )) (PreH32 : (LcmPrefixState copied n all all )) (PreH33 : (Permutation copied sorted )) (PreH34 : (Permutation copied sorted )) (PreH35 : (((@Zlength Z) (sorted)) = n)) (PreH36 : (all = mx_2)) (PreH37 : (i >= n)) (PreH38 : (a_2 <> 0)) (PreH39 : (n = ((@Zlength Z) (original)))) (PreH40 : (((@Zlength Z) (copied)) = n)) (PreH41 : (1 <= n)) (PreH42 : (n <= 2000)) (PreH43 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH44 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH45 : (1 <= mx_2)) (PreH46 : (mx_2 <= 1000000000)) (PreH47 : (0 <= i)) (PreH48 : (i <= n)) (PreH49 : (1 <= all)) (PreH50 : (all <= (mx_2 + 1 ))) (PreH51 : (CopyMaxState original copied n mx_2 )) (PreH52 : (LcmPrefixState copied i mx_2 all )) (PreH53 : (finished_i >= n)) (PreH54 : (a <> 0)) (PreH55 : (n = ((@Zlength Z) (original)))) (PreH56 : (1 <= n)) (PreH57 : (n <= 2000)) (PreH58 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH59 : (0 <= finished_i)) (PreH60 : (finished_i <= n)) (PreH61 : (0 <= mx)) (PreH62 : (mx <= 1000000000)) (PreH63 : (CopyMaxState original copied finished_i mx )) (PreH64 : (retval <> 0)) (PreH65 : (original = input_values)) (PreH66 : (n = ((@Zlength Z) (original)))) (PreH67 : (1 <= n)) (PreH68 : (n <= 2000)) (PreH69 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a_3)
  **  ((( &( "mx" ) )) # Int  |-> mx_3)
  **  ((( &( "all" ) )) # Int64  |-> all_2)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.full input n original )
  **  (IntArray.full a_3 n sorted )
&&
(FnPtrSpec.cmp_int.default))
|--
  “ ((q * q ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (q * q )) ”
.

Definition solver_safety_wit_14 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z)  (PreH1 : ((q * q ) <= mx_3)) (PreH2 : (a_3 <> 0)) (PreH3 : (n = ((@Zlength Z) (original)))) (PreH4 : (((@Zlength Z) (copied)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (1 <= mx_3)) (PreH9 : (mx_3 <= 1000000000)) (PreH10 : (all_2 = mx_3)) (PreH11 : (1 <= q)) (PreH12 : (q <= 31624)) (PreH13 : (0 <= ans)) (PreH14 : (ans <= n)) (PreH15 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH18 : (CopyMaxState original copied n mx_3 )) (PreH19 : (LcmPrefixState copied n mx_3 all_2 )) (PreH20 : (Permutation copied sorted )) (PreH21 : (DivisorBestState original mx_3 q 0 ans )) (PreH22 : (a_2 <> 0)) (PreH23 : (n = ((@Zlength Z) (original)))) (PreH24 : (((@Zlength Z) (copied)) = n)) (PreH25 : (((@Zlength Z) (sorted)) = n)) (PreH26 : (1 <= n)) (PreH27 : (n <= 2000)) (PreH28 : (1 <= all)) (PreH29 : (all <= 1000000000)) (PreH30 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH32 : (CopyMaxState original copied n all )) (PreH33 : (LcmPrefixState copied n all all )) (PreH34 : (Permutation copied sorted )) (PreH35 : (Permutation copied sorted )) (PreH36 : (((@Zlength Z) (sorted)) = n)) (PreH37 : (all = mx_2)) (PreH38 : (i >= n)) (PreH39 : (a_2 <> 0)) (PreH40 : (n = ((@Zlength Z) (original)))) (PreH41 : (((@Zlength Z) (copied)) = n)) (PreH42 : (1 <= n)) (PreH43 : (n <= 2000)) (PreH44 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH45 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH46 : (1 <= mx_2)) (PreH47 : (mx_2 <= 1000000000)) (PreH48 : (0 <= i)) (PreH49 : (i <= n)) (PreH50 : (1 <= all)) (PreH51 : (all <= (mx_2 + 1 ))) (PreH52 : (CopyMaxState original copied n mx_2 )) (PreH53 : (LcmPrefixState copied i mx_2 all )) (PreH54 : (finished_i >= n)) (PreH55 : (a <> 0)) (PreH56 : (n = ((@Zlength Z) (original)))) (PreH57 : (1 <= n)) (PreH58 : (n <= 2000)) (PreH59 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH60 : (0 <= finished_i)) (PreH61 : (finished_i <= n)) (PreH62 : (0 <= mx)) (PreH63 : (mx <= 1000000000)) (PreH64 : (CopyMaxState original copied finished_i mx )) (PreH65 : (retval <> 0)) (PreH66 : (original = input_values)) (PreH67 : (n = ((@Zlength Z) (original)))) (PreH68 : (1 <= n)) (PreH69 : (n <= 2000)) (PreH70 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a_3)
  **  ((( &( "mx" ) )) # Int  |-> mx_3)
  **  ((( &( "all" ) )) # Int64  |-> all_2)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.full input n original )
  **  (IntArray.full a_3 n sorted )
&&
(FnPtrSpec.cmp_int.default))
|--
  “ ((mx_3 <> (INT_MIN)) \/ (q <> (-1))) ”
  &&  “ (q <> 0) ”
.

Definition solver_safety_wit_15 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z)  (PreH1 : ((q * q ) <= mx_3)) (PreH2 : (a_3 <> 0)) (PreH3 : (n = ((@Zlength Z) (original)))) (PreH4 : (((@Zlength Z) (copied)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (1 <= mx_3)) (PreH9 : (mx_3 <= 1000000000)) (PreH10 : (all_2 = mx_3)) (PreH11 : (1 <= q)) (PreH12 : (q <= 31624)) (PreH13 : (0 <= ans)) (PreH14 : (ans <= n)) (PreH15 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH18 : (CopyMaxState original copied n mx_3 )) (PreH19 : (LcmPrefixState copied n mx_3 all_2 )) (PreH20 : (Permutation copied sorted )) (PreH21 : (DivisorBestState original mx_3 q 0 ans )) (PreH22 : (a_2 <> 0)) (PreH23 : (n = ((@Zlength Z) (original)))) (PreH24 : (((@Zlength Z) (copied)) = n)) (PreH25 : (((@Zlength Z) (sorted)) = n)) (PreH26 : (1 <= n)) (PreH27 : (n <= 2000)) (PreH28 : (1 <= all)) (PreH29 : (all <= 1000000000)) (PreH30 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH32 : (CopyMaxState original copied n all )) (PreH33 : (LcmPrefixState copied n all all )) (PreH34 : (Permutation copied sorted )) (PreH35 : (Permutation copied sorted )) (PreH36 : (((@Zlength Z) (sorted)) = n)) (PreH37 : (all = mx_2)) (PreH38 : (i >= n)) (PreH39 : (a_2 <> 0)) (PreH40 : (n = ((@Zlength Z) (original)))) (PreH41 : (((@Zlength Z) (copied)) = n)) (PreH42 : (1 <= n)) (PreH43 : (n <= 2000)) (PreH44 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH45 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH46 : (1 <= mx_2)) (PreH47 : (mx_2 <= 1000000000)) (PreH48 : (0 <= i)) (PreH49 : (i <= n)) (PreH50 : (1 <= all)) (PreH51 : (all <= (mx_2 + 1 ))) (PreH52 : (CopyMaxState original copied n mx_2 )) (PreH53 : (LcmPrefixState copied i mx_2 all )) (PreH54 : (finished_i >= n)) (PreH55 : (a <> 0)) (PreH56 : (n = ((@Zlength Z) (original)))) (PreH57 : (1 <= n)) (PreH58 : (n <= 2000)) (PreH59 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH60 : (0 <= finished_i)) (PreH61 : (finished_i <= n)) (PreH62 : (0 <= mx)) (PreH63 : (mx <= 1000000000)) (PreH64 : (CopyMaxState original copied finished_i mx )) (PreH65 : (retval <> 0)) (PreH66 : (original = input_values)) (PreH67 : (n = ((@Zlength Z) (original)))) (PreH68 : (1 <= n)) (PreH69 : (n <= 2000)) (PreH70 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a_3)
  **  ((( &( "mx" ) )) # Int  |-> mx_3)
  **  ((( &( "all" ) )) # Int64  |-> all_2)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.full input n original )
  **  (IntArray.full a_3 n sorted )
&&
(FnPtrSpec.cmp_int.default))
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_16 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z)  (PreH1 : ((mx_3 % ( q ) ) = 0)) (PreH2 : ((q * q ) <= mx_3)) (PreH3 : (a_3 <> 0)) (PreH4 : (n = ((@Zlength Z) (original)))) (PreH5 : (((@Zlength Z) (copied)) = n)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 2000)) (PreH9 : (1 <= mx_3)) (PreH10 : (mx_3 <= 1000000000)) (PreH11 : (all_2 = mx_3)) (PreH12 : (1 <= q)) (PreH13 : (q <= 31624)) (PreH14 : (0 <= ans)) (PreH15 : (ans <= n)) (PreH16 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH19 : (CopyMaxState original copied n mx_3 )) (PreH20 : (LcmPrefixState copied n mx_3 all_2 )) (PreH21 : (Permutation copied sorted )) (PreH22 : (DivisorBestState original mx_3 q 0 ans )) (PreH23 : (a_2 <> 0)) (PreH24 : (n = ((@Zlength Z) (original)))) (PreH25 : (((@Zlength Z) (copied)) = n)) (PreH26 : (((@Zlength Z) (sorted)) = n)) (PreH27 : (1 <= n)) (PreH28 : (n <= 2000)) (PreH29 : (1 <= all)) (PreH30 : (all <= 1000000000)) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH33 : (CopyMaxState original copied n all )) (PreH34 : (LcmPrefixState copied n all all )) (PreH35 : (Permutation copied sorted )) (PreH36 : (Permutation copied sorted )) (PreH37 : (((@Zlength Z) (sorted)) = n)) (PreH38 : (all = mx_2)) (PreH39 : (i >= n)) (PreH40 : (a_2 <> 0)) (PreH41 : (n = ((@Zlength Z) (original)))) (PreH42 : (((@Zlength Z) (copied)) = n)) (PreH43 : (1 <= n)) (PreH44 : (n <= 2000)) (PreH45 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH46 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH47 : (1 <= mx_2)) (PreH48 : (mx_2 <= 1000000000)) (PreH49 : (0 <= i)) (PreH50 : (i <= n)) (PreH51 : (1 <= all)) (PreH52 : (all <= (mx_2 + 1 ))) (PreH53 : (CopyMaxState original copied n mx_2 )) (PreH54 : (LcmPrefixState copied i mx_2 all )) (PreH55 : (finished_i >= n)) (PreH56 : (a <> 0)) (PreH57 : (n = ((@Zlength Z) (original)))) (PreH58 : (1 <= n)) (PreH59 : (n <= 2000)) (PreH60 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH61 : (0 <= finished_i)) (PreH62 : (finished_i <= n)) (PreH63 : (0 <= mx)) (PreH64 : (mx <= 1000000000)) (PreH65 : (CopyMaxState original copied finished_i mx )) (PreH66 : (retval <> 0)) (PreH67 : (original = input_values)) (PreH68 : (n = ((@Zlength Z) (original)))) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a_3)
  **  ((( &( "mx" ) )) # Int  |-> mx_3)
  **  ((( &( "all" ) )) # Int64  |-> all_2)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.full input n original )
  **  (IntArray.full a_3 n sorted )
&&
(FnPtrSpec.cmp_int.default))
|--
  “ ((mx_3 <> (INT_MIN)) \/ (q <> (-1))) ”
  &&  “ (q <> 0) ”
.

Definition solver_safety_wit_17 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z)  (PreH1 : ((mx_3 % ( q ) ) = 0)) (PreH2 : ((q * q ) <= mx_3)) (PreH3 : (a_3 <> 0)) (PreH4 : (n = ((@Zlength Z) (original)))) (PreH5 : (((@Zlength Z) (copied)) = n)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 2000)) (PreH9 : (1 <= mx_3)) (PreH10 : (mx_3 <= 1000000000)) (PreH11 : (all_2 = mx_3)) (PreH12 : (1 <= q)) (PreH13 : (q <= 31624)) (PreH14 : (0 <= ans)) (PreH15 : (ans <= n)) (PreH16 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH19 : (CopyMaxState original copied n mx_3 )) (PreH20 : (LcmPrefixState copied n mx_3 all_2 )) (PreH21 : (Permutation copied sorted )) (PreH22 : (DivisorBestState original mx_3 q 0 ans )) (PreH23 : (a_2 <> 0)) (PreH24 : (n = ((@Zlength Z) (original)))) (PreH25 : (((@Zlength Z) (copied)) = n)) (PreH26 : (((@Zlength Z) (sorted)) = n)) (PreH27 : (1 <= n)) (PreH28 : (n <= 2000)) (PreH29 : (1 <= all)) (PreH30 : (all <= 1000000000)) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH33 : (CopyMaxState original copied n all )) (PreH34 : (LcmPrefixState copied n all all )) (PreH35 : (Permutation copied sorted )) (PreH36 : (Permutation copied sorted )) (PreH37 : (((@Zlength Z) (sorted)) = n)) (PreH38 : (all = mx_2)) (PreH39 : (i >= n)) (PreH40 : (a_2 <> 0)) (PreH41 : (n = ((@Zlength Z) (original)))) (PreH42 : (((@Zlength Z) (copied)) = n)) (PreH43 : (1 <= n)) (PreH44 : (n <= 2000)) (PreH45 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH46 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH47 : (1 <= mx_2)) (PreH48 : (mx_2 <= 1000000000)) (PreH49 : (0 <= i)) (PreH50 : (i <= n)) (PreH51 : (1 <= all)) (PreH52 : (all <= (mx_2 + 1 ))) (PreH53 : (CopyMaxState original copied n mx_2 )) (PreH54 : (LcmPrefixState copied i mx_2 all )) (PreH55 : (finished_i >= n)) (PreH56 : (a <> 0)) (PreH57 : (n = ((@Zlength Z) (original)))) (PreH58 : (1 <= n)) (PreH59 : (n <= 2000)) (PreH60 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH61 : (0 <= finished_i)) (PreH62 : (finished_i <= n)) (PreH63 : (0 <= mx)) (PreH64 : (mx <= 1000000000)) (PreH65 : (CopyMaxState original copied finished_i mx )) (PreH66 : (retval <> 0)) (PreH67 : (original = input_values)) (PreH68 : (n = ((@Zlength Z) (original)))) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  ((( &( "z" ) )) # Int  |->_)
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q) (((@cons Z) ((mx_3 ÷ q )) ((@nil Z))))) )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a_3)
  **  ((( &( "mx" ) )) # Int  |-> mx_3)
  **  ((( &( "all" ) )) # Int64  |-> all_2)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.full input n original )
  **  (IntArray.full a_3 n sorted )
&&
(FnPtrSpec.cmp_int.default))
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_18 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z)  (PreH1 : (a_4 <> 0)) (PreH2 : (n = ((@Zlength Z) (original)))) (PreH3 : (((@Zlength Z) (copied)) = n)) (PreH4 : (((@Zlength Z) (sorted)) = n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000)) (PreH7 : (1 <= mx_4)) (PreH8 : (mx_4 <= 1000000000)) (PreH9 : (all_3 = mx_4)) (PreH10 : (1 <= q_2)) (PreH11 : (q_2 <= 31623)) (PreH12 : ((q_2 * q_2 ) <= mx_4)) (PreH13 : ((mx_4 % ( q_2 ) ) = 0)) (PreH14 : (0 <= z)) (PreH15 : (z <= 2)) (PreH16 : (0 <= ans_2)) (PreH17 : (ans_2 <= n)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH20 : (CopyMaxState original copied n mx_4 )) (PreH21 : (LcmPrefixState copied n mx_4 all_3 )) (PreH22 : (Permutation copied sorted )) (PreH23 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH24 : ((mx_3 % ( q ) ) = 0)) (PreH25 : ((q * q ) <= mx_3)) (PreH26 : (a_3 <> 0)) (PreH27 : (n = ((@Zlength Z) (original)))) (PreH28 : (((@Zlength Z) (copied)) = n)) (PreH29 : (((@Zlength Z) (sorted)) = n)) (PreH30 : (1 <= n)) (PreH31 : (n <= 2000)) (PreH32 : (1 <= mx_3)) (PreH33 : (mx_3 <= 1000000000)) (PreH34 : (all_2 = mx_3)) (PreH35 : (1 <= q)) (PreH36 : (q <= 31624)) (PreH37 : (0 <= ans)) (PreH38 : (ans <= n)) (PreH39 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH40 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH41 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH42 : (CopyMaxState original copied n mx_3 )) (PreH43 : (LcmPrefixState copied n mx_3 all_2 )) (PreH44 : (Permutation copied sorted )) (PreH45 : (DivisorBestState original mx_3 q 0 ans )) (PreH46 : (a_2 <> 0)) (PreH47 : (n = ((@Zlength Z) (original)))) (PreH48 : (((@Zlength Z) (copied)) = n)) (PreH49 : (((@Zlength Z) (sorted)) = n)) (PreH50 : (1 <= n)) (PreH51 : (n <= 2000)) (PreH52 : (1 <= all)) (PreH53 : (all <= 1000000000)) (PreH54 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH55 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH56 : (CopyMaxState original copied n all )) (PreH57 : (LcmPrefixState copied n all all )) (PreH58 : (Permutation copied sorted )) (PreH59 : (Permutation copied sorted )) (PreH60 : (((@Zlength Z) (sorted)) = n)) (PreH61 : (all = mx_2)) (PreH62 : (i >= n)) (PreH63 : (a_2 <> 0)) (PreH64 : (n = ((@Zlength Z) (original)))) (PreH65 : (((@Zlength Z) (copied)) = n)) (PreH66 : (1 <= n)) (PreH67 : (n <= 2000)) (PreH68 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH69 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH70 : (1 <= mx_2)) (PreH71 : (mx_2 <= 1000000000)) (PreH72 : (0 <= i)) (PreH73 : (i <= n)) (PreH74 : (1 <= all)) (PreH75 : (all <= (mx_2 + 1 ))) (PreH76 : (CopyMaxState original copied n mx_2 )) (PreH77 : (LcmPrefixState copied i mx_2 all )) (PreH78 : (finished_i >= n)) (PreH79 : (a <> 0)) (PreH80 : (n = ((@Zlength Z) (original)))) (PreH81 : (1 <= n)) (PreH82 : (n <= 2000)) (PreH83 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH84 : (0 <= finished_i)) (PreH85 : (finished_i <= n)) (PreH86 : (0 <= mx)) (PreH87 : (mx <= 1000000000)) (PreH88 : (CopyMaxState original copied finished_i mx )) (PreH89 : (retval <> 0)) (PreH90 : (original = input_values)) (PreH91 : (n = ((@Zlength Z) (original)))) (PreH92 : (1 <= n)) (PreH93 : (n <= 2000)) (PreH94 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a_4)
  **  ((( &( "mx" ) )) # Int  |-> mx_4)
  **  ((( &( "all" ) )) # Int64  |-> all_3)
  **  ((( &( "q" ) )) # Int  |-> q_2)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "ans" ) )) # Int  |-> ans_2)
  **  (IntArray.full input n original )
  **  (IntArray.full a_4 n sorted )
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q_2) (((@cons Z) ((mx_4 ÷ q_2 )) ((@nil Z))))) )
&&
(FnPtrSpec.cmp_int.default))
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_19 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z)  (PreH1 : (z < 2)) (PreH2 : (a_4 <> 0)) (PreH3 : (n = ((@Zlength Z) (original)))) (PreH4 : (((@Zlength Z) (copied)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (1 <= mx_4)) (PreH9 : (mx_4 <= 1000000000)) (PreH10 : (all_3 = mx_4)) (PreH11 : (1 <= q_2)) (PreH12 : (q_2 <= 31623)) (PreH13 : ((q_2 * q_2 ) <= mx_4)) (PreH14 : ((mx_4 % ( q_2 ) ) = 0)) (PreH15 : (0 <= z)) (PreH16 : (z <= 2)) (PreH17 : (0 <= ans_2)) (PreH18 : (ans_2 <= n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH21 : (CopyMaxState original copied n mx_4 )) (PreH22 : (LcmPrefixState copied n mx_4 all_3 )) (PreH23 : (Permutation copied sorted )) (PreH24 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH25 : ((mx_3 % ( q ) ) = 0)) (PreH26 : ((q * q ) <= mx_3)) (PreH27 : (a_3 <> 0)) (PreH28 : (n = ((@Zlength Z) (original)))) (PreH29 : (((@Zlength Z) (copied)) = n)) (PreH30 : (((@Zlength Z) (sorted)) = n)) (PreH31 : (1 <= n)) (PreH32 : (n <= 2000)) (PreH33 : (1 <= mx_3)) (PreH34 : (mx_3 <= 1000000000)) (PreH35 : (all_2 = mx_3)) (PreH36 : (1 <= q)) (PreH37 : (q <= 31624)) (PreH38 : (0 <= ans)) (PreH39 : (ans <= n)) (PreH40 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH41 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH42 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH43 : (CopyMaxState original copied n mx_3 )) (PreH44 : (LcmPrefixState copied n mx_3 all_2 )) (PreH45 : (Permutation copied sorted )) (PreH46 : (DivisorBestState original mx_3 q 0 ans )) (PreH47 : (a_2 <> 0)) (PreH48 : (n = ((@Zlength Z) (original)))) (PreH49 : (((@Zlength Z) (copied)) = n)) (PreH50 : (((@Zlength Z) (sorted)) = n)) (PreH51 : (1 <= n)) (PreH52 : (n <= 2000)) (PreH53 : (1 <= all)) (PreH54 : (all <= 1000000000)) (PreH55 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH56 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH57 : (CopyMaxState original copied n all )) (PreH58 : (LcmPrefixState copied n all all )) (PreH59 : (Permutation copied sorted )) (PreH60 : (Permutation copied sorted )) (PreH61 : (((@Zlength Z) (sorted)) = n)) (PreH62 : (all = mx_2)) (PreH63 : (i >= n)) (PreH64 : (a_2 <> 0)) (PreH65 : (n = ((@Zlength Z) (original)))) (PreH66 : (((@Zlength Z) (copied)) = n)) (PreH67 : (1 <= n)) (PreH68 : (n <= 2000)) (PreH69 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH70 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH71 : (1 <= mx_2)) (PreH72 : (mx_2 <= 1000000000)) (PreH73 : (0 <= i)) (PreH74 : (i <= n)) (PreH75 : (1 <= all)) (PreH76 : (all <= (mx_2 + 1 ))) (PreH77 : (CopyMaxState original copied n mx_2 )) (PreH78 : (LcmPrefixState copied i mx_2 all )) (PreH79 : (finished_i >= n)) (PreH80 : (a <> 0)) (PreH81 : (n = ((@Zlength Z) (original)))) (PreH82 : (1 <= n)) (PreH83 : (n <= 2000)) (PreH84 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH85 : (0 <= finished_i)) (PreH86 : (finished_i <= n)) (PreH87 : (0 <= mx)) (PreH88 : (mx <= 1000000000)) (PreH89 : (CopyMaxState original copied finished_i mx )) (PreH90 : (retval <> 0)) (PreH91 : (original = input_values)) (PreH92 : (n = ((@Zlength Z) (original)))) (PreH93 : (1 <= n)) (PreH94 : (n <= 2000)) (PreH95 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  ((( &( "count" ) )) # Int  |->_)
  **  ((( &( "present" ) )) # Int  |-> 0)
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q_2) (((@cons Z) ((mx_4 ÷ q_2 )) ((@nil Z))))) )
  **  ((( &( "d" ) )) # Int  |-> (Znth z ((@cons Z) (q_2) (((@cons Z) ((mx_4 ÷ q_2 )) ((@nil Z))))) 0))
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a_4)
  **  ((( &( "mx" ) )) # Int  |-> mx_4)
  **  ((( &( "all" ) )) # Int64  |-> all_3)
  **  ((( &( "q" ) )) # Int  |-> q_2)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "ans" ) )) # Int  |-> ans_2)
  **  (IntArray.full input n original )
  **  (IntArray.full a_4 n sorted )
&&
(FnPtrSpec.cmp_int.default))
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_20 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z)  (PreH1 : (z < 2)) (PreH2 : (a_4 <> 0)) (PreH3 : (n = ((@Zlength Z) (original)))) (PreH4 : (((@Zlength Z) (copied)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (1 <= mx_4)) (PreH9 : (mx_4 <= 1000000000)) (PreH10 : (all_3 = mx_4)) (PreH11 : (1 <= q_2)) (PreH12 : (q_2 <= 31623)) (PreH13 : ((q_2 * q_2 ) <= mx_4)) (PreH14 : ((mx_4 % ( q_2 ) ) = 0)) (PreH15 : (0 <= z)) (PreH16 : (z <= 2)) (PreH17 : (0 <= ans_2)) (PreH18 : (ans_2 <= n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH21 : (CopyMaxState original copied n mx_4 )) (PreH22 : (LcmPrefixState copied n mx_4 all_3 )) (PreH23 : (Permutation copied sorted )) (PreH24 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH25 : ((mx_3 % ( q ) ) = 0)) (PreH26 : ((q * q ) <= mx_3)) (PreH27 : (a_3 <> 0)) (PreH28 : (n = ((@Zlength Z) (original)))) (PreH29 : (((@Zlength Z) (copied)) = n)) (PreH30 : (((@Zlength Z) (sorted)) = n)) (PreH31 : (1 <= n)) (PreH32 : (n <= 2000)) (PreH33 : (1 <= mx_3)) (PreH34 : (mx_3 <= 1000000000)) (PreH35 : (all_2 = mx_3)) (PreH36 : (1 <= q)) (PreH37 : (q <= 31624)) (PreH38 : (0 <= ans)) (PreH39 : (ans <= n)) (PreH40 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH41 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH42 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH43 : (CopyMaxState original copied n mx_3 )) (PreH44 : (LcmPrefixState copied n mx_3 all_2 )) (PreH45 : (Permutation copied sorted )) (PreH46 : (DivisorBestState original mx_3 q 0 ans )) (PreH47 : (a_2 <> 0)) (PreH48 : (n = ((@Zlength Z) (original)))) (PreH49 : (((@Zlength Z) (copied)) = n)) (PreH50 : (((@Zlength Z) (sorted)) = n)) (PreH51 : (1 <= n)) (PreH52 : (n <= 2000)) (PreH53 : (1 <= all)) (PreH54 : (all <= 1000000000)) (PreH55 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH56 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH57 : (CopyMaxState original copied n all )) (PreH58 : (LcmPrefixState copied n all all )) (PreH59 : (Permutation copied sorted )) (PreH60 : (Permutation copied sorted )) (PreH61 : (((@Zlength Z) (sorted)) = n)) (PreH62 : (all = mx_2)) (PreH63 : (i >= n)) (PreH64 : (a_2 <> 0)) (PreH65 : (n = ((@Zlength Z) (original)))) (PreH66 : (((@Zlength Z) (copied)) = n)) (PreH67 : (1 <= n)) (PreH68 : (n <= 2000)) (PreH69 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH70 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH71 : (1 <= mx_2)) (PreH72 : (mx_2 <= 1000000000)) (PreH73 : (0 <= i)) (PreH74 : (i <= n)) (PreH75 : (1 <= all)) (PreH76 : (all <= (mx_2 + 1 ))) (PreH77 : (CopyMaxState original copied n mx_2 )) (PreH78 : (LcmPrefixState copied i mx_2 all )) (PreH79 : (finished_i >= n)) (PreH80 : (a <> 0)) (PreH81 : (n = ((@Zlength Z) (original)))) (PreH82 : (1 <= n)) (PreH83 : (n <= 2000)) (PreH84 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH85 : (0 <= finished_i)) (PreH86 : (finished_i <= n)) (PreH87 : (0 <= mx)) (PreH88 : (mx <= 1000000000)) (PreH89 : (CopyMaxState original copied finished_i mx )) (PreH90 : (retval <> 0)) (PreH91 : (original = input_values)) (PreH92 : (n = ((@Zlength Z) (original)))) (PreH93 : (1 <= n)) (PreH94 : (n <= 2000)) (PreH95 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  ((( &( "present" ) )) # Int  |->_)
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q_2) (((@cons Z) ((mx_4 ÷ q_2 )) ((@nil Z))))) )
  **  ((( &( "d" ) )) # Int  |-> (Znth z ((@cons Z) (q_2) (((@cons Z) ((mx_4 ÷ q_2 )) ((@nil Z))))) 0))
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a_4)
  **  ((( &( "mx" ) )) # Int  |-> mx_4)
  **  ((( &( "all" ) )) # Int64  |-> all_3)
  **  ((( &( "q" ) )) # Int  |-> q_2)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "ans" ) )) # Int  |-> ans_2)
  **  (IntArray.full input n original )
  **  (IntArray.full a_4 n sorted )
&&
(FnPtrSpec.cmp_int.default))
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_21 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z)  (PreH1 : (z < 2)) (PreH2 : (a_4 <> 0)) (PreH3 : (n = ((@Zlength Z) (original)))) (PreH4 : (((@Zlength Z) (copied)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (1 <= mx_4)) (PreH9 : (mx_4 <= 1000000000)) (PreH10 : (all_3 = mx_4)) (PreH11 : (1 <= q_2)) (PreH12 : (q_2 <= 31623)) (PreH13 : ((q_2 * q_2 ) <= mx_4)) (PreH14 : ((mx_4 % ( q_2 ) ) = 0)) (PreH15 : (0 <= z)) (PreH16 : (z <= 2)) (PreH17 : (0 <= ans_2)) (PreH18 : (ans_2 <= n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH21 : (CopyMaxState original copied n mx_4 )) (PreH22 : (LcmPrefixState copied n mx_4 all_3 )) (PreH23 : (Permutation copied sorted )) (PreH24 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH25 : ((mx_3 % ( q ) ) = 0)) (PreH26 : ((q * q ) <= mx_3)) (PreH27 : (a_3 <> 0)) (PreH28 : (n = ((@Zlength Z) (original)))) (PreH29 : (((@Zlength Z) (copied)) = n)) (PreH30 : (((@Zlength Z) (sorted)) = n)) (PreH31 : (1 <= n)) (PreH32 : (n <= 2000)) (PreH33 : (1 <= mx_3)) (PreH34 : (mx_3 <= 1000000000)) (PreH35 : (all_2 = mx_3)) (PreH36 : (1 <= q)) (PreH37 : (q <= 31624)) (PreH38 : (0 <= ans)) (PreH39 : (ans <= n)) (PreH40 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH41 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH42 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH43 : (CopyMaxState original copied n mx_3 )) (PreH44 : (LcmPrefixState copied n mx_3 all_2 )) (PreH45 : (Permutation copied sorted )) (PreH46 : (DivisorBestState original mx_3 q 0 ans )) (PreH47 : (a_2 <> 0)) (PreH48 : (n = ((@Zlength Z) (original)))) (PreH49 : (((@Zlength Z) (copied)) = n)) (PreH50 : (((@Zlength Z) (sorted)) = n)) (PreH51 : (1 <= n)) (PreH52 : (n <= 2000)) (PreH53 : (1 <= all)) (PreH54 : (all <= 1000000000)) (PreH55 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH56 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH57 : (CopyMaxState original copied n all )) (PreH58 : (LcmPrefixState copied n all all )) (PreH59 : (Permutation copied sorted )) (PreH60 : (Permutation copied sorted )) (PreH61 : (((@Zlength Z) (sorted)) = n)) (PreH62 : (all = mx_2)) (PreH63 : (i >= n)) (PreH64 : (a_2 <> 0)) (PreH65 : (n = ((@Zlength Z) (original)))) (PreH66 : (((@Zlength Z) (copied)) = n)) (PreH67 : (1 <= n)) (PreH68 : (n <= 2000)) (PreH69 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH70 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH71 : (1 <= mx_2)) (PreH72 : (mx_2 <= 1000000000)) (PreH73 : (0 <= i)) (PreH74 : (i <= n)) (PreH75 : (1 <= all)) (PreH76 : (all <= (mx_2 + 1 ))) (PreH77 : (CopyMaxState original copied n mx_2 )) (PreH78 : (LcmPrefixState copied i mx_2 all )) (PreH79 : (finished_i >= n)) (PreH80 : (a <> 0)) (PreH81 : (n = ((@Zlength Z) (original)))) (PreH82 : (1 <= n)) (PreH83 : (n <= 2000)) (PreH84 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH85 : (0 <= finished_i)) (PreH86 : (finished_i <= n)) (PreH87 : (0 <= mx)) (PreH88 : (mx <= 1000000000)) (PreH89 : (CopyMaxState original copied finished_i mx )) (PreH90 : (retval <> 0)) (PreH91 : (original = input_values)) (PreH92 : (n = ((@Zlength Z) (original)))) (PreH93 : (1 <= n)) (PreH94 : (n <= 2000)) (PreH95 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  ((( &( "l" ) )) # Int64  |->_)
  **  ((( &( "count" ) )) # Int  |-> 0)
  **  ((( &( "present" ) )) # Int  |-> 0)
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q_2) (((@cons Z) ((mx_4 ÷ q_2 )) ((@nil Z))))) )
  **  ((( &( "d" ) )) # Int  |-> (Znth z ((@cons Z) (q_2) (((@cons Z) ((mx_4 ÷ q_2 )) ((@nil Z))))) 0))
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a_4)
  **  ((( &( "mx" ) )) # Int  |-> mx_4)
  **  ((( &( "all" ) )) # Int64  |-> all_3)
  **  ((( &( "q" ) )) # Int  |-> q_2)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "ans" ) )) # Int  |-> ans_2)
  **  (IntArray.full input n original )
  **  (IntArray.full a_4 n sorted )
&&
(FnPtrSpec.cmp_int.default))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_22 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z)  (PreH1 : (z < 2)) (PreH2 : (a_4 <> 0)) (PreH3 : (n = ((@Zlength Z) (original)))) (PreH4 : (((@Zlength Z) (copied)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (1 <= mx_4)) (PreH9 : (mx_4 <= 1000000000)) (PreH10 : (all_3 = mx_4)) (PreH11 : (1 <= q_2)) (PreH12 : (q_2 <= 31623)) (PreH13 : ((q_2 * q_2 ) <= mx_4)) (PreH14 : ((mx_4 % ( q_2 ) ) = 0)) (PreH15 : (0 <= z)) (PreH16 : (z <= 2)) (PreH17 : (0 <= ans_2)) (PreH18 : (ans_2 <= n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH21 : (CopyMaxState original copied n mx_4 )) (PreH22 : (LcmPrefixState copied n mx_4 all_3 )) (PreH23 : (Permutation copied sorted )) (PreH24 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH25 : ((mx_3 % ( q ) ) = 0)) (PreH26 : ((q * q ) <= mx_3)) (PreH27 : (a_3 <> 0)) (PreH28 : (n = ((@Zlength Z) (original)))) (PreH29 : (((@Zlength Z) (copied)) = n)) (PreH30 : (((@Zlength Z) (sorted)) = n)) (PreH31 : (1 <= n)) (PreH32 : (n <= 2000)) (PreH33 : (1 <= mx_3)) (PreH34 : (mx_3 <= 1000000000)) (PreH35 : (all_2 = mx_3)) (PreH36 : (1 <= q)) (PreH37 : (q <= 31624)) (PreH38 : (0 <= ans)) (PreH39 : (ans <= n)) (PreH40 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH41 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH42 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH43 : (CopyMaxState original copied n mx_3 )) (PreH44 : (LcmPrefixState copied n mx_3 all_2 )) (PreH45 : (Permutation copied sorted )) (PreH46 : (DivisorBestState original mx_3 q 0 ans )) (PreH47 : (a_2 <> 0)) (PreH48 : (n = ((@Zlength Z) (original)))) (PreH49 : (((@Zlength Z) (copied)) = n)) (PreH50 : (((@Zlength Z) (sorted)) = n)) (PreH51 : (1 <= n)) (PreH52 : (n <= 2000)) (PreH53 : (1 <= all)) (PreH54 : (all <= 1000000000)) (PreH55 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH56 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH57 : (CopyMaxState original copied n all )) (PreH58 : (LcmPrefixState copied n all all )) (PreH59 : (Permutation copied sorted )) (PreH60 : (Permutation copied sorted )) (PreH61 : (((@Zlength Z) (sorted)) = n)) (PreH62 : (all = mx_2)) (PreH63 : (i >= n)) (PreH64 : (a_2 <> 0)) (PreH65 : (n = ((@Zlength Z) (original)))) (PreH66 : (((@Zlength Z) (copied)) = n)) (PreH67 : (1 <= n)) (PreH68 : (n <= 2000)) (PreH69 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH70 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH71 : (1 <= mx_2)) (PreH72 : (mx_2 <= 1000000000)) (PreH73 : (0 <= i)) (PreH74 : (i <= n)) (PreH75 : (1 <= all)) (PreH76 : (all <= (mx_2 + 1 ))) (PreH77 : (CopyMaxState original copied n mx_2 )) (PreH78 : (LcmPrefixState copied i mx_2 all )) (PreH79 : (finished_i >= n)) (PreH80 : (a <> 0)) (PreH81 : (n = ((@Zlength Z) (original)))) (PreH82 : (1 <= n)) (PreH83 : (n <= 2000)) (PreH84 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH85 : (0 <= finished_i)) (PreH86 : (finished_i <= n)) (PreH87 : (0 <= mx)) (PreH88 : (mx <= 1000000000)) (PreH89 : (CopyMaxState original copied finished_i mx )) (PreH90 : (retval <> 0)) (PreH91 : (original = input_values)) (PreH92 : (n = ((@Zlength Z) (original)))) (PreH93 : (1 <= n)) (PreH94 : (n <= 2000)) (PreH95 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int64  |-> 1)
  **  ((( &( "count" ) )) # Int  |-> 0)
  **  ((( &( "present" ) )) # Int  |-> 0)
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q_2) (((@cons Z) ((mx_4 ÷ q_2 )) ((@nil Z))))) )
  **  ((( &( "d" ) )) # Int  |-> (Znth z ((@cons Z) (q_2) (((@cons Z) ((mx_4 ÷ q_2 )) ((@nil Z))))) 0))
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a_4)
  **  ((( &( "mx" ) )) # Int  |-> mx_4)
  **  ((( &( "all" ) )) # Int64  |-> all_3)
  **  ((( &( "q" ) )) # Int  |-> q_2)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "ans" ) )) # Int  |-> ans_2)
  **  (IntArray.full input n original )
  **  (IntArray.full a_4 n sorted )
&&
(FnPtrSpec.cmp_int.default))
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_23 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z) (a_5: Z) (mx_5: Z) (all_4: Z) (q_3: Z) (z_2: Z) (d: Z) (ans_3: Z) (i_2: Z) (present: Z) (count: Z) (l: Z)  (PreH1 : ((Znth i_2 sorted 0) = d)) (PreH2 : (i_2 < n)) (PreH3 : (a_5 <> 0)) (PreH4 : (n = ((@Zlength Z) (original)))) (PreH5 : (((@Zlength Z) (copied)) = n)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 2000)) (PreH9 : (1 <= mx_5)) (PreH10 : (mx_5 <= 1000000000)) (PreH11 : (all_4 = mx_5)) (PreH12 : (1 <= q_3)) (PreH13 : (q_3 <= 31623)) (PreH14 : ((q_3 * q_3 ) <= mx_5)) (PreH15 : ((mx_5 % ( q_3 ) ) = 0)) (PreH16 : (0 <= z_2)) (PreH17 : (z_2 < 2)) (PreH18 : (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0))) (PreH19 : (1 <= d)) (PreH20 : (d <= mx_5)) (PreH21 : (0 <= ans_3)) (PreH22 : (ans_3 <= n)) (PreH23 : (0 <= i_2)) (PreH24 : (i_2 <= n)) (PreH25 : (0 <= present)) (PreH26 : (present <= 1)) (PreH27 : (0 <= count)) (PreH28 : (count <= i_2)) (PreH29 : (1 <= l)) (PreH30 : (l <= (d + 1 ))) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH33 : (CopyMaxState original copied n mx_5 )) (PreH34 : (LcmPrefixState copied n mx_5 all_4 )) (PreH35 : (Permutation copied sorted )) (PreH36 : (DivisorBestState original mx_5 q_3 z_2 ans_3 )) (PreH37 : (DivisorScanState sorted d i_2 present count l )) (PreH38 : (z < 2)) (PreH39 : (a_4 <> 0)) (PreH40 : (n = ((@Zlength Z) (original)))) (PreH41 : (((@Zlength Z) (copied)) = n)) (PreH42 : (((@Zlength Z) (sorted)) = n)) (PreH43 : (1 <= n)) (PreH44 : (n <= 2000)) (PreH45 : (1 <= mx_4)) (PreH46 : (mx_4 <= 1000000000)) (PreH47 : (all_3 = mx_4)) (PreH48 : (1 <= q_2)) (PreH49 : (q_2 <= 31623)) (PreH50 : ((q_2 * q_2 ) <= mx_4)) (PreH51 : ((mx_4 % ( q_2 ) ) = 0)) (PreH52 : (0 <= z)) (PreH53 : (z <= 2)) (PreH54 : (0 <= ans_2)) (PreH55 : (ans_2 <= n)) (PreH56 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH57 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH58 : (CopyMaxState original copied n mx_4 )) (PreH59 : (LcmPrefixState copied n mx_4 all_3 )) (PreH60 : (Permutation copied sorted )) (PreH61 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH62 : ((mx_3 % ( q ) ) = 0)) (PreH63 : ((q * q ) <= mx_3)) (PreH64 : (a_3 <> 0)) (PreH65 : (n = ((@Zlength Z) (original)))) (PreH66 : (((@Zlength Z) (copied)) = n)) (PreH67 : (((@Zlength Z) (sorted)) = n)) (PreH68 : (1 <= n)) (PreH69 : (n <= 2000)) (PreH70 : (1 <= mx_3)) (PreH71 : (mx_3 <= 1000000000)) (PreH72 : (all_2 = mx_3)) (PreH73 : (1 <= q)) (PreH74 : (q <= 31624)) (PreH75 : (0 <= ans)) (PreH76 : (ans <= n)) (PreH77 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH78 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH79 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH80 : (CopyMaxState original copied n mx_3 )) (PreH81 : (LcmPrefixState copied n mx_3 all_2 )) (PreH82 : (Permutation copied sorted )) (PreH83 : (DivisorBestState original mx_3 q 0 ans )) (PreH84 : (a_2 <> 0)) (PreH85 : (n = ((@Zlength Z) (original)))) (PreH86 : (((@Zlength Z) (copied)) = n)) (PreH87 : (((@Zlength Z) (sorted)) = n)) (PreH88 : (1 <= n)) (PreH89 : (n <= 2000)) (PreH90 : (1 <= all)) (PreH91 : (all <= 1000000000)) (PreH92 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH93 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH94 : (CopyMaxState original copied n all )) (PreH95 : (LcmPrefixState copied n all all )) (PreH96 : (Permutation copied sorted )) (PreH97 : (Permutation copied sorted )) (PreH98 : (((@Zlength Z) (sorted)) = n)) (PreH99 : (all = mx_2)) (PreH100 : (i >= n)) (PreH101 : (a_2 <> 0)) (PreH102 : (n = ((@Zlength Z) (original)))) (PreH103 : (((@Zlength Z) (copied)) = n)) (PreH104 : (1 <= n)) (PreH105 : (n <= 2000)) (PreH106 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH107 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH108 : (1 <= mx_2)) (PreH109 : (mx_2 <= 1000000000)) (PreH110 : (0 <= i)) (PreH111 : (i <= n)) (PreH112 : (1 <= all)) (PreH113 : (all <= (mx_2 + 1 ))) (PreH114 : (CopyMaxState original copied n mx_2 )) (PreH115 : (LcmPrefixState copied i mx_2 all )) (PreH116 : (finished_i >= n)) (PreH117 : (a <> 0)) (PreH118 : (n = ((@Zlength Z) (original)))) (PreH119 : (1 <= n)) (PreH120 : (n <= 2000)) (PreH121 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH122 : (0 <= finished_i)) (PreH123 : (finished_i <= n)) (PreH124 : (0 <= mx)) (PreH125 : (mx <= 1000000000)) (PreH126 : (CopyMaxState original copied finished_i mx )) (PreH127 : (retval <> 0)) (PreH128 : (original = input_values)) (PreH129 : (n = ((@Zlength Z) (original)))) (PreH130 : (1 <= n)) (PreH131 : (n <= 2000)) (PreH132 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  (IntArray.full a_5 n sorted )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a_5)
  **  ((( &( "mx" ) )) # Int  |-> mx_5)
  **  ((( &( "all" ) )) # Int64  |-> all_4)
  **  ((( &( "q" ) )) # Int  |-> q_3)
  **  ((( &( "z" ) )) # Int  |-> z_2)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "ans" ) )) # Int  |-> ans_3)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "present" ) )) # Int  |-> present)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  (IntArray.full input n original )
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) )
&&
(FnPtrSpec.cmp_int.default))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_24 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z) (a_5: Z) (mx_5: Z) (all_4: Z) (q_3: Z) (z_2: Z) (d: Z) (ans_3: Z) (i_2: Z) (present: Z) (count: Z) (l: Z)  (PreH1 : ((Znth i_2 sorted 0) <> d)) (PreH2 : (i_2 < n)) (PreH3 : (a_5 <> 0)) (PreH4 : (n = ((@Zlength Z) (original)))) (PreH5 : (((@Zlength Z) (copied)) = n)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 2000)) (PreH9 : (1 <= mx_5)) (PreH10 : (mx_5 <= 1000000000)) (PreH11 : (all_4 = mx_5)) (PreH12 : (1 <= q_3)) (PreH13 : (q_3 <= 31623)) (PreH14 : ((q_3 * q_3 ) <= mx_5)) (PreH15 : ((mx_5 % ( q_3 ) ) = 0)) (PreH16 : (0 <= z_2)) (PreH17 : (z_2 < 2)) (PreH18 : (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0))) (PreH19 : (1 <= d)) (PreH20 : (d <= mx_5)) (PreH21 : (0 <= ans_3)) (PreH22 : (ans_3 <= n)) (PreH23 : (0 <= i_2)) (PreH24 : (i_2 <= n)) (PreH25 : (0 <= present)) (PreH26 : (present <= 1)) (PreH27 : (0 <= count)) (PreH28 : (count <= i_2)) (PreH29 : (1 <= l)) (PreH30 : (l <= (d + 1 ))) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH33 : (CopyMaxState original copied n mx_5 )) (PreH34 : (LcmPrefixState copied n mx_5 all_4 )) (PreH35 : (Permutation copied sorted )) (PreH36 : (DivisorBestState original mx_5 q_3 z_2 ans_3 )) (PreH37 : (DivisorScanState sorted d i_2 present count l )) (PreH38 : (z < 2)) (PreH39 : (a_4 <> 0)) (PreH40 : (n = ((@Zlength Z) (original)))) (PreH41 : (((@Zlength Z) (copied)) = n)) (PreH42 : (((@Zlength Z) (sorted)) = n)) (PreH43 : (1 <= n)) (PreH44 : (n <= 2000)) (PreH45 : (1 <= mx_4)) (PreH46 : (mx_4 <= 1000000000)) (PreH47 : (all_3 = mx_4)) (PreH48 : (1 <= q_2)) (PreH49 : (q_2 <= 31623)) (PreH50 : ((q_2 * q_2 ) <= mx_4)) (PreH51 : ((mx_4 % ( q_2 ) ) = 0)) (PreH52 : (0 <= z)) (PreH53 : (z <= 2)) (PreH54 : (0 <= ans_2)) (PreH55 : (ans_2 <= n)) (PreH56 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH57 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH58 : (CopyMaxState original copied n mx_4 )) (PreH59 : (LcmPrefixState copied n mx_4 all_3 )) (PreH60 : (Permutation copied sorted )) (PreH61 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH62 : ((mx_3 % ( q ) ) = 0)) (PreH63 : ((q * q ) <= mx_3)) (PreH64 : (a_3 <> 0)) (PreH65 : (n = ((@Zlength Z) (original)))) (PreH66 : (((@Zlength Z) (copied)) = n)) (PreH67 : (((@Zlength Z) (sorted)) = n)) (PreH68 : (1 <= n)) (PreH69 : (n <= 2000)) (PreH70 : (1 <= mx_3)) (PreH71 : (mx_3 <= 1000000000)) (PreH72 : (all_2 = mx_3)) (PreH73 : (1 <= q)) (PreH74 : (q <= 31624)) (PreH75 : (0 <= ans)) (PreH76 : (ans <= n)) (PreH77 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH78 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH79 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH80 : (CopyMaxState original copied n mx_3 )) (PreH81 : (LcmPrefixState copied n mx_3 all_2 )) (PreH82 : (Permutation copied sorted )) (PreH83 : (DivisorBestState original mx_3 q 0 ans )) (PreH84 : (a_2 <> 0)) (PreH85 : (n = ((@Zlength Z) (original)))) (PreH86 : (((@Zlength Z) (copied)) = n)) (PreH87 : (((@Zlength Z) (sorted)) = n)) (PreH88 : (1 <= n)) (PreH89 : (n <= 2000)) (PreH90 : (1 <= all)) (PreH91 : (all <= 1000000000)) (PreH92 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH93 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH94 : (CopyMaxState original copied n all )) (PreH95 : (LcmPrefixState copied n all all )) (PreH96 : (Permutation copied sorted )) (PreH97 : (Permutation copied sorted )) (PreH98 : (((@Zlength Z) (sorted)) = n)) (PreH99 : (all = mx_2)) (PreH100 : (i >= n)) (PreH101 : (a_2 <> 0)) (PreH102 : (n = ((@Zlength Z) (original)))) (PreH103 : (((@Zlength Z) (copied)) = n)) (PreH104 : (1 <= n)) (PreH105 : (n <= 2000)) (PreH106 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH107 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH108 : (1 <= mx_2)) (PreH109 : (mx_2 <= 1000000000)) (PreH110 : (0 <= i)) (PreH111 : (i <= n)) (PreH112 : (1 <= all)) (PreH113 : (all <= (mx_2 + 1 ))) (PreH114 : (CopyMaxState original copied n mx_2 )) (PreH115 : (LcmPrefixState copied i mx_2 all )) (PreH116 : (finished_i >= n)) (PreH117 : (a <> 0)) (PreH118 : (n = ((@Zlength Z) (original)))) (PreH119 : (1 <= n)) (PreH120 : (n <= 2000)) (PreH121 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH122 : (0 <= finished_i)) (PreH123 : (finished_i <= n)) (PreH124 : (0 <= mx)) (PreH125 : (mx <= 1000000000)) (PreH126 : (CopyMaxState original copied finished_i mx )) (PreH127 : (retval <> 0)) (PreH128 : (original = input_values)) (PreH129 : (n = ((@Zlength Z) (original)))) (PreH130 : (1 <= n)) (PreH131 : (n <= 2000)) (PreH132 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  (IntArray.full a_5 n sorted )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a_5)
  **  ((( &( "mx" ) )) # Int  |-> mx_5)
  **  ((( &( "all" ) )) # Int64  |-> all_4)
  **  ((( &( "q" ) )) # Int  |-> q_3)
  **  ((( &( "z" ) )) # Int  |-> z_2)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "ans" ) )) # Int  |-> ans_3)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "present" ) )) # Int  |-> present)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  (IntArray.full input n original )
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) )
&&
(FnPtrSpec.cmp_int.default))
|--
  “ ((d <> (INT_MIN)) \/ ((Znth i_2 sorted 0) <> (-1))) ”
  &&  “ ((Znth i_2 sorted 0) <> 0) ”
.

Definition solver_safety_wit_25 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z) (a_5: Z) (mx_5: Z) (all_4: Z) (q_3: Z) (z_2: Z) (d: Z) (ans_3: Z) (i_2: Z) (present: Z) (count: Z) (l: Z)  (PreH1 : ((Znth i_2 sorted 0) = d)) (PreH2 : (i_2 < n)) (PreH3 : (a_5 <> 0)) (PreH4 : (n = ((@Zlength Z) (original)))) (PreH5 : (((@Zlength Z) (copied)) = n)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 2000)) (PreH9 : (1 <= mx_5)) (PreH10 : (mx_5 <= 1000000000)) (PreH11 : (all_4 = mx_5)) (PreH12 : (1 <= q_3)) (PreH13 : (q_3 <= 31623)) (PreH14 : ((q_3 * q_3 ) <= mx_5)) (PreH15 : ((mx_5 % ( q_3 ) ) = 0)) (PreH16 : (0 <= z_2)) (PreH17 : (z_2 < 2)) (PreH18 : (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0))) (PreH19 : (1 <= d)) (PreH20 : (d <= mx_5)) (PreH21 : (0 <= ans_3)) (PreH22 : (ans_3 <= n)) (PreH23 : (0 <= i_2)) (PreH24 : (i_2 <= n)) (PreH25 : (0 <= present)) (PreH26 : (present <= 1)) (PreH27 : (0 <= count)) (PreH28 : (count <= i_2)) (PreH29 : (1 <= l)) (PreH30 : (l <= (d + 1 ))) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH33 : (CopyMaxState original copied n mx_5 )) (PreH34 : (LcmPrefixState copied n mx_5 all_4 )) (PreH35 : (Permutation copied sorted )) (PreH36 : (DivisorBestState original mx_5 q_3 z_2 ans_3 )) (PreH37 : (DivisorScanState sorted d i_2 present count l )) (PreH38 : (z < 2)) (PreH39 : (a_4 <> 0)) (PreH40 : (n = ((@Zlength Z) (original)))) (PreH41 : (((@Zlength Z) (copied)) = n)) (PreH42 : (((@Zlength Z) (sorted)) = n)) (PreH43 : (1 <= n)) (PreH44 : (n <= 2000)) (PreH45 : (1 <= mx_4)) (PreH46 : (mx_4 <= 1000000000)) (PreH47 : (all_3 = mx_4)) (PreH48 : (1 <= q_2)) (PreH49 : (q_2 <= 31623)) (PreH50 : ((q_2 * q_2 ) <= mx_4)) (PreH51 : ((mx_4 % ( q_2 ) ) = 0)) (PreH52 : (0 <= z)) (PreH53 : (z <= 2)) (PreH54 : (0 <= ans_2)) (PreH55 : (ans_2 <= n)) (PreH56 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH57 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH58 : (CopyMaxState original copied n mx_4 )) (PreH59 : (LcmPrefixState copied n mx_4 all_3 )) (PreH60 : (Permutation copied sorted )) (PreH61 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH62 : ((mx_3 % ( q ) ) = 0)) (PreH63 : ((q * q ) <= mx_3)) (PreH64 : (a_3 <> 0)) (PreH65 : (n = ((@Zlength Z) (original)))) (PreH66 : (((@Zlength Z) (copied)) = n)) (PreH67 : (((@Zlength Z) (sorted)) = n)) (PreH68 : (1 <= n)) (PreH69 : (n <= 2000)) (PreH70 : (1 <= mx_3)) (PreH71 : (mx_3 <= 1000000000)) (PreH72 : (all_2 = mx_3)) (PreH73 : (1 <= q)) (PreH74 : (q <= 31624)) (PreH75 : (0 <= ans)) (PreH76 : (ans <= n)) (PreH77 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH78 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH79 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH80 : (CopyMaxState original copied n mx_3 )) (PreH81 : (LcmPrefixState copied n mx_3 all_2 )) (PreH82 : (Permutation copied sorted )) (PreH83 : (DivisorBestState original mx_3 q 0 ans )) (PreH84 : (a_2 <> 0)) (PreH85 : (n = ((@Zlength Z) (original)))) (PreH86 : (((@Zlength Z) (copied)) = n)) (PreH87 : (((@Zlength Z) (sorted)) = n)) (PreH88 : (1 <= n)) (PreH89 : (n <= 2000)) (PreH90 : (1 <= all)) (PreH91 : (all <= 1000000000)) (PreH92 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH93 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH94 : (CopyMaxState original copied n all )) (PreH95 : (LcmPrefixState copied n all all )) (PreH96 : (Permutation copied sorted )) (PreH97 : (Permutation copied sorted )) (PreH98 : (((@Zlength Z) (sorted)) = n)) (PreH99 : (all = mx_2)) (PreH100 : (i >= n)) (PreH101 : (a_2 <> 0)) (PreH102 : (n = ((@Zlength Z) (original)))) (PreH103 : (((@Zlength Z) (copied)) = n)) (PreH104 : (1 <= n)) (PreH105 : (n <= 2000)) (PreH106 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH107 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH108 : (1 <= mx_2)) (PreH109 : (mx_2 <= 1000000000)) (PreH110 : (0 <= i)) (PreH111 : (i <= n)) (PreH112 : (1 <= all)) (PreH113 : (all <= (mx_2 + 1 ))) (PreH114 : (CopyMaxState original copied n mx_2 )) (PreH115 : (LcmPrefixState copied i mx_2 all )) (PreH116 : (finished_i >= n)) (PreH117 : (a <> 0)) (PreH118 : (n = ((@Zlength Z) (original)))) (PreH119 : (1 <= n)) (PreH120 : (n <= 2000)) (PreH121 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH122 : (0 <= finished_i)) (PreH123 : (finished_i <= n)) (PreH124 : (0 <= mx)) (PreH125 : (mx <= 1000000000)) (PreH126 : (CopyMaxState original copied finished_i mx )) (PreH127 : (retval <> 0)) (PreH128 : (original = input_values)) (PreH129 : (n = ((@Zlength Z) (original)))) (PreH130 : (1 <= n)) (PreH131 : (n <= 2000)) (PreH132 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  (IntArray.full a_5 n sorted )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a_5)
  **  ((( &( "mx" ) )) # Int  |-> mx_5)
  **  ((( &( "all" ) )) # Int64  |-> all_4)
  **  ((( &( "q" ) )) # Int  |-> q_3)
  **  ((( &( "z" ) )) # Int  |-> z_2)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "ans" ) )) # Int  |-> ans_3)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "present" ) )) # Int  |-> 1)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  (IntArray.full input n original )
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) )
&&
(FnPtrSpec.cmp_int.default))
|--
  “ ((d <> (INT_MIN)) \/ ((Znth i_2 sorted 0) <> (-1))) ”
  &&  “ ((Znth i_2 sorted 0) <> 0) ”
.

Definition solver_safety_wit_26 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z) (a_5: Z) (mx_5: Z) (all_4: Z) (q_3: Z) (z_2: Z) (d: Z) (ans_3: Z) (i_2: Z) (present: Z) (count: Z) (l: Z)  (PreH1 : ((Znth i_2 sorted 0) = d)) (PreH2 : (i_2 < n)) (PreH3 : (a_5 <> 0)) (PreH4 : (n = ((@Zlength Z) (original)))) (PreH5 : (((@Zlength Z) (copied)) = n)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 2000)) (PreH9 : (1 <= mx_5)) (PreH10 : (mx_5 <= 1000000000)) (PreH11 : (all_4 = mx_5)) (PreH12 : (1 <= q_3)) (PreH13 : (q_3 <= 31623)) (PreH14 : ((q_3 * q_3 ) <= mx_5)) (PreH15 : ((mx_5 % ( q_3 ) ) = 0)) (PreH16 : (0 <= z_2)) (PreH17 : (z_2 < 2)) (PreH18 : (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0))) (PreH19 : (1 <= d)) (PreH20 : (d <= mx_5)) (PreH21 : (0 <= ans_3)) (PreH22 : (ans_3 <= n)) (PreH23 : (0 <= i_2)) (PreH24 : (i_2 <= n)) (PreH25 : (0 <= present)) (PreH26 : (present <= 1)) (PreH27 : (0 <= count)) (PreH28 : (count <= i_2)) (PreH29 : (1 <= l)) (PreH30 : (l <= (d + 1 ))) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH33 : (CopyMaxState original copied n mx_5 )) (PreH34 : (LcmPrefixState copied n mx_5 all_4 )) (PreH35 : (Permutation copied sorted )) (PreH36 : (DivisorBestState original mx_5 q_3 z_2 ans_3 )) (PreH37 : (DivisorScanState sorted d i_2 present count l )) (PreH38 : (z < 2)) (PreH39 : (a_4 <> 0)) (PreH40 : (n = ((@Zlength Z) (original)))) (PreH41 : (((@Zlength Z) (copied)) = n)) (PreH42 : (((@Zlength Z) (sorted)) = n)) (PreH43 : (1 <= n)) (PreH44 : (n <= 2000)) (PreH45 : (1 <= mx_4)) (PreH46 : (mx_4 <= 1000000000)) (PreH47 : (all_3 = mx_4)) (PreH48 : (1 <= q_2)) (PreH49 : (q_2 <= 31623)) (PreH50 : ((q_2 * q_2 ) <= mx_4)) (PreH51 : ((mx_4 % ( q_2 ) ) = 0)) (PreH52 : (0 <= z)) (PreH53 : (z <= 2)) (PreH54 : (0 <= ans_2)) (PreH55 : (ans_2 <= n)) (PreH56 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH57 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH58 : (CopyMaxState original copied n mx_4 )) (PreH59 : (LcmPrefixState copied n mx_4 all_3 )) (PreH60 : (Permutation copied sorted )) (PreH61 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH62 : ((mx_3 % ( q ) ) = 0)) (PreH63 : ((q * q ) <= mx_3)) (PreH64 : (a_3 <> 0)) (PreH65 : (n = ((@Zlength Z) (original)))) (PreH66 : (((@Zlength Z) (copied)) = n)) (PreH67 : (((@Zlength Z) (sorted)) = n)) (PreH68 : (1 <= n)) (PreH69 : (n <= 2000)) (PreH70 : (1 <= mx_3)) (PreH71 : (mx_3 <= 1000000000)) (PreH72 : (all_2 = mx_3)) (PreH73 : (1 <= q)) (PreH74 : (q <= 31624)) (PreH75 : (0 <= ans)) (PreH76 : (ans <= n)) (PreH77 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH78 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH79 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH80 : (CopyMaxState original copied n mx_3 )) (PreH81 : (LcmPrefixState copied n mx_3 all_2 )) (PreH82 : (Permutation copied sorted )) (PreH83 : (DivisorBestState original mx_3 q 0 ans )) (PreH84 : (a_2 <> 0)) (PreH85 : (n = ((@Zlength Z) (original)))) (PreH86 : (((@Zlength Z) (copied)) = n)) (PreH87 : (((@Zlength Z) (sorted)) = n)) (PreH88 : (1 <= n)) (PreH89 : (n <= 2000)) (PreH90 : (1 <= all)) (PreH91 : (all <= 1000000000)) (PreH92 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH93 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH94 : (CopyMaxState original copied n all )) (PreH95 : (LcmPrefixState copied n all all )) (PreH96 : (Permutation copied sorted )) (PreH97 : (Permutation copied sorted )) (PreH98 : (((@Zlength Z) (sorted)) = n)) (PreH99 : (all = mx_2)) (PreH100 : (i >= n)) (PreH101 : (a_2 <> 0)) (PreH102 : (n = ((@Zlength Z) (original)))) (PreH103 : (((@Zlength Z) (copied)) = n)) (PreH104 : (1 <= n)) (PreH105 : (n <= 2000)) (PreH106 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH107 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH108 : (1 <= mx_2)) (PreH109 : (mx_2 <= 1000000000)) (PreH110 : (0 <= i)) (PreH111 : (i <= n)) (PreH112 : (1 <= all)) (PreH113 : (all <= (mx_2 + 1 ))) (PreH114 : (CopyMaxState original copied n mx_2 )) (PreH115 : (LcmPrefixState copied i mx_2 all )) (PreH116 : (finished_i >= n)) (PreH117 : (a <> 0)) (PreH118 : (n = ((@Zlength Z) (original)))) (PreH119 : (1 <= n)) (PreH120 : (n <= 2000)) (PreH121 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH122 : (0 <= finished_i)) (PreH123 : (finished_i <= n)) (PreH124 : (0 <= mx)) (PreH125 : (mx <= 1000000000)) (PreH126 : (CopyMaxState original copied finished_i mx )) (PreH127 : (retval <> 0)) (PreH128 : (original = input_values)) (PreH129 : (n = ((@Zlength Z) (original)))) (PreH130 : (1 <= n)) (PreH131 : (n <= 2000)) (PreH132 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  (IntArray.full a_5 n sorted )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a_5)
  **  ((( &( "mx" ) )) # Int  |-> mx_5)
  **  ((( &( "all" ) )) # Int64  |-> all_4)
  **  ((( &( "q" ) )) # Int  |-> q_3)
  **  ((( &( "z" ) )) # Int  |-> z_2)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "ans" ) )) # Int  |-> ans_3)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "present" ) )) # Int  |-> 1)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  (IntArray.full input n original )
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) )
&&
(FnPtrSpec.cmp_int.default))
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_27 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z) (a_5: Z) (mx_5: Z) (all_4: Z) (q_3: Z) (z_2: Z) (d: Z) (ans_3: Z) (i_2: Z) (present: Z) (count: Z) (l: Z)  (PreH1 : ((Znth i_2 sorted 0) <> d)) (PreH2 : (i_2 < n)) (PreH3 : (a_5 <> 0)) (PreH4 : (n = ((@Zlength Z) (original)))) (PreH5 : (((@Zlength Z) (copied)) = n)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 2000)) (PreH9 : (1 <= mx_5)) (PreH10 : (mx_5 <= 1000000000)) (PreH11 : (all_4 = mx_5)) (PreH12 : (1 <= q_3)) (PreH13 : (q_3 <= 31623)) (PreH14 : ((q_3 * q_3 ) <= mx_5)) (PreH15 : ((mx_5 % ( q_3 ) ) = 0)) (PreH16 : (0 <= z_2)) (PreH17 : (z_2 < 2)) (PreH18 : (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0))) (PreH19 : (1 <= d)) (PreH20 : (d <= mx_5)) (PreH21 : (0 <= ans_3)) (PreH22 : (ans_3 <= n)) (PreH23 : (0 <= i_2)) (PreH24 : (i_2 <= n)) (PreH25 : (0 <= present)) (PreH26 : (present <= 1)) (PreH27 : (0 <= count)) (PreH28 : (count <= i_2)) (PreH29 : (1 <= l)) (PreH30 : (l <= (d + 1 ))) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH33 : (CopyMaxState original copied n mx_5 )) (PreH34 : (LcmPrefixState copied n mx_5 all_4 )) (PreH35 : (Permutation copied sorted )) (PreH36 : (DivisorBestState original mx_5 q_3 z_2 ans_3 )) (PreH37 : (DivisorScanState sorted d i_2 present count l )) (PreH38 : (z < 2)) (PreH39 : (a_4 <> 0)) (PreH40 : (n = ((@Zlength Z) (original)))) (PreH41 : (((@Zlength Z) (copied)) = n)) (PreH42 : (((@Zlength Z) (sorted)) = n)) (PreH43 : (1 <= n)) (PreH44 : (n <= 2000)) (PreH45 : (1 <= mx_4)) (PreH46 : (mx_4 <= 1000000000)) (PreH47 : (all_3 = mx_4)) (PreH48 : (1 <= q_2)) (PreH49 : (q_2 <= 31623)) (PreH50 : ((q_2 * q_2 ) <= mx_4)) (PreH51 : ((mx_4 % ( q_2 ) ) = 0)) (PreH52 : (0 <= z)) (PreH53 : (z <= 2)) (PreH54 : (0 <= ans_2)) (PreH55 : (ans_2 <= n)) (PreH56 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH57 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH58 : (CopyMaxState original copied n mx_4 )) (PreH59 : (LcmPrefixState copied n mx_4 all_3 )) (PreH60 : (Permutation copied sorted )) (PreH61 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH62 : ((mx_3 % ( q ) ) = 0)) (PreH63 : ((q * q ) <= mx_3)) (PreH64 : (a_3 <> 0)) (PreH65 : (n = ((@Zlength Z) (original)))) (PreH66 : (((@Zlength Z) (copied)) = n)) (PreH67 : (((@Zlength Z) (sorted)) = n)) (PreH68 : (1 <= n)) (PreH69 : (n <= 2000)) (PreH70 : (1 <= mx_3)) (PreH71 : (mx_3 <= 1000000000)) (PreH72 : (all_2 = mx_3)) (PreH73 : (1 <= q)) (PreH74 : (q <= 31624)) (PreH75 : (0 <= ans)) (PreH76 : (ans <= n)) (PreH77 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH78 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH79 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH80 : (CopyMaxState original copied n mx_3 )) (PreH81 : (LcmPrefixState copied n mx_3 all_2 )) (PreH82 : (Permutation copied sorted )) (PreH83 : (DivisorBestState original mx_3 q 0 ans )) (PreH84 : (a_2 <> 0)) (PreH85 : (n = ((@Zlength Z) (original)))) (PreH86 : (((@Zlength Z) (copied)) = n)) (PreH87 : (((@Zlength Z) (sorted)) = n)) (PreH88 : (1 <= n)) (PreH89 : (n <= 2000)) (PreH90 : (1 <= all)) (PreH91 : (all <= 1000000000)) (PreH92 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH93 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH94 : (CopyMaxState original copied n all )) (PreH95 : (LcmPrefixState copied n all all )) (PreH96 : (Permutation copied sorted )) (PreH97 : (Permutation copied sorted )) (PreH98 : (((@Zlength Z) (sorted)) = n)) (PreH99 : (all = mx_2)) (PreH100 : (i >= n)) (PreH101 : (a_2 <> 0)) (PreH102 : (n = ((@Zlength Z) (original)))) (PreH103 : (((@Zlength Z) (copied)) = n)) (PreH104 : (1 <= n)) (PreH105 : (n <= 2000)) (PreH106 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH107 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH108 : (1 <= mx_2)) (PreH109 : (mx_2 <= 1000000000)) (PreH110 : (0 <= i)) (PreH111 : (i <= n)) (PreH112 : (1 <= all)) (PreH113 : (all <= (mx_2 + 1 ))) (PreH114 : (CopyMaxState original copied n mx_2 )) (PreH115 : (LcmPrefixState copied i mx_2 all )) (PreH116 : (finished_i >= n)) (PreH117 : (a <> 0)) (PreH118 : (n = ((@Zlength Z) (original)))) (PreH119 : (1 <= n)) (PreH120 : (n <= 2000)) (PreH121 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH122 : (0 <= finished_i)) (PreH123 : (finished_i <= n)) (PreH124 : (0 <= mx)) (PreH125 : (mx <= 1000000000)) (PreH126 : (CopyMaxState original copied finished_i mx )) (PreH127 : (retval <> 0)) (PreH128 : (original = input_values)) (PreH129 : (n = ((@Zlength Z) (original)))) (PreH130 : (1 <= n)) (PreH131 : (n <= 2000)) (PreH132 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  (IntArray.full a_5 n sorted )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a_5)
  **  ((( &( "mx" ) )) # Int  |-> mx_5)
  **  ((( &( "all" ) )) # Int64  |-> all_4)
  **  ((( &( "q" ) )) # Int  |-> q_3)
  **  ((( &( "z" ) )) # Int  |-> z_2)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "ans" ) )) # Int  |-> ans_3)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "present" ) )) # Int  |-> present)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  (IntArray.full input n original )
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_28 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z) (a_5: Z) (mx_5: Z) (all_4: Z) (q_3: Z) (z_2: Z) (d: Z) (ans_3: Z) (i_2: Z) (present: Z) (count: Z) (l: Z)  (PreH1 : ((d % ( (Znth i_2 sorted 0) ) ) = 0)) (PreH2 : ((Znth i_2 sorted 0) = d)) (PreH3 : (i_2 < n)) (PreH4 : (a_5 <> 0)) (PreH5 : (n = ((@Zlength Z) (original)))) (PreH6 : (((@Zlength Z) (copied)) = n)) (PreH7 : (((@Zlength Z) (sorted)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : (1 <= mx_5)) (PreH11 : (mx_5 <= 1000000000)) (PreH12 : (all_4 = mx_5)) (PreH13 : (1 <= q_3)) (PreH14 : (q_3 <= 31623)) (PreH15 : ((q_3 * q_3 ) <= mx_5)) (PreH16 : ((mx_5 % ( q_3 ) ) = 0)) (PreH17 : (0 <= z_2)) (PreH18 : (z_2 < 2)) (PreH19 : (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0))) (PreH20 : (1 <= d)) (PreH21 : (d <= mx_5)) (PreH22 : (0 <= ans_3)) (PreH23 : (ans_3 <= n)) (PreH24 : (0 <= i_2)) (PreH25 : (i_2 <= n)) (PreH26 : (0 <= present)) (PreH27 : (present <= 1)) (PreH28 : (0 <= count)) (PreH29 : (count <= i_2)) (PreH30 : (1 <= l)) (PreH31 : (l <= (d + 1 ))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH33 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH34 : (CopyMaxState original copied n mx_5 )) (PreH35 : (LcmPrefixState copied n mx_5 all_4 )) (PreH36 : (Permutation copied sorted )) (PreH37 : (DivisorBestState original mx_5 q_3 z_2 ans_3 )) (PreH38 : (DivisorScanState sorted d i_2 present count l )) (PreH39 : (z < 2)) (PreH40 : (a_4 <> 0)) (PreH41 : (n = ((@Zlength Z) (original)))) (PreH42 : (((@Zlength Z) (copied)) = n)) (PreH43 : (((@Zlength Z) (sorted)) = n)) (PreH44 : (1 <= n)) (PreH45 : (n <= 2000)) (PreH46 : (1 <= mx_4)) (PreH47 : (mx_4 <= 1000000000)) (PreH48 : (all_3 = mx_4)) (PreH49 : (1 <= q_2)) (PreH50 : (q_2 <= 31623)) (PreH51 : ((q_2 * q_2 ) <= mx_4)) (PreH52 : ((mx_4 % ( q_2 ) ) = 0)) (PreH53 : (0 <= z)) (PreH54 : (z <= 2)) (PreH55 : (0 <= ans_2)) (PreH56 : (ans_2 <= n)) (PreH57 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH58 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH59 : (CopyMaxState original copied n mx_4 )) (PreH60 : (LcmPrefixState copied n mx_4 all_3 )) (PreH61 : (Permutation copied sorted )) (PreH62 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH63 : ((mx_3 % ( q ) ) = 0)) (PreH64 : ((q * q ) <= mx_3)) (PreH65 : (a_3 <> 0)) (PreH66 : (n = ((@Zlength Z) (original)))) (PreH67 : (((@Zlength Z) (copied)) = n)) (PreH68 : (((@Zlength Z) (sorted)) = n)) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : (1 <= mx_3)) (PreH72 : (mx_3 <= 1000000000)) (PreH73 : (all_2 = mx_3)) (PreH74 : (1 <= q)) (PreH75 : (q <= 31624)) (PreH76 : (0 <= ans)) (PreH77 : (ans <= n)) (PreH78 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH79 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH80 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH81 : (CopyMaxState original copied n mx_3 )) (PreH82 : (LcmPrefixState copied n mx_3 all_2 )) (PreH83 : (Permutation copied sorted )) (PreH84 : (DivisorBestState original mx_3 q 0 ans )) (PreH85 : (a_2 <> 0)) (PreH86 : (n = ((@Zlength Z) (original)))) (PreH87 : (((@Zlength Z) (copied)) = n)) (PreH88 : (((@Zlength Z) (sorted)) = n)) (PreH89 : (1 <= n)) (PreH90 : (n <= 2000)) (PreH91 : (1 <= all)) (PreH92 : (all <= 1000000000)) (PreH93 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH94 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH95 : (CopyMaxState original copied n all )) (PreH96 : (LcmPrefixState copied n all all )) (PreH97 : (Permutation copied sorted )) (PreH98 : (Permutation copied sorted )) (PreH99 : (((@Zlength Z) (sorted)) = n)) (PreH100 : (all = mx_2)) (PreH101 : (i >= n)) (PreH102 : (a_2 <> 0)) (PreH103 : (n = ((@Zlength Z) (original)))) (PreH104 : (((@Zlength Z) (copied)) = n)) (PreH105 : (1 <= n)) (PreH106 : (n <= 2000)) (PreH107 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH108 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH109 : (1 <= mx_2)) (PreH110 : (mx_2 <= 1000000000)) (PreH111 : (0 <= i)) (PreH112 : (i <= n)) (PreH113 : (1 <= all)) (PreH114 : (all <= (mx_2 + 1 ))) (PreH115 : (CopyMaxState original copied n mx_2 )) (PreH116 : (LcmPrefixState copied i mx_2 all )) (PreH117 : (finished_i >= n)) (PreH118 : (a <> 0)) (PreH119 : (n = ((@Zlength Z) (original)))) (PreH120 : (1 <= n)) (PreH121 : (n <= 2000)) (PreH122 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH123 : (0 <= finished_i)) (PreH124 : (finished_i <= n)) (PreH125 : (0 <= mx)) (PreH126 : (mx <= 1000000000)) (PreH127 : (CopyMaxState original copied finished_i mx )) (PreH128 : (retval <> 0)) (PreH129 : (original = input_values)) (PreH130 : (n = ((@Zlength Z) (original)))) (PreH131 : (1 <= n)) (PreH132 : (n <= 2000)) (PreH133 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  (IntArray.full a_5 n sorted )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a_5)
  **  ((( &( "mx" ) )) # Int  |-> mx_5)
  **  ((( &( "all" ) )) # Int64  |-> all_4)
  **  ((( &( "q" ) )) # Int  |-> q_3)
  **  ((( &( "z" ) )) # Int  |-> z_2)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "ans" ) )) # Int  |-> ans_3)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "present" ) )) # Int  |-> 1)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  (IntArray.full input n original )
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) )
&&
(FnPtrSpec.cmp_int.default))
|--
  “ ((count + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (count + 1 )) ”
.

Definition solver_safety_wit_29 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z) (a_5: Z) (mx_5: Z) (all_4: Z) (q_3: Z) (z_2: Z) (d: Z) (ans_3: Z) (i_2: Z) (present: Z) (count: Z) (l: Z)  (PreH1 : ((d % ( (Znth i_2 sorted 0) ) ) = 0)) (PreH2 : ((Znth i_2 sorted 0) = d)) (PreH3 : (i_2 < n)) (PreH4 : (a_5 <> 0)) (PreH5 : (n = ((@Zlength Z) (original)))) (PreH6 : (((@Zlength Z) (copied)) = n)) (PreH7 : (((@Zlength Z) (sorted)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : (1 <= mx_5)) (PreH11 : (mx_5 <= 1000000000)) (PreH12 : (all_4 = mx_5)) (PreH13 : (1 <= q_3)) (PreH14 : (q_3 <= 31623)) (PreH15 : ((q_3 * q_3 ) <= mx_5)) (PreH16 : ((mx_5 % ( q_3 ) ) = 0)) (PreH17 : (0 <= z_2)) (PreH18 : (z_2 < 2)) (PreH19 : (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0))) (PreH20 : (1 <= d)) (PreH21 : (d <= mx_5)) (PreH22 : (0 <= ans_3)) (PreH23 : (ans_3 <= n)) (PreH24 : (0 <= i_2)) (PreH25 : (i_2 <= n)) (PreH26 : (0 <= present)) (PreH27 : (present <= 1)) (PreH28 : (0 <= count)) (PreH29 : (count <= i_2)) (PreH30 : (1 <= l)) (PreH31 : (l <= (d + 1 ))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH33 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH34 : (CopyMaxState original copied n mx_5 )) (PreH35 : (LcmPrefixState copied n mx_5 all_4 )) (PreH36 : (Permutation copied sorted )) (PreH37 : (DivisorBestState original mx_5 q_3 z_2 ans_3 )) (PreH38 : (DivisorScanState sorted d i_2 present count l )) (PreH39 : (z < 2)) (PreH40 : (a_4 <> 0)) (PreH41 : (n = ((@Zlength Z) (original)))) (PreH42 : (((@Zlength Z) (copied)) = n)) (PreH43 : (((@Zlength Z) (sorted)) = n)) (PreH44 : (1 <= n)) (PreH45 : (n <= 2000)) (PreH46 : (1 <= mx_4)) (PreH47 : (mx_4 <= 1000000000)) (PreH48 : (all_3 = mx_4)) (PreH49 : (1 <= q_2)) (PreH50 : (q_2 <= 31623)) (PreH51 : ((q_2 * q_2 ) <= mx_4)) (PreH52 : ((mx_4 % ( q_2 ) ) = 0)) (PreH53 : (0 <= z)) (PreH54 : (z <= 2)) (PreH55 : (0 <= ans_2)) (PreH56 : (ans_2 <= n)) (PreH57 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH58 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH59 : (CopyMaxState original copied n mx_4 )) (PreH60 : (LcmPrefixState copied n mx_4 all_3 )) (PreH61 : (Permutation copied sorted )) (PreH62 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH63 : ((mx_3 % ( q ) ) = 0)) (PreH64 : ((q * q ) <= mx_3)) (PreH65 : (a_3 <> 0)) (PreH66 : (n = ((@Zlength Z) (original)))) (PreH67 : (((@Zlength Z) (copied)) = n)) (PreH68 : (((@Zlength Z) (sorted)) = n)) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : (1 <= mx_3)) (PreH72 : (mx_3 <= 1000000000)) (PreH73 : (all_2 = mx_3)) (PreH74 : (1 <= q)) (PreH75 : (q <= 31624)) (PreH76 : (0 <= ans)) (PreH77 : (ans <= n)) (PreH78 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH79 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH80 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH81 : (CopyMaxState original copied n mx_3 )) (PreH82 : (LcmPrefixState copied n mx_3 all_2 )) (PreH83 : (Permutation copied sorted )) (PreH84 : (DivisorBestState original mx_3 q 0 ans )) (PreH85 : (a_2 <> 0)) (PreH86 : (n = ((@Zlength Z) (original)))) (PreH87 : (((@Zlength Z) (copied)) = n)) (PreH88 : (((@Zlength Z) (sorted)) = n)) (PreH89 : (1 <= n)) (PreH90 : (n <= 2000)) (PreH91 : (1 <= all)) (PreH92 : (all <= 1000000000)) (PreH93 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH94 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH95 : (CopyMaxState original copied n all )) (PreH96 : (LcmPrefixState copied n all all )) (PreH97 : (Permutation copied sorted )) (PreH98 : (Permutation copied sorted )) (PreH99 : (((@Zlength Z) (sorted)) = n)) (PreH100 : (all = mx_2)) (PreH101 : (i >= n)) (PreH102 : (a_2 <> 0)) (PreH103 : (n = ((@Zlength Z) (original)))) (PreH104 : (((@Zlength Z) (copied)) = n)) (PreH105 : (1 <= n)) (PreH106 : (n <= 2000)) (PreH107 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH108 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH109 : (1 <= mx_2)) (PreH110 : (mx_2 <= 1000000000)) (PreH111 : (0 <= i)) (PreH112 : (i <= n)) (PreH113 : (1 <= all)) (PreH114 : (all <= (mx_2 + 1 ))) (PreH115 : (CopyMaxState original copied n mx_2 )) (PreH116 : (LcmPrefixState copied i mx_2 all )) (PreH117 : (finished_i >= n)) (PreH118 : (a <> 0)) (PreH119 : (n = ((@Zlength Z) (original)))) (PreH120 : (1 <= n)) (PreH121 : (n <= 2000)) (PreH122 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH123 : (0 <= finished_i)) (PreH124 : (finished_i <= n)) (PreH125 : (0 <= mx)) (PreH126 : (mx <= 1000000000)) (PreH127 : (CopyMaxState original copied finished_i mx )) (PreH128 : (retval <> 0)) (PreH129 : (original = input_values)) (PreH130 : (n = ((@Zlength Z) (original)))) (PreH131 : (1 <= n)) (PreH132 : (n <= 2000)) (PreH133 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  (IntArray.full a_5 n sorted )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a_5)
  **  ((( &( "mx" ) )) # Int  |-> mx_5)
  **  ((( &( "all" ) )) # Int64  |-> all_4)
  **  ((( &( "q" ) )) # Int  |-> q_3)
  **  ((( &( "z" ) )) # Int  |-> z_2)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "ans" ) )) # Int  |-> ans_3)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "present" ) )) # Int  |-> 1)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  (IntArray.full input n original )
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_30 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z) (a_5: Z) (mx_5: Z) (all_4: Z) (q_3: Z) (z_2: Z) (d: Z) (ans_3: Z) (i_2: Z) (present: Z) (count: Z) (l: Z)  (PreH1 : ((d % ( (Znth i_2 sorted 0) ) ) = 0)) (PreH2 : ((Znth i_2 sorted 0) <> d)) (PreH3 : (i_2 < n)) (PreH4 : (a_5 <> 0)) (PreH5 : (n = ((@Zlength Z) (original)))) (PreH6 : (((@Zlength Z) (copied)) = n)) (PreH7 : (((@Zlength Z) (sorted)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : (1 <= mx_5)) (PreH11 : (mx_5 <= 1000000000)) (PreH12 : (all_4 = mx_5)) (PreH13 : (1 <= q_3)) (PreH14 : (q_3 <= 31623)) (PreH15 : ((q_3 * q_3 ) <= mx_5)) (PreH16 : ((mx_5 % ( q_3 ) ) = 0)) (PreH17 : (0 <= z_2)) (PreH18 : (z_2 < 2)) (PreH19 : (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0))) (PreH20 : (1 <= d)) (PreH21 : (d <= mx_5)) (PreH22 : (0 <= ans_3)) (PreH23 : (ans_3 <= n)) (PreH24 : (0 <= i_2)) (PreH25 : (i_2 <= n)) (PreH26 : (0 <= present)) (PreH27 : (present <= 1)) (PreH28 : (0 <= count)) (PreH29 : (count <= i_2)) (PreH30 : (1 <= l)) (PreH31 : (l <= (d + 1 ))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH33 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH34 : (CopyMaxState original copied n mx_5 )) (PreH35 : (LcmPrefixState copied n mx_5 all_4 )) (PreH36 : (Permutation copied sorted )) (PreH37 : (DivisorBestState original mx_5 q_3 z_2 ans_3 )) (PreH38 : (DivisorScanState sorted d i_2 present count l )) (PreH39 : (z < 2)) (PreH40 : (a_4 <> 0)) (PreH41 : (n = ((@Zlength Z) (original)))) (PreH42 : (((@Zlength Z) (copied)) = n)) (PreH43 : (((@Zlength Z) (sorted)) = n)) (PreH44 : (1 <= n)) (PreH45 : (n <= 2000)) (PreH46 : (1 <= mx_4)) (PreH47 : (mx_4 <= 1000000000)) (PreH48 : (all_3 = mx_4)) (PreH49 : (1 <= q_2)) (PreH50 : (q_2 <= 31623)) (PreH51 : ((q_2 * q_2 ) <= mx_4)) (PreH52 : ((mx_4 % ( q_2 ) ) = 0)) (PreH53 : (0 <= z)) (PreH54 : (z <= 2)) (PreH55 : (0 <= ans_2)) (PreH56 : (ans_2 <= n)) (PreH57 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH58 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH59 : (CopyMaxState original copied n mx_4 )) (PreH60 : (LcmPrefixState copied n mx_4 all_3 )) (PreH61 : (Permutation copied sorted )) (PreH62 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH63 : ((mx_3 % ( q ) ) = 0)) (PreH64 : ((q * q ) <= mx_3)) (PreH65 : (a_3 <> 0)) (PreH66 : (n = ((@Zlength Z) (original)))) (PreH67 : (((@Zlength Z) (copied)) = n)) (PreH68 : (((@Zlength Z) (sorted)) = n)) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : (1 <= mx_3)) (PreH72 : (mx_3 <= 1000000000)) (PreH73 : (all_2 = mx_3)) (PreH74 : (1 <= q)) (PreH75 : (q <= 31624)) (PreH76 : (0 <= ans)) (PreH77 : (ans <= n)) (PreH78 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH79 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH80 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH81 : (CopyMaxState original copied n mx_3 )) (PreH82 : (LcmPrefixState copied n mx_3 all_2 )) (PreH83 : (Permutation copied sorted )) (PreH84 : (DivisorBestState original mx_3 q 0 ans )) (PreH85 : (a_2 <> 0)) (PreH86 : (n = ((@Zlength Z) (original)))) (PreH87 : (((@Zlength Z) (copied)) = n)) (PreH88 : (((@Zlength Z) (sorted)) = n)) (PreH89 : (1 <= n)) (PreH90 : (n <= 2000)) (PreH91 : (1 <= all)) (PreH92 : (all <= 1000000000)) (PreH93 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH94 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH95 : (CopyMaxState original copied n all )) (PreH96 : (LcmPrefixState copied n all all )) (PreH97 : (Permutation copied sorted )) (PreH98 : (Permutation copied sorted )) (PreH99 : (((@Zlength Z) (sorted)) = n)) (PreH100 : (all = mx_2)) (PreH101 : (i >= n)) (PreH102 : (a_2 <> 0)) (PreH103 : (n = ((@Zlength Z) (original)))) (PreH104 : (((@Zlength Z) (copied)) = n)) (PreH105 : (1 <= n)) (PreH106 : (n <= 2000)) (PreH107 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH108 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH109 : (1 <= mx_2)) (PreH110 : (mx_2 <= 1000000000)) (PreH111 : (0 <= i)) (PreH112 : (i <= n)) (PreH113 : (1 <= all)) (PreH114 : (all <= (mx_2 + 1 ))) (PreH115 : (CopyMaxState original copied n mx_2 )) (PreH116 : (LcmPrefixState copied i mx_2 all )) (PreH117 : (finished_i >= n)) (PreH118 : (a <> 0)) (PreH119 : (n = ((@Zlength Z) (original)))) (PreH120 : (1 <= n)) (PreH121 : (n <= 2000)) (PreH122 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH123 : (0 <= finished_i)) (PreH124 : (finished_i <= n)) (PreH125 : (0 <= mx)) (PreH126 : (mx <= 1000000000)) (PreH127 : (CopyMaxState original copied finished_i mx )) (PreH128 : (retval <> 0)) (PreH129 : (original = input_values)) (PreH130 : (n = ((@Zlength Z) (original)))) (PreH131 : (1 <= n)) (PreH132 : (n <= 2000)) (PreH133 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  (IntArray.full a_5 n sorted )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a_5)
  **  ((( &( "mx" ) )) # Int  |-> mx_5)
  **  ((( &( "all" ) )) # Int64  |-> all_4)
  **  ((( &( "q" ) )) # Int  |-> q_3)
  **  ((( &( "z" ) )) # Int  |-> z_2)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "ans" ) )) # Int  |-> ans_3)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "present" ) )) # Int  |-> present)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  (IntArray.full input n original )
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) )
&&
(FnPtrSpec.cmp_int.default))
|--
  “ ((count + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (count + 1 )) ”
.

Definition solver_safety_wit_31 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z) (a_5: Z) (mx_5: Z) (all_4: Z) (q_3: Z) (z_2: Z) (d: Z) (ans_3: Z) (i_2: Z) (present: Z) (count: Z) (l: Z)  (PreH1 : ((d % ( (Znth i_2 sorted 0) ) ) = 0)) (PreH2 : ((Znth i_2 sorted 0) <> d)) (PreH3 : (i_2 < n)) (PreH4 : (a_5 <> 0)) (PreH5 : (n = ((@Zlength Z) (original)))) (PreH6 : (((@Zlength Z) (copied)) = n)) (PreH7 : (((@Zlength Z) (sorted)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : (1 <= mx_5)) (PreH11 : (mx_5 <= 1000000000)) (PreH12 : (all_4 = mx_5)) (PreH13 : (1 <= q_3)) (PreH14 : (q_3 <= 31623)) (PreH15 : ((q_3 * q_3 ) <= mx_5)) (PreH16 : ((mx_5 % ( q_3 ) ) = 0)) (PreH17 : (0 <= z_2)) (PreH18 : (z_2 < 2)) (PreH19 : (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0))) (PreH20 : (1 <= d)) (PreH21 : (d <= mx_5)) (PreH22 : (0 <= ans_3)) (PreH23 : (ans_3 <= n)) (PreH24 : (0 <= i_2)) (PreH25 : (i_2 <= n)) (PreH26 : (0 <= present)) (PreH27 : (present <= 1)) (PreH28 : (0 <= count)) (PreH29 : (count <= i_2)) (PreH30 : (1 <= l)) (PreH31 : (l <= (d + 1 ))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH33 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH34 : (CopyMaxState original copied n mx_5 )) (PreH35 : (LcmPrefixState copied n mx_5 all_4 )) (PreH36 : (Permutation copied sorted )) (PreH37 : (DivisorBestState original mx_5 q_3 z_2 ans_3 )) (PreH38 : (DivisorScanState sorted d i_2 present count l )) (PreH39 : (z < 2)) (PreH40 : (a_4 <> 0)) (PreH41 : (n = ((@Zlength Z) (original)))) (PreH42 : (((@Zlength Z) (copied)) = n)) (PreH43 : (((@Zlength Z) (sorted)) = n)) (PreH44 : (1 <= n)) (PreH45 : (n <= 2000)) (PreH46 : (1 <= mx_4)) (PreH47 : (mx_4 <= 1000000000)) (PreH48 : (all_3 = mx_4)) (PreH49 : (1 <= q_2)) (PreH50 : (q_2 <= 31623)) (PreH51 : ((q_2 * q_2 ) <= mx_4)) (PreH52 : ((mx_4 % ( q_2 ) ) = 0)) (PreH53 : (0 <= z)) (PreH54 : (z <= 2)) (PreH55 : (0 <= ans_2)) (PreH56 : (ans_2 <= n)) (PreH57 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH58 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH59 : (CopyMaxState original copied n mx_4 )) (PreH60 : (LcmPrefixState copied n mx_4 all_3 )) (PreH61 : (Permutation copied sorted )) (PreH62 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH63 : ((mx_3 % ( q ) ) = 0)) (PreH64 : ((q * q ) <= mx_3)) (PreH65 : (a_3 <> 0)) (PreH66 : (n = ((@Zlength Z) (original)))) (PreH67 : (((@Zlength Z) (copied)) = n)) (PreH68 : (((@Zlength Z) (sorted)) = n)) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : (1 <= mx_3)) (PreH72 : (mx_3 <= 1000000000)) (PreH73 : (all_2 = mx_3)) (PreH74 : (1 <= q)) (PreH75 : (q <= 31624)) (PreH76 : (0 <= ans)) (PreH77 : (ans <= n)) (PreH78 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH79 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH80 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH81 : (CopyMaxState original copied n mx_3 )) (PreH82 : (LcmPrefixState copied n mx_3 all_2 )) (PreH83 : (Permutation copied sorted )) (PreH84 : (DivisorBestState original mx_3 q 0 ans )) (PreH85 : (a_2 <> 0)) (PreH86 : (n = ((@Zlength Z) (original)))) (PreH87 : (((@Zlength Z) (copied)) = n)) (PreH88 : (((@Zlength Z) (sorted)) = n)) (PreH89 : (1 <= n)) (PreH90 : (n <= 2000)) (PreH91 : (1 <= all)) (PreH92 : (all <= 1000000000)) (PreH93 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH94 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH95 : (CopyMaxState original copied n all )) (PreH96 : (LcmPrefixState copied n all all )) (PreH97 : (Permutation copied sorted )) (PreH98 : (Permutation copied sorted )) (PreH99 : (((@Zlength Z) (sorted)) = n)) (PreH100 : (all = mx_2)) (PreH101 : (i >= n)) (PreH102 : (a_2 <> 0)) (PreH103 : (n = ((@Zlength Z) (original)))) (PreH104 : (((@Zlength Z) (copied)) = n)) (PreH105 : (1 <= n)) (PreH106 : (n <= 2000)) (PreH107 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH108 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH109 : (1 <= mx_2)) (PreH110 : (mx_2 <= 1000000000)) (PreH111 : (0 <= i)) (PreH112 : (i <= n)) (PreH113 : (1 <= all)) (PreH114 : (all <= (mx_2 + 1 ))) (PreH115 : (CopyMaxState original copied n mx_2 )) (PreH116 : (LcmPrefixState copied i mx_2 all )) (PreH117 : (finished_i >= n)) (PreH118 : (a <> 0)) (PreH119 : (n = ((@Zlength Z) (original)))) (PreH120 : (1 <= n)) (PreH121 : (n <= 2000)) (PreH122 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH123 : (0 <= finished_i)) (PreH124 : (finished_i <= n)) (PreH125 : (0 <= mx)) (PreH126 : (mx <= 1000000000)) (PreH127 : (CopyMaxState original copied finished_i mx )) (PreH128 : (retval <> 0)) (PreH129 : (original = input_values)) (PreH130 : (n = ((@Zlength Z) (original)))) (PreH131 : (1 <= n)) (PreH132 : (n <= 2000)) (PreH133 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  (IntArray.full a_5 n sorted )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a_5)
  **  ((( &( "mx" ) )) # Int  |-> mx_5)
  **  ((( &( "all" ) )) # Int64  |-> all_4)
  **  ((( &( "q" ) )) # Int  |-> q_3)
  **  ((( &( "z" ) )) # Int  |-> z_2)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "ans" ) )) # Int  |-> ans_3)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "present" ) )) # Int  |-> present)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  (IntArray.full input n original )
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_32 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z) (a_5: Z) (mx_5: Z) (all_4: Z) (q_3: Z) (z_2: Z) (d: Z) (ans_3: Z) (i_2: Z) (present: Z) (count: Z) (l: Z) (retval_2: Z)  (PreH1 : (1 <= retval_2)) (PreH2 : (retval_2 <= (d + 1 ))) (PreH3 : (LcmCapValue l (Znth i_2 sorted 0) d retval_2 )) (PreH4 : ((d % ( (Znth i_2 sorted 0) ) ) = 0)) (PreH5 : ((Znth i_2 sorted 0) = d)) (PreH6 : (i_2 < n)) (PreH7 : (a_5 <> 0)) (PreH8 : (n = ((@Zlength Z) (original)))) (PreH9 : (((@Zlength Z) (copied)) = n)) (PreH10 : (((@Zlength Z) (sorted)) = n)) (PreH11 : (1 <= n)) (PreH12 : (n <= 2000)) (PreH13 : (1 <= mx_5)) (PreH14 : (mx_5 <= 1000000000)) (PreH15 : (all_4 = mx_5)) (PreH16 : (1 <= q_3)) (PreH17 : (q_3 <= 31623)) (PreH18 : ((q_3 * q_3 ) <= mx_5)) (PreH19 : ((mx_5 % ( q_3 ) ) = 0)) (PreH20 : (0 <= z_2)) (PreH21 : (z_2 < 2)) (PreH22 : (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0))) (PreH23 : (1 <= d)) (PreH24 : (d <= mx_5)) (PreH25 : (0 <= ans_3)) (PreH26 : (ans_3 <= n)) (PreH27 : (0 <= i_2)) (PreH28 : (i_2 <= n)) (PreH29 : (0 <= present)) (PreH30 : (present <= 1)) (PreH31 : (0 <= count)) (PreH32 : (count <= i_2)) (PreH33 : (1 <= l)) (PreH34 : (l <= (d + 1 ))) (PreH35 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH37 : (CopyMaxState original copied n mx_5 )) (PreH38 : (LcmPrefixState copied n mx_5 all_4 )) (PreH39 : (Permutation copied sorted )) (PreH40 : (DivisorBestState original mx_5 q_3 z_2 ans_3 )) (PreH41 : (DivisorScanState sorted d i_2 present count l )) (PreH42 : (z < 2)) (PreH43 : (a_4 <> 0)) (PreH44 : (n = ((@Zlength Z) (original)))) (PreH45 : (((@Zlength Z) (copied)) = n)) (PreH46 : (((@Zlength Z) (sorted)) = n)) (PreH47 : (1 <= n)) (PreH48 : (n <= 2000)) (PreH49 : (1 <= mx_4)) (PreH50 : (mx_4 <= 1000000000)) (PreH51 : (all_3 = mx_4)) (PreH52 : (1 <= q_2)) (PreH53 : (q_2 <= 31623)) (PreH54 : ((q_2 * q_2 ) <= mx_4)) (PreH55 : ((mx_4 % ( q_2 ) ) = 0)) (PreH56 : (0 <= z)) (PreH57 : (z <= 2)) (PreH58 : (0 <= ans_2)) (PreH59 : (ans_2 <= n)) (PreH60 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH61 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH62 : (CopyMaxState original copied n mx_4 )) (PreH63 : (LcmPrefixState copied n mx_4 all_3 )) (PreH64 : (Permutation copied sorted )) (PreH65 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH66 : ((mx_3 % ( q ) ) = 0)) (PreH67 : ((q * q ) <= mx_3)) (PreH68 : (a_3 <> 0)) (PreH69 : (n = ((@Zlength Z) (original)))) (PreH70 : (((@Zlength Z) (copied)) = n)) (PreH71 : (((@Zlength Z) (sorted)) = n)) (PreH72 : (1 <= n)) (PreH73 : (n <= 2000)) (PreH74 : (1 <= mx_3)) (PreH75 : (mx_3 <= 1000000000)) (PreH76 : (all_2 = mx_3)) (PreH77 : (1 <= q)) (PreH78 : (q <= 31624)) (PreH79 : (0 <= ans)) (PreH80 : (ans <= n)) (PreH81 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH82 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH83 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH84 : (CopyMaxState original copied n mx_3 )) (PreH85 : (LcmPrefixState copied n mx_3 all_2 )) (PreH86 : (Permutation copied sorted )) (PreH87 : (DivisorBestState original mx_3 q 0 ans )) (PreH88 : (a_2 <> 0)) (PreH89 : (n = ((@Zlength Z) (original)))) (PreH90 : (((@Zlength Z) (copied)) = n)) (PreH91 : (((@Zlength Z) (sorted)) = n)) (PreH92 : (1 <= n)) (PreH93 : (n <= 2000)) (PreH94 : (1 <= all)) (PreH95 : (all <= 1000000000)) (PreH96 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH97 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH98 : (CopyMaxState original copied n all )) (PreH99 : (LcmPrefixState copied n all all )) (PreH100 : (Permutation copied sorted )) (PreH101 : (Permutation copied sorted )) (PreH102 : (((@Zlength Z) (sorted)) = n)) (PreH103 : (all = mx_2)) (PreH104 : (i >= n)) (PreH105 : (a_2 <> 0)) (PreH106 : (n = ((@Zlength Z) (original)))) (PreH107 : (((@Zlength Z) (copied)) = n)) (PreH108 : (1 <= n)) (PreH109 : (n <= 2000)) (PreH110 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH111 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH112 : (1 <= mx_2)) (PreH113 : (mx_2 <= 1000000000)) (PreH114 : (0 <= i)) (PreH115 : (i <= n)) (PreH116 : (1 <= all)) (PreH117 : (all <= (mx_2 + 1 ))) (PreH118 : (CopyMaxState original copied n mx_2 )) (PreH119 : (LcmPrefixState copied i mx_2 all )) (PreH120 : (finished_i >= n)) (PreH121 : (a <> 0)) (PreH122 : (n = ((@Zlength Z) (original)))) (PreH123 : (1 <= n)) (PreH124 : (n <= 2000)) (PreH125 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH126 : (0 <= finished_i)) (PreH127 : (finished_i <= n)) (PreH128 : (0 <= mx)) (PreH129 : (mx <= 1000000000)) (PreH130 : (CopyMaxState original copied finished_i mx )) (PreH131 : (retval <> 0)) (PreH132 : (original = input_values)) (PreH133 : (n = ((@Zlength Z) (original)))) (PreH134 : (1 <= n)) (PreH135 : (n <= 2000)) (PreH136 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  (IntArray.full a_5 n sorted )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a_5)
  **  ((( &( "mx" ) )) # Int  |-> mx_5)
  **  ((( &( "all" ) )) # Int64  |-> all_4)
  **  ((( &( "q" ) )) # Int  |-> q_3)
  **  ((( &( "z" ) )) # Int  |-> z_2)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "ans" ) )) # Int  |-> ans_3)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "present" ) )) # Int  |-> 1)
  **  ((( &( "count" ) )) # Int  |-> (count + 1 ))
  **  ((( &( "l" ) )) # Int64  |-> retval_2)
  **  (IntArray.full input n original )
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) )
&&
(FnPtrSpec.cmp_int.default))
|--
  “ ((i_2 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i_2 + 1 )) ”
.

Definition solver_safety_wit_33 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z) (a_5: Z) (mx_5: Z) (all_4: Z) (q_3: Z) (z_2: Z) (d: Z) (ans_3: Z) (i_2: Z) (present: Z) (count: Z) (l: Z) (retval_2: Z)  (PreH1 : (1 <= retval_2)) (PreH2 : (retval_2 <= (d + 1 ))) (PreH3 : (LcmCapValue l (Znth i_2 sorted 0) d retval_2 )) (PreH4 : ((d % ( (Znth i_2 sorted 0) ) ) = 0)) (PreH5 : ((Znth i_2 sorted 0) = d)) (PreH6 : (i_2 < n)) (PreH7 : (a_5 <> 0)) (PreH8 : (n = ((@Zlength Z) (original)))) (PreH9 : (((@Zlength Z) (copied)) = n)) (PreH10 : (((@Zlength Z) (sorted)) = n)) (PreH11 : (1 <= n)) (PreH12 : (n <= 2000)) (PreH13 : (1 <= mx_5)) (PreH14 : (mx_5 <= 1000000000)) (PreH15 : (all_4 = mx_5)) (PreH16 : (1 <= q_3)) (PreH17 : (q_3 <= 31623)) (PreH18 : ((q_3 * q_3 ) <= mx_5)) (PreH19 : ((mx_5 % ( q_3 ) ) = 0)) (PreH20 : (0 <= z_2)) (PreH21 : (z_2 < 2)) (PreH22 : (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0))) (PreH23 : (1 <= d)) (PreH24 : (d <= mx_5)) (PreH25 : (0 <= ans_3)) (PreH26 : (ans_3 <= n)) (PreH27 : (0 <= i_2)) (PreH28 : (i_2 <= n)) (PreH29 : (0 <= present)) (PreH30 : (present <= 1)) (PreH31 : (0 <= count)) (PreH32 : (count <= i_2)) (PreH33 : (1 <= l)) (PreH34 : (l <= (d + 1 ))) (PreH35 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH37 : (CopyMaxState original copied n mx_5 )) (PreH38 : (LcmPrefixState copied n mx_5 all_4 )) (PreH39 : (Permutation copied sorted )) (PreH40 : (DivisorBestState original mx_5 q_3 z_2 ans_3 )) (PreH41 : (DivisorScanState sorted d i_2 present count l )) (PreH42 : (z < 2)) (PreH43 : (a_4 <> 0)) (PreH44 : (n = ((@Zlength Z) (original)))) (PreH45 : (((@Zlength Z) (copied)) = n)) (PreH46 : (((@Zlength Z) (sorted)) = n)) (PreH47 : (1 <= n)) (PreH48 : (n <= 2000)) (PreH49 : (1 <= mx_4)) (PreH50 : (mx_4 <= 1000000000)) (PreH51 : (all_3 = mx_4)) (PreH52 : (1 <= q_2)) (PreH53 : (q_2 <= 31623)) (PreH54 : ((q_2 * q_2 ) <= mx_4)) (PreH55 : ((mx_4 % ( q_2 ) ) = 0)) (PreH56 : (0 <= z)) (PreH57 : (z <= 2)) (PreH58 : (0 <= ans_2)) (PreH59 : (ans_2 <= n)) (PreH60 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH61 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH62 : (CopyMaxState original copied n mx_4 )) (PreH63 : (LcmPrefixState copied n mx_4 all_3 )) (PreH64 : (Permutation copied sorted )) (PreH65 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH66 : ((mx_3 % ( q ) ) = 0)) (PreH67 : ((q * q ) <= mx_3)) (PreH68 : (a_3 <> 0)) (PreH69 : (n = ((@Zlength Z) (original)))) (PreH70 : (((@Zlength Z) (copied)) = n)) (PreH71 : (((@Zlength Z) (sorted)) = n)) (PreH72 : (1 <= n)) (PreH73 : (n <= 2000)) (PreH74 : (1 <= mx_3)) (PreH75 : (mx_3 <= 1000000000)) (PreH76 : (all_2 = mx_3)) (PreH77 : (1 <= q)) (PreH78 : (q <= 31624)) (PreH79 : (0 <= ans)) (PreH80 : (ans <= n)) (PreH81 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH82 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH83 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH84 : (CopyMaxState original copied n mx_3 )) (PreH85 : (LcmPrefixState copied n mx_3 all_2 )) (PreH86 : (Permutation copied sorted )) (PreH87 : (DivisorBestState original mx_3 q 0 ans )) (PreH88 : (a_2 <> 0)) (PreH89 : (n = ((@Zlength Z) (original)))) (PreH90 : (((@Zlength Z) (copied)) = n)) (PreH91 : (((@Zlength Z) (sorted)) = n)) (PreH92 : (1 <= n)) (PreH93 : (n <= 2000)) (PreH94 : (1 <= all)) (PreH95 : (all <= 1000000000)) (PreH96 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH97 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH98 : (CopyMaxState original copied n all )) (PreH99 : (LcmPrefixState copied n all all )) (PreH100 : (Permutation copied sorted )) (PreH101 : (Permutation copied sorted )) (PreH102 : (((@Zlength Z) (sorted)) = n)) (PreH103 : (all = mx_2)) (PreH104 : (i >= n)) (PreH105 : (a_2 <> 0)) (PreH106 : (n = ((@Zlength Z) (original)))) (PreH107 : (((@Zlength Z) (copied)) = n)) (PreH108 : (1 <= n)) (PreH109 : (n <= 2000)) (PreH110 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH111 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH112 : (1 <= mx_2)) (PreH113 : (mx_2 <= 1000000000)) (PreH114 : (0 <= i)) (PreH115 : (i <= n)) (PreH116 : (1 <= all)) (PreH117 : (all <= (mx_2 + 1 ))) (PreH118 : (CopyMaxState original copied n mx_2 )) (PreH119 : (LcmPrefixState copied i mx_2 all )) (PreH120 : (finished_i >= n)) (PreH121 : (a <> 0)) (PreH122 : (n = ((@Zlength Z) (original)))) (PreH123 : (1 <= n)) (PreH124 : (n <= 2000)) (PreH125 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH126 : (0 <= finished_i)) (PreH127 : (finished_i <= n)) (PreH128 : (0 <= mx)) (PreH129 : (mx <= 1000000000)) (PreH130 : (CopyMaxState original copied finished_i mx )) (PreH131 : (retval <> 0)) (PreH132 : (original = input_values)) (PreH133 : (n = ((@Zlength Z) (original)))) (PreH134 : (1 <= n)) (PreH135 : (n <= 2000)) (PreH136 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  (IntArray.full a_5 n sorted )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a_5)
  **  ((( &( "mx" ) )) # Int  |-> mx_5)
  **  ((( &( "all" ) )) # Int64  |-> all_4)
  **  ((( &( "q" ) )) # Int  |-> q_3)
  **  ((( &( "z" ) )) # Int  |-> z_2)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "ans" ) )) # Int  |-> ans_3)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "present" ) )) # Int  |-> 1)
  **  ((( &( "count" ) )) # Int  |-> (count + 1 ))
  **  ((( &( "l" ) )) # Int64  |-> retval_2)
  **  (IntArray.full input n original )
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_34 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z) (a_5: Z) (mx_5: Z) (all_4: Z) (q_3: Z) (z_2: Z) (d: Z) (ans_3: Z) (i_2: Z) (present: Z) (count: Z) (l: Z) (retval_2: Z)  (PreH1 : (1 <= retval_2)) (PreH2 : (retval_2 <= (d + 1 ))) (PreH3 : (LcmCapValue l (Znth i_2 sorted 0) d retval_2 )) (PreH4 : ((d % ( (Znth i_2 sorted 0) ) ) = 0)) (PreH5 : ((Znth i_2 sorted 0) <> d)) (PreH6 : (i_2 < n)) (PreH7 : (a_5 <> 0)) (PreH8 : (n = ((@Zlength Z) (original)))) (PreH9 : (((@Zlength Z) (copied)) = n)) (PreH10 : (((@Zlength Z) (sorted)) = n)) (PreH11 : (1 <= n)) (PreH12 : (n <= 2000)) (PreH13 : (1 <= mx_5)) (PreH14 : (mx_5 <= 1000000000)) (PreH15 : (all_4 = mx_5)) (PreH16 : (1 <= q_3)) (PreH17 : (q_3 <= 31623)) (PreH18 : ((q_3 * q_3 ) <= mx_5)) (PreH19 : ((mx_5 % ( q_3 ) ) = 0)) (PreH20 : (0 <= z_2)) (PreH21 : (z_2 < 2)) (PreH22 : (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0))) (PreH23 : (1 <= d)) (PreH24 : (d <= mx_5)) (PreH25 : (0 <= ans_3)) (PreH26 : (ans_3 <= n)) (PreH27 : (0 <= i_2)) (PreH28 : (i_2 <= n)) (PreH29 : (0 <= present)) (PreH30 : (present <= 1)) (PreH31 : (0 <= count)) (PreH32 : (count <= i_2)) (PreH33 : (1 <= l)) (PreH34 : (l <= (d + 1 ))) (PreH35 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH37 : (CopyMaxState original copied n mx_5 )) (PreH38 : (LcmPrefixState copied n mx_5 all_4 )) (PreH39 : (Permutation copied sorted )) (PreH40 : (DivisorBestState original mx_5 q_3 z_2 ans_3 )) (PreH41 : (DivisorScanState sorted d i_2 present count l )) (PreH42 : (z < 2)) (PreH43 : (a_4 <> 0)) (PreH44 : (n = ((@Zlength Z) (original)))) (PreH45 : (((@Zlength Z) (copied)) = n)) (PreH46 : (((@Zlength Z) (sorted)) = n)) (PreH47 : (1 <= n)) (PreH48 : (n <= 2000)) (PreH49 : (1 <= mx_4)) (PreH50 : (mx_4 <= 1000000000)) (PreH51 : (all_3 = mx_4)) (PreH52 : (1 <= q_2)) (PreH53 : (q_2 <= 31623)) (PreH54 : ((q_2 * q_2 ) <= mx_4)) (PreH55 : ((mx_4 % ( q_2 ) ) = 0)) (PreH56 : (0 <= z)) (PreH57 : (z <= 2)) (PreH58 : (0 <= ans_2)) (PreH59 : (ans_2 <= n)) (PreH60 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH61 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH62 : (CopyMaxState original copied n mx_4 )) (PreH63 : (LcmPrefixState copied n mx_4 all_3 )) (PreH64 : (Permutation copied sorted )) (PreH65 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH66 : ((mx_3 % ( q ) ) = 0)) (PreH67 : ((q * q ) <= mx_3)) (PreH68 : (a_3 <> 0)) (PreH69 : (n = ((@Zlength Z) (original)))) (PreH70 : (((@Zlength Z) (copied)) = n)) (PreH71 : (((@Zlength Z) (sorted)) = n)) (PreH72 : (1 <= n)) (PreH73 : (n <= 2000)) (PreH74 : (1 <= mx_3)) (PreH75 : (mx_3 <= 1000000000)) (PreH76 : (all_2 = mx_3)) (PreH77 : (1 <= q)) (PreH78 : (q <= 31624)) (PreH79 : (0 <= ans)) (PreH80 : (ans <= n)) (PreH81 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH82 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH83 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH84 : (CopyMaxState original copied n mx_3 )) (PreH85 : (LcmPrefixState copied n mx_3 all_2 )) (PreH86 : (Permutation copied sorted )) (PreH87 : (DivisorBestState original mx_3 q 0 ans )) (PreH88 : (a_2 <> 0)) (PreH89 : (n = ((@Zlength Z) (original)))) (PreH90 : (((@Zlength Z) (copied)) = n)) (PreH91 : (((@Zlength Z) (sorted)) = n)) (PreH92 : (1 <= n)) (PreH93 : (n <= 2000)) (PreH94 : (1 <= all)) (PreH95 : (all <= 1000000000)) (PreH96 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH97 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH98 : (CopyMaxState original copied n all )) (PreH99 : (LcmPrefixState copied n all all )) (PreH100 : (Permutation copied sorted )) (PreH101 : (Permutation copied sorted )) (PreH102 : (((@Zlength Z) (sorted)) = n)) (PreH103 : (all = mx_2)) (PreH104 : (i >= n)) (PreH105 : (a_2 <> 0)) (PreH106 : (n = ((@Zlength Z) (original)))) (PreH107 : (((@Zlength Z) (copied)) = n)) (PreH108 : (1 <= n)) (PreH109 : (n <= 2000)) (PreH110 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH111 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH112 : (1 <= mx_2)) (PreH113 : (mx_2 <= 1000000000)) (PreH114 : (0 <= i)) (PreH115 : (i <= n)) (PreH116 : (1 <= all)) (PreH117 : (all <= (mx_2 + 1 ))) (PreH118 : (CopyMaxState original copied n mx_2 )) (PreH119 : (LcmPrefixState copied i mx_2 all )) (PreH120 : (finished_i >= n)) (PreH121 : (a <> 0)) (PreH122 : (n = ((@Zlength Z) (original)))) (PreH123 : (1 <= n)) (PreH124 : (n <= 2000)) (PreH125 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH126 : (0 <= finished_i)) (PreH127 : (finished_i <= n)) (PreH128 : (0 <= mx)) (PreH129 : (mx <= 1000000000)) (PreH130 : (CopyMaxState original copied finished_i mx )) (PreH131 : (retval <> 0)) (PreH132 : (original = input_values)) (PreH133 : (n = ((@Zlength Z) (original)))) (PreH134 : (1 <= n)) (PreH135 : (n <= 2000)) (PreH136 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  (IntArray.full a_5 n sorted )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a_5)
  **  ((( &( "mx" ) )) # Int  |-> mx_5)
  **  ((( &( "all" ) )) # Int64  |-> all_4)
  **  ((( &( "q" ) )) # Int  |-> q_3)
  **  ((( &( "z" ) )) # Int  |-> z_2)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "ans" ) )) # Int  |-> ans_3)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "present" ) )) # Int  |-> present)
  **  ((( &( "count" ) )) # Int  |-> (count + 1 ))
  **  ((( &( "l" ) )) # Int64  |-> retval_2)
  **  (IntArray.full input n original )
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) )
&&
(FnPtrSpec.cmp_int.default))
|--
  “ ((i_2 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i_2 + 1 )) ”
.

Definition solver_safety_wit_35 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z) (a_5: Z) (mx_5: Z) (all_4: Z) (q_3: Z) (z_2: Z) (d: Z) (ans_3: Z) (i_2: Z) (present: Z) (count: Z) (l: Z) (retval_2: Z)  (PreH1 : (1 <= retval_2)) (PreH2 : (retval_2 <= (d + 1 ))) (PreH3 : (LcmCapValue l (Znth i_2 sorted 0) d retval_2 )) (PreH4 : ((d % ( (Znth i_2 sorted 0) ) ) = 0)) (PreH5 : ((Znth i_2 sorted 0) <> d)) (PreH6 : (i_2 < n)) (PreH7 : (a_5 <> 0)) (PreH8 : (n = ((@Zlength Z) (original)))) (PreH9 : (((@Zlength Z) (copied)) = n)) (PreH10 : (((@Zlength Z) (sorted)) = n)) (PreH11 : (1 <= n)) (PreH12 : (n <= 2000)) (PreH13 : (1 <= mx_5)) (PreH14 : (mx_5 <= 1000000000)) (PreH15 : (all_4 = mx_5)) (PreH16 : (1 <= q_3)) (PreH17 : (q_3 <= 31623)) (PreH18 : ((q_3 * q_3 ) <= mx_5)) (PreH19 : ((mx_5 % ( q_3 ) ) = 0)) (PreH20 : (0 <= z_2)) (PreH21 : (z_2 < 2)) (PreH22 : (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0))) (PreH23 : (1 <= d)) (PreH24 : (d <= mx_5)) (PreH25 : (0 <= ans_3)) (PreH26 : (ans_3 <= n)) (PreH27 : (0 <= i_2)) (PreH28 : (i_2 <= n)) (PreH29 : (0 <= present)) (PreH30 : (present <= 1)) (PreH31 : (0 <= count)) (PreH32 : (count <= i_2)) (PreH33 : (1 <= l)) (PreH34 : (l <= (d + 1 ))) (PreH35 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH37 : (CopyMaxState original copied n mx_5 )) (PreH38 : (LcmPrefixState copied n mx_5 all_4 )) (PreH39 : (Permutation copied sorted )) (PreH40 : (DivisorBestState original mx_5 q_3 z_2 ans_3 )) (PreH41 : (DivisorScanState sorted d i_2 present count l )) (PreH42 : (z < 2)) (PreH43 : (a_4 <> 0)) (PreH44 : (n = ((@Zlength Z) (original)))) (PreH45 : (((@Zlength Z) (copied)) = n)) (PreH46 : (((@Zlength Z) (sorted)) = n)) (PreH47 : (1 <= n)) (PreH48 : (n <= 2000)) (PreH49 : (1 <= mx_4)) (PreH50 : (mx_4 <= 1000000000)) (PreH51 : (all_3 = mx_4)) (PreH52 : (1 <= q_2)) (PreH53 : (q_2 <= 31623)) (PreH54 : ((q_2 * q_2 ) <= mx_4)) (PreH55 : ((mx_4 % ( q_2 ) ) = 0)) (PreH56 : (0 <= z)) (PreH57 : (z <= 2)) (PreH58 : (0 <= ans_2)) (PreH59 : (ans_2 <= n)) (PreH60 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH61 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH62 : (CopyMaxState original copied n mx_4 )) (PreH63 : (LcmPrefixState copied n mx_4 all_3 )) (PreH64 : (Permutation copied sorted )) (PreH65 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH66 : ((mx_3 % ( q ) ) = 0)) (PreH67 : ((q * q ) <= mx_3)) (PreH68 : (a_3 <> 0)) (PreH69 : (n = ((@Zlength Z) (original)))) (PreH70 : (((@Zlength Z) (copied)) = n)) (PreH71 : (((@Zlength Z) (sorted)) = n)) (PreH72 : (1 <= n)) (PreH73 : (n <= 2000)) (PreH74 : (1 <= mx_3)) (PreH75 : (mx_3 <= 1000000000)) (PreH76 : (all_2 = mx_3)) (PreH77 : (1 <= q)) (PreH78 : (q <= 31624)) (PreH79 : (0 <= ans)) (PreH80 : (ans <= n)) (PreH81 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH82 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH83 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH84 : (CopyMaxState original copied n mx_3 )) (PreH85 : (LcmPrefixState copied n mx_3 all_2 )) (PreH86 : (Permutation copied sorted )) (PreH87 : (DivisorBestState original mx_3 q 0 ans )) (PreH88 : (a_2 <> 0)) (PreH89 : (n = ((@Zlength Z) (original)))) (PreH90 : (((@Zlength Z) (copied)) = n)) (PreH91 : (((@Zlength Z) (sorted)) = n)) (PreH92 : (1 <= n)) (PreH93 : (n <= 2000)) (PreH94 : (1 <= all)) (PreH95 : (all <= 1000000000)) (PreH96 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH97 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH98 : (CopyMaxState original copied n all )) (PreH99 : (LcmPrefixState copied n all all )) (PreH100 : (Permutation copied sorted )) (PreH101 : (Permutation copied sorted )) (PreH102 : (((@Zlength Z) (sorted)) = n)) (PreH103 : (all = mx_2)) (PreH104 : (i >= n)) (PreH105 : (a_2 <> 0)) (PreH106 : (n = ((@Zlength Z) (original)))) (PreH107 : (((@Zlength Z) (copied)) = n)) (PreH108 : (1 <= n)) (PreH109 : (n <= 2000)) (PreH110 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH111 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH112 : (1 <= mx_2)) (PreH113 : (mx_2 <= 1000000000)) (PreH114 : (0 <= i)) (PreH115 : (i <= n)) (PreH116 : (1 <= all)) (PreH117 : (all <= (mx_2 + 1 ))) (PreH118 : (CopyMaxState original copied n mx_2 )) (PreH119 : (LcmPrefixState copied i mx_2 all )) (PreH120 : (finished_i >= n)) (PreH121 : (a <> 0)) (PreH122 : (n = ((@Zlength Z) (original)))) (PreH123 : (1 <= n)) (PreH124 : (n <= 2000)) (PreH125 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH126 : (0 <= finished_i)) (PreH127 : (finished_i <= n)) (PreH128 : (0 <= mx)) (PreH129 : (mx <= 1000000000)) (PreH130 : (CopyMaxState original copied finished_i mx )) (PreH131 : (retval <> 0)) (PreH132 : (original = input_values)) (PreH133 : (n = ((@Zlength Z) (original)))) (PreH134 : (1 <= n)) (PreH135 : (n <= 2000)) (PreH136 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  (IntArray.full a_5 n sorted )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a_5)
  **  ((( &( "mx" ) )) # Int  |-> mx_5)
  **  ((( &( "all" ) )) # Int64  |-> all_4)
  **  ((( &( "q" ) )) # Int  |-> q_3)
  **  ((( &( "z" ) )) # Int  |-> z_2)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "ans" ) )) # Int  |-> ans_3)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "present" ) )) # Int  |-> present)
  **  ((( &( "count" ) )) # Int  |-> (count + 1 ))
  **  ((( &( "l" ) )) # Int64  |-> retval_2)
  **  (IntArray.full input n original )
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_36 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z) (a_5: Z) (mx_5: Z) (all_4: Z) (q_3: Z) (z_2: Z) (d: Z) (ans_3: Z) (i_2: Z) (present: Z) (count: Z) (l: Z)  (PreH1 : ((d % ( (Znth i_2 sorted 0) ) ) <> 0)) (PreH2 : ((Znth i_2 sorted 0) = d)) (PreH3 : (i_2 < n)) (PreH4 : (a_5 <> 0)) (PreH5 : (n = ((@Zlength Z) (original)))) (PreH6 : (((@Zlength Z) (copied)) = n)) (PreH7 : (((@Zlength Z) (sorted)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : (1 <= mx_5)) (PreH11 : (mx_5 <= 1000000000)) (PreH12 : (all_4 = mx_5)) (PreH13 : (1 <= q_3)) (PreH14 : (q_3 <= 31623)) (PreH15 : ((q_3 * q_3 ) <= mx_5)) (PreH16 : ((mx_5 % ( q_3 ) ) = 0)) (PreH17 : (0 <= z_2)) (PreH18 : (z_2 < 2)) (PreH19 : (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0))) (PreH20 : (1 <= d)) (PreH21 : (d <= mx_5)) (PreH22 : (0 <= ans_3)) (PreH23 : (ans_3 <= n)) (PreH24 : (0 <= i_2)) (PreH25 : (i_2 <= n)) (PreH26 : (0 <= present)) (PreH27 : (present <= 1)) (PreH28 : (0 <= count)) (PreH29 : (count <= i_2)) (PreH30 : (1 <= l)) (PreH31 : (l <= (d + 1 ))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH33 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH34 : (CopyMaxState original copied n mx_5 )) (PreH35 : (LcmPrefixState copied n mx_5 all_4 )) (PreH36 : (Permutation copied sorted )) (PreH37 : (DivisorBestState original mx_5 q_3 z_2 ans_3 )) (PreH38 : (DivisorScanState sorted d i_2 present count l )) (PreH39 : (z < 2)) (PreH40 : (a_4 <> 0)) (PreH41 : (n = ((@Zlength Z) (original)))) (PreH42 : (((@Zlength Z) (copied)) = n)) (PreH43 : (((@Zlength Z) (sorted)) = n)) (PreH44 : (1 <= n)) (PreH45 : (n <= 2000)) (PreH46 : (1 <= mx_4)) (PreH47 : (mx_4 <= 1000000000)) (PreH48 : (all_3 = mx_4)) (PreH49 : (1 <= q_2)) (PreH50 : (q_2 <= 31623)) (PreH51 : ((q_2 * q_2 ) <= mx_4)) (PreH52 : ((mx_4 % ( q_2 ) ) = 0)) (PreH53 : (0 <= z)) (PreH54 : (z <= 2)) (PreH55 : (0 <= ans_2)) (PreH56 : (ans_2 <= n)) (PreH57 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH58 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH59 : (CopyMaxState original copied n mx_4 )) (PreH60 : (LcmPrefixState copied n mx_4 all_3 )) (PreH61 : (Permutation copied sorted )) (PreH62 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH63 : ((mx_3 % ( q ) ) = 0)) (PreH64 : ((q * q ) <= mx_3)) (PreH65 : (a_3 <> 0)) (PreH66 : (n = ((@Zlength Z) (original)))) (PreH67 : (((@Zlength Z) (copied)) = n)) (PreH68 : (((@Zlength Z) (sorted)) = n)) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : (1 <= mx_3)) (PreH72 : (mx_3 <= 1000000000)) (PreH73 : (all_2 = mx_3)) (PreH74 : (1 <= q)) (PreH75 : (q <= 31624)) (PreH76 : (0 <= ans)) (PreH77 : (ans <= n)) (PreH78 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH79 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH80 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH81 : (CopyMaxState original copied n mx_3 )) (PreH82 : (LcmPrefixState copied n mx_3 all_2 )) (PreH83 : (Permutation copied sorted )) (PreH84 : (DivisorBestState original mx_3 q 0 ans )) (PreH85 : (a_2 <> 0)) (PreH86 : (n = ((@Zlength Z) (original)))) (PreH87 : (((@Zlength Z) (copied)) = n)) (PreH88 : (((@Zlength Z) (sorted)) = n)) (PreH89 : (1 <= n)) (PreH90 : (n <= 2000)) (PreH91 : (1 <= all)) (PreH92 : (all <= 1000000000)) (PreH93 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH94 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH95 : (CopyMaxState original copied n all )) (PreH96 : (LcmPrefixState copied n all all )) (PreH97 : (Permutation copied sorted )) (PreH98 : (Permutation copied sorted )) (PreH99 : (((@Zlength Z) (sorted)) = n)) (PreH100 : (all = mx_2)) (PreH101 : (i >= n)) (PreH102 : (a_2 <> 0)) (PreH103 : (n = ((@Zlength Z) (original)))) (PreH104 : (((@Zlength Z) (copied)) = n)) (PreH105 : (1 <= n)) (PreH106 : (n <= 2000)) (PreH107 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH108 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH109 : (1 <= mx_2)) (PreH110 : (mx_2 <= 1000000000)) (PreH111 : (0 <= i)) (PreH112 : (i <= n)) (PreH113 : (1 <= all)) (PreH114 : (all <= (mx_2 + 1 ))) (PreH115 : (CopyMaxState original copied n mx_2 )) (PreH116 : (LcmPrefixState copied i mx_2 all )) (PreH117 : (finished_i >= n)) (PreH118 : (a <> 0)) (PreH119 : (n = ((@Zlength Z) (original)))) (PreH120 : (1 <= n)) (PreH121 : (n <= 2000)) (PreH122 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH123 : (0 <= finished_i)) (PreH124 : (finished_i <= n)) (PreH125 : (0 <= mx)) (PreH126 : (mx <= 1000000000)) (PreH127 : (CopyMaxState original copied finished_i mx )) (PreH128 : (retval <> 0)) (PreH129 : (original = input_values)) (PreH130 : (n = ((@Zlength Z) (original)))) (PreH131 : (1 <= n)) (PreH132 : (n <= 2000)) (PreH133 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  (IntArray.full a_5 n sorted )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a_5)
  **  ((( &( "mx" ) )) # Int  |-> mx_5)
  **  ((( &( "all" ) )) # Int64  |-> all_4)
  **  ((( &( "q" ) )) # Int  |-> q_3)
  **  ((( &( "z" ) )) # Int  |-> z_2)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "ans" ) )) # Int  |-> ans_3)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "present" ) )) # Int  |-> 1)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  (IntArray.full input n original )
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) )
&&
(FnPtrSpec.cmp_int.default))
|--
  “ ((i_2 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i_2 + 1 )) ”
.

Definition solver_safety_wit_37 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z) (a_5: Z) (mx_5: Z) (all_4: Z) (q_3: Z) (z_2: Z) (d: Z) (ans_3: Z) (i_2: Z) (present: Z) (count: Z) (l: Z)  (PreH1 : ((d % ( (Znth i_2 sorted 0) ) ) <> 0)) (PreH2 : ((Znth i_2 sorted 0) = d)) (PreH3 : (i_2 < n)) (PreH4 : (a_5 <> 0)) (PreH5 : (n = ((@Zlength Z) (original)))) (PreH6 : (((@Zlength Z) (copied)) = n)) (PreH7 : (((@Zlength Z) (sorted)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : (1 <= mx_5)) (PreH11 : (mx_5 <= 1000000000)) (PreH12 : (all_4 = mx_5)) (PreH13 : (1 <= q_3)) (PreH14 : (q_3 <= 31623)) (PreH15 : ((q_3 * q_3 ) <= mx_5)) (PreH16 : ((mx_5 % ( q_3 ) ) = 0)) (PreH17 : (0 <= z_2)) (PreH18 : (z_2 < 2)) (PreH19 : (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0))) (PreH20 : (1 <= d)) (PreH21 : (d <= mx_5)) (PreH22 : (0 <= ans_3)) (PreH23 : (ans_3 <= n)) (PreH24 : (0 <= i_2)) (PreH25 : (i_2 <= n)) (PreH26 : (0 <= present)) (PreH27 : (present <= 1)) (PreH28 : (0 <= count)) (PreH29 : (count <= i_2)) (PreH30 : (1 <= l)) (PreH31 : (l <= (d + 1 ))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH33 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH34 : (CopyMaxState original copied n mx_5 )) (PreH35 : (LcmPrefixState copied n mx_5 all_4 )) (PreH36 : (Permutation copied sorted )) (PreH37 : (DivisorBestState original mx_5 q_3 z_2 ans_3 )) (PreH38 : (DivisorScanState sorted d i_2 present count l )) (PreH39 : (z < 2)) (PreH40 : (a_4 <> 0)) (PreH41 : (n = ((@Zlength Z) (original)))) (PreH42 : (((@Zlength Z) (copied)) = n)) (PreH43 : (((@Zlength Z) (sorted)) = n)) (PreH44 : (1 <= n)) (PreH45 : (n <= 2000)) (PreH46 : (1 <= mx_4)) (PreH47 : (mx_4 <= 1000000000)) (PreH48 : (all_3 = mx_4)) (PreH49 : (1 <= q_2)) (PreH50 : (q_2 <= 31623)) (PreH51 : ((q_2 * q_2 ) <= mx_4)) (PreH52 : ((mx_4 % ( q_2 ) ) = 0)) (PreH53 : (0 <= z)) (PreH54 : (z <= 2)) (PreH55 : (0 <= ans_2)) (PreH56 : (ans_2 <= n)) (PreH57 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH58 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH59 : (CopyMaxState original copied n mx_4 )) (PreH60 : (LcmPrefixState copied n mx_4 all_3 )) (PreH61 : (Permutation copied sorted )) (PreH62 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH63 : ((mx_3 % ( q ) ) = 0)) (PreH64 : ((q * q ) <= mx_3)) (PreH65 : (a_3 <> 0)) (PreH66 : (n = ((@Zlength Z) (original)))) (PreH67 : (((@Zlength Z) (copied)) = n)) (PreH68 : (((@Zlength Z) (sorted)) = n)) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : (1 <= mx_3)) (PreH72 : (mx_3 <= 1000000000)) (PreH73 : (all_2 = mx_3)) (PreH74 : (1 <= q)) (PreH75 : (q <= 31624)) (PreH76 : (0 <= ans)) (PreH77 : (ans <= n)) (PreH78 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH79 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH80 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH81 : (CopyMaxState original copied n mx_3 )) (PreH82 : (LcmPrefixState copied n mx_3 all_2 )) (PreH83 : (Permutation copied sorted )) (PreH84 : (DivisorBestState original mx_3 q 0 ans )) (PreH85 : (a_2 <> 0)) (PreH86 : (n = ((@Zlength Z) (original)))) (PreH87 : (((@Zlength Z) (copied)) = n)) (PreH88 : (((@Zlength Z) (sorted)) = n)) (PreH89 : (1 <= n)) (PreH90 : (n <= 2000)) (PreH91 : (1 <= all)) (PreH92 : (all <= 1000000000)) (PreH93 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH94 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH95 : (CopyMaxState original copied n all )) (PreH96 : (LcmPrefixState copied n all all )) (PreH97 : (Permutation copied sorted )) (PreH98 : (Permutation copied sorted )) (PreH99 : (((@Zlength Z) (sorted)) = n)) (PreH100 : (all = mx_2)) (PreH101 : (i >= n)) (PreH102 : (a_2 <> 0)) (PreH103 : (n = ((@Zlength Z) (original)))) (PreH104 : (((@Zlength Z) (copied)) = n)) (PreH105 : (1 <= n)) (PreH106 : (n <= 2000)) (PreH107 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH108 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH109 : (1 <= mx_2)) (PreH110 : (mx_2 <= 1000000000)) (PreH111 : (0 <= i)) (PreH112 : (i <= n)) (PreH113 : (1 <= all)) (PreH114 : (all <= (mx_2 + 1 ))) (PreH115 : (CopyMaxState original copied n mx_2 )) (PreH116 : (LcmPrefixState copied i mx_2 all )) (PreH117 : (finished_i >= n)) (PreH118 : (a <> 0)) (PreH119 : (n = ((@Zlength Z) (original)))) (PreH120 : (1 <= n)) (PreH121 : (n <= 2000)) (PreH122 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH123 : (0 <= finished_i)) (PreH124 : (finished_i <= n)) (PreH125 : (0 <= mx)) (PreH126 : (mx <= 1000000000)) (PreH127 : (CopyMaxState original copied finished_i mx )) (PreH128 : (retval <> 0)) (PreH129 : (original = input_values)) (PreH130 : (n = ((@Zlength Z) (original)))) (PreH131 : (1 <= n)) (PreH132 : (n <= 2000)) (PreH133 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  (IntArray.full a_5 n sorted )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a_5)
  **  ((( &( "mx" ) )) # Int  |-> mx_5)
  **  ((( &( "all" ) )) # Int64  |-> all_4)
  **  ((( &( "q" ) )) # Int  |-> q_3)
  **  ((( &( "z" ) )) # Int  |-> z_2)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "ans" ) )) # Int  |-> ans_3)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "present" ) )) # Int  |-> 1)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  (IntArray.full input n original )
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_38 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z) (a_5: Z) (mx_5: Z) (all_4: Z) (q_3: Z) (z_2: Z) (d: Z) (ans_3: Z) (i_2: Z) (present: Z) (count: Z) (l: Z)  (PreH1 : ((d % ( (Znth i_2 sorted 0) ) ) <> 0)) (PreH2 : ((Znth i_2 sorted 0) <> d)) (PreH3 : (i_2 < n)) (PreH4 : (a_5 <> 0)) (PreH5 : (n = ((@Zlength Z) (original)))) (PreH6 : (((@Zlength Z) (copied)) = n)) (PreH7 : (((@Zlength Z) (sorted)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : (1 <= mx_5)) (PreH11 : (mx_5 <= 1000000000)) (PreH12 : (all_4 = mx_5)) (PreH13 : (1 <= q_3)) (PreH14 : (q_3 <= 31623)) (PreH15 : ((q_3 * q_3 ) <= mx_5)) (PreH16 : ((mx_5 % ( q_3 ) ) = 0)) (PreH17 : (0 <= z_2)) (PreH18 : (z_2 < 2)) (PreH19 : (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0))) (PreH20 : (1 <= d)) (PreH21 : (d <= mx_5)) (PreH22 : (0 <= ans_3)) (PreH23 : (ans_3 <= n)) (PreH24 : (0 <= i_2)) (PreH25 : (i_2 <= n)) (PreH26 : (0 <= present)) (PreH27 : (present <= 1)) (PreH28 : (0 <= count)) (PreH29 : (count <= i_2)) (PreH30 : (1 <= l)) (PreH31 : (l <= (d + 1 ))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH33 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH34 : (CopyMaxState original copied n mx_5 )) (PreH35 : (LcmPrefixState copied n mx_5 all_4 )) (PreH36 : (Permutation copied sorted )) (PreH37 : (DivisorBestState original mx_5 q_3 z_2 ans_3 )) (PreH38 : (DivisorScanState sorted d i_2 present count l )) (PreH39 : (z < 2)) (PreH40 : (a_4 <> 0)) (PreH41 : (n = ((@Zlength Z) (original)))) (PreH42 : (((@Zlength Z) (copied)) = n)) (PreH43 : (((@Zlength Z) (sorted)) = n)) (PreH44 : (1 <= n)) (PreH45 : (n <= 2000)) (PreH46 : (1 <= mx_4)) (PreH47 : (mx_4 <= 1000000000)) (PreH48 : (all_3 = mx_4)) (PreH49 : (1 <= q_2)) (PreH50 : (q_2 <= 31623)) (PreH51 : ((q_2 * q_2 ) <= mx_4)) (PreH52 : ((mx_4 % ( q_2 ) ) = 0)) (PreH53 : (0 <= z)) (PreH54 : (z <= 2)) (PreH55 : (0 <= ans_2)) (PreH56 : (ans_2 <= n)) (PreH57 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH58 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH59 : (CopyMaxState original copied n mx_4 )) (PreH60 : (LcmPrefixState copied n mx_4 all_3 )) (PreH61 : (Permutation copied sorted )) (PreH62 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH63 : ((mx_3 % ( q ) ) = 0)) (PreH64 : ((q * q ) <= mx_3)) (PreH65 : (a_3 <> 0)) (PreH66 : (n = ((@Zlength Z) (original)))) (PreH67 : (((@Zlength Z) (copied)) = n)) (PreH68 : (((@Zlength Z) (sorted)) = n)) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : (1 <= mx_3)) (PreH72 : (mx_3 <= 1000000000)) (PreH73 : (all_2 = mx_3)) (PreH74 : (1 <= q)) (PreH75 : (q <= 31624)) (PreH76 : (0 <= ans)) (PreH77 : (ans <= n)) (PreH78 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH79 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH80 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH81 : (CopyMaxState original copied n mx_3 )) (PreH82 : (LcmPrefixState copied n mx_3 all_2 )) (PreH83 : (Permutation copied sorted )) (PreH84 : (DivisorBestState original mx_3 q 0 ans )) (PreH85 : (a_2 <> 0)) (PreH86 : (n = ((@Zlength Z) (original)))) (PreH87 : (((@Zlength Z) (copied)) = n)) (PreH88 : (((@Zlength Z) (sorted)) = n)) (PreH89 : (1 <= n)) (PreH90 : (n <= 2000)) (PreH91 : (1 <= all)) (PreH92 : (all <= 1000000000)) (PreH93 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH94 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH95 : (CopyMaxState original copied n all )) (PreH96 : (LcmPrefixState copied n all all )) (PreH97 : (Permutation copied sorted )) (PreH98 : (Permutation copied sorted )) (PreH99 : (((@Zlength Z) (sorted)) = n)) (PreH100 : (all = mx_2)) (PreH101 : (i >= n)) (PreH102 : (a_2 <> 0)) (PreH103 : (n = ((@Zlength Z) (original)))) (PreH104 : (((@Zlength Z) (copied)) = n)) (PreH105 : (1 <= n)) (PreH106 : (n <= 2000)) (PreH107 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH108 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH109 : (1 <= mx_2)) (PreH110 : (mx_2 <= 1000000000)) (PreH111 : (0 <= i)) (PreH112 : (i <= n)) (PreH113 : (1 <= all)) (PreH114 : (all <= (mx_2 + 1 ))) (PreH115 : (CopyMaxState original copied n mx_2 )) (PreH116 : (LcmPrefixState copied i mx_2 all )) (PreH117 : (finished_i >= n)) (PreH118 : (a <> 0)) (PreH119 : (n = ((@Zlength Z) (original)))) (PreH120 : (1 <= n)) (PreH121 : (n <= 2000)) (PreH122 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH123 : (0 <= finished_i)) (PreH124 : (finished_i <= n)) (PreH125 : (0 <= mx)) (PreH126 : (mx <= 1000000000)) (PreH127 : (CopyMaxState original copied finished_i mx )) (PreH128 : (retval <> 0)) (PreH129 : (original = input_values)) (PreH130 : (n = ((@Zlength Z) (original)))) (PreH131 : (1 <= n)) (PreH132 : (n <= 2000)) (PreH133 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  (IntArray.full a_5 n sorted )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a_5)
  **  ((( &( "mx" ) )) # Int  |-> mx_5)
  **  ((( &( "all" ) )) # Int64  |-> all_4)
  **  ((( &( "q" ) )) # Int  |-> q_3)
  **  ((( &( "z" ) )) # Int  |-> z_2)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "ans" ) )) # Int  |-> ans_3)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "present" ) )) # Int  |-> present)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  (IntArray.full input n original )
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) )
&&
(FnPtrSpec.cmp_int.default))
|--
  “ ((i_2 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i_2 + 1 )) ”
.

Definition solver_safety_wit_39 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z) (a_5: Z) (mx_5: Z) (all_4: Z) (q_3: Z) (z_2: Z) (d: Z) (ans_3: Z) (i_2: Z) (present: Z) (count: Z) (l: Z)  (PreH1 : ((d % ( (Znth i_2 sorted 0) ) ) <> 0)) (PreH2 : ((Znth i_2 sorted 0) <> d)) (PreH3 : (i_2 < n)) (PreH4 : (a_5 <> 0)) (PreH5 : (n = ((@Zlength Z) (original)))) (PreH6 : (((@Zlength Z) (copied)) = n)) (PreH7 : (((@Zlength Z) (sorted)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : (1 <= mx_5)) (PreH11 : (mx_5 <= 1000000000)) (PreH12 : (all_4 = mx_5)) (PreH13 : (1 <= q_3)) (PreH14 : (q_3 <= 31623)) (PreH15 : ((q_3 * q_3 ) <= mx_5)) (PreH16 : ((mx_5 % ( q_3 ) ) = 0)) (PreH17 : (0 <= z_2)) (PreH18 : (z_2 < 2)) (PreH19 : (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0))) (PreH20 : (1 <= d)) (PreH21 : (d <= mx_5)) (PreH22 : (0 <= ans_3)) (PreH23 : (ans_3 <= n)) (PreH24 : (0 <= i_2)) (PreH25 : (i_2 <= n)) (PreH26 : (0 <= present)) (PreH27 : (present <= 1)) (PreH28 : (0 <= count)) (PreH29 : (count <= i_2)) (PreH30 : (1 <= l)) (PreH31 : (l <= (d + 1 ))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH33 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH34 : (CopyMaxState original copied n mx_5 )) (PreH35 : (LcmPrefixState copied n mx_5 all_4 )) (PreH36 : (Permutation copied sorted )) (PreH37 : (DivisorBestState original mx_5 q_3 z_2 ans_3 )) (PreH38 : (DivisorScanState sorted d i_2 present count l )) (PreH39 : (z < 2)) (PreH40 : (a_4 <> 0)) (PreH41 : (n = ((@Zlength Z) (original)))) (PreH42 : (((@Zlength Z) (copied)) = n)) (PreH43 : (((@Zlength Z) (sorted)) = n)) (PreH44 : (1 <= n)) (PreH45 : (n <= 2000)) (PreH46 : (1 <= mx_4)) (PreH47 : (mx_4 <= 1000000000)) (PreH48 : (all_3 = mx_4)) (PreH49 : (1 <= q_2)) (PreH50 : (q_2 <= 31623)) (PreH51 : ((q_2 * q_2 ) <= mx_4)) (PreH52 : ((mx_4 % ( q_2 ) ) = 0)) (PreH53 : (0 <= z)) (PreH54 : (z <= 2)) (PreH55 : (0 <= ans_2)) (PreH56 : (ans_2 <= n)) (PreH57 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH58 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH59 : (CopyMaxState original copied n mx_4 )) (PreH60 : (LcmPrefixState copied n mx_4 all_3 )) (PreH61 : (Permutation copied sorted )) (PreH62 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH63 : ((mx_3 % ( q ) ) = 0)) (PreH64 : ((q * q ) <= mx_3)) (PreH65 : (a_3 <> 0)) (PreH66 : (n = ((@Zlength Z) (original)))) (PreH67 : (((@Zlength Z) (copied)) = n)) (PreH68 : (((@Zlength Z) (sorted)) = n)) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : (1 <= mx_3)) (PreH72 : (mx_3 <= 1000000000)) (PreH73 : (all_2 = mx_3)) (PreH74 : (1 <= q)) (PreH75 : (q <= 31624)) (PreH76 : (0 <= ans)) (PreH77 : (ans <= n)) (PreH78 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH79 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH80 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH81 : (CopyMaxState original copied n mx_3 )) (PreH82 : (LcmPrefixState copied n mx_3 all_2 )) (PreH83 : (Permutation copied sorted )) (PreH84 : (DivisorBestState original mx_3 q 0 ans )) (PreH85 : (a_2 <> 0)) (PreH86 : (n = ((@Zlength Z) (original)))) (PreH87 : (((@Zlength Z) (copied)) = n)) (PreH88 : (((@Zlength Z) (sorted)) = n)) (PreH89 : (1 <= n)) (PreH90 : (n <= 2000)) (PreH91 : (1 <= all)) (PreH92 : (all <= 1000000000)) (PreH93 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH94 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH95 : (CopyMaxState original copied n all )) (PreH96 : (LcmPrefixState copied n all all )) (PreH97 : (Permutation copied sorted )) (PreH98 : (Permutation copied sorted )) (PreH99 : (((@Zlength Z) (sorted)) = n)) (PreH100 : (all = mx_2)) (PreH101 : (i >= n)) (PreH102 : (a_2 <> 0)) (PreH103 : (n = ((@Zlength Z) (original)))) (PreH104 : (((@Zlength Z) (copied)) = n)) (PreH105 : (1 <= n)) (PreH106 : (n <= 2000)) (PreH107 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH108 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH109 : (1 <= mx_2)) (PreH110 : (mx_2 <= 1000000000)) (PreH111 : (0 <= i)) (PreH112 : (i <= n)) (PreH113 : (1 <= all)) (PreH114 : (all <= (mx_2 + 1 ))) (PreH115 : (CopyMaxState original copied n mx_2 )) (PreH116 : (LcmPrefixState copied i mx_2 all )) (PreH117 : (finished_i >= n)) (PreH118 : (a <> 0)) (PreH119 : (n = ((@Zlength Z) (original)))) (PreH120 : (1 <= n)) (PreH121 : (n <= 2000)) (PreH122 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH123 : (0 <= finished_i)) (PreH124 : (finished_i <= n)) (PreH125 : (0 <= mx)) (PreH126 : (mx <= 1000000000)) (PreH127 : (CopyMaxState original copied finished_i mx )) (PreH128 : (retval <> 0)) (PreH129 : (original = input_values)) (PreH130 : (n = ((@Zlength Z) (original)))) (PreH131 : (1 <= n)) (PreH132 : (n <= 2000)) (PreH133 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  (IntArray.full a_5 n sorted )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a_5)
  **  ((( &( "mx" ) )) # Int  |-> mx_5)
  **  ((( &( "all" ) )) # Int64  |-> all_4)
  **  ((( &( "q" ) )) # Int  |-> q_3)
  **  ((( &( "z" ) )) # Int  |-> z_2)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "ans" ) )) # Int  |-> ans_3)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "present" ) )) # Int  |-> present)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  (IntArray.full input n original )
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_40 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z) (a_5: Z) (mx_5: Z) (all_4: Z) (q_3: Z) (z_2: Z) (d: Z) (ans_3: Z) (i_2: Z) (present: Z) (count: Z) (l: Z)  (PreH1 : (count > ans_3)) (PreH2 : (l = d)) (PreH3 : (present = 0)) (PreH4 : (i_2 >= n)) (PreH5 : (a_5 <> 0)) (PreH6 : (n = ((@Zlength Z) (original)))) (PreH7 : (((@Zlength Z) (copied)) = n)) (PreH8 : (((@Zlength Z) (sorted)) = n)) (PreH9 : (1 <= n)) (PreH10 : (n <= 2000)) (PreH11 : (1 <= mx_5)) (PreH12 : (mx_5 <= 1000000000)) (PreH13 : (all_4 = mx_5)) (PreH14 : (1 <= q_3)) (PreH15 : (q_3 <= 31623)) (PreH16 : ((q_3 * q_3 ) <= mx_5)) (PreH17 : ((mx_5 % ( q_3 ) ) = 0)) (PreH18 : (0 <= z_2)) (PreH19 : (z_2 < 2)) (PreH20 : (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0))) (PreH21 : (1 <= d)) (PreH22 : (d <= mx_5)) (PreH23 : (0 <= ans_3)) (PreH24 : (ans_3 <= n)) (PreH25 : (0 <= i_2)) (PreH26 : (i_2 <= n)) (PreH27 : (0 <= present)) (PreH28 : (present <= 1)) (PreH29 : (0 <= count)) (PreH30 : (count <= i_2)) (PreH31 : (1 <= l)) (PreH32 : (l <= (d + 1 ))) (PreH33 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH34 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH35 : (CopyMaxState original copied n mx_5 )) (PreH36 : (LcmPrefixState copied n mx_5 all_4 )) (PreH37 : (Permutation copied sorted )) (PreH38 : (DivisorBestState original mx_5 q_3 z_2 ans_3 )) (PreH39 : (DivisorScanState sorted d i_2 present count l )) (PreH40 : (z < 2)) (PreH41 : (a_4 <> 0)) (PreH42 : (n = ((@Zlength Z) (original)))) (PreH43 : (((@Zlength Z) (copied)) = n)) (PreH44 : (((@Zlength Z) (sorted)) = n)) (PreH45 : (1 <= n)) (PreH46 : (n <= 2000)) (PreH47 : (1 <= mx_4)) (PreH48 : (mx_4 <= 1000000000)) (PreH49 : (all_3 = mx_4)) (PreH50 : (1 <= q_2)) (PreH51 : (q_2 <= 31623)) (PreH52 : ((q_2 * q_2 ) <= mx_4)) (PreH53 : ((mx_4 % ( q_2 ) ) = 0)) (PreH54 : (0 <= z)) (PreH55 : (z <= 2)) (PreH56 : (0 <= ans_2)) (PreH57 : (ans_2 <= n)) (PreH58 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH59 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH60 : (CopyMaxState original copied n mx_4 )) (PreH61 : (LcmPrefixState copied n mx_4 all_3 )) (PreH62 : (Permutation copied sorted )) (PreH63 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH64 : ((mx_3 % ( q ) ) = 0)) (PreH65 : ((q * q ) <= mx_3)) (PreH66 : (a_3 <> 0)) (PreH67 : (n = ((@Zlength Z) (original)))) (PreH68 : (((@Zlength Z) (copied)) = n)) (PreH69 : (((@Zlength Z) (sorted)) = n)) (PreH70 : (1 <= n)) (PreH71 : (n <= 2000)) (PreH72 : (1 <= mx_3)) (PreH73 : (mx_3 <= 1000000000)) (PreH74 : (all_2 = mx_3)) (PreH75 : (1 <= q)) (PreH76 : (q <= 31624)) (PreH77 : (0 <= ans)) (PreH78 : (ans <= n)) (PreH79 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH80 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH81 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH82 : (CopyMaxState original copied n mx_3 )) (PreH83 : (LcmPrefixState copied n mx_3 all_2 )) (PreH84 : (Permutation copied sorted )) (PreH85 : (DivisorBestState original mx_3 q 0 ans )) (PreH86 : (a_2 <> 0)) (PreH87 : (n = ((@Zlength Z) (original)))) (PreH88 : (((@Zlength Z) (copied)) = n)) (PreH89 : (((@Zlength Z) (sorted)) = n)) (PreH90 : (1 <= n)) (PreH91 : (n <= 2000)) (PreH92 : (1 <= all)) (PreH93 : (all <= 1000000000)) (PreH94 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH95 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH96 : (CopyMaxState original copied n all )) (PreH97 : (LcmPrefixState copied n all all )) (PreH98 : (Permutation copied sorted )) (PreH99 : (Permutation copied sorted )) (PreH100 : (((@Zlength Z) (sorted)) = n)) (PreH101 : (all = mx_2)) (PreH102 : (i >= n)) (PreH103 : (a_2 <> 0)) (PreH104 : (n = ((@Zlength Z) (original)))) (PreH105 : (((@Zlength Z) (copied)) = n)) (PreH106 : (1 <= n)) (PreH107 : (n <= 2000)) (PreH108 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH109 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH110 : (1 <= mx_2)) (PreH111 : (mx_2 <= 1000000000)) (PreH112 : (0 <= i)) (PreH113 : (i <= n)) (PreH114 : (1 <= all)) (PreH115 : (all <= (mx_2 + 1 ))) (PreH116 : (CopyMaxState original copied n mx_2 )) (PreH117 : (LcmPrefixState copied i mx_2 all )) (PreH118 : (finished_i >= n)) (PreH119 : (a <> 0)) (PreH120 : (n = ((@Zlength Z) (original)))) (PreH121 : (1 <= n)) (PreH122 : (n <= 2000)) (PreH123 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH124 : (0 <= finished_i)) (PreH125 : (finished_i <= n)) (PreH126 : (0 <= mx)) (PreH127 : (mx <= 1000000000)) (PreH128 : (CopyMaxState original copied finished_i mx )) (PreH129 : (retval <> 0)) (PreH130 : (original = input_values)) (PreH131 : (n = ((@Zlength Z) (original)))) (PreH132 : (1 <= n)) (PreH133 : (n <= 2000)) (PreH134 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a_5)
  **  ((( &( "mx" ) )) # Int  |-> mx_5)
  **  ((( &( "all" ) )) # Int64  |-> all_4)
  **  ((( &( "q" ) )) # Int  |-> q_3)
  **  ((( &( "z" ) )) # Int  |-> z_2)
  **  ((( &( "ans" ) )) # Int  |-> count)
  **  (IntArray.full input n original )
  **  (IntArray.full a_5 n sorted )
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) )
&&
(FnPtrSpec.cmp_int.default))
|--
  “ ((z_2 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (z_2 + 1 )) ”
.

Definition solver_safety_wit_41 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z) (a_5: Z) (mx_5: Z) (all_4: Z) (q_3: Z) (z_2: Z) (d: Z) (ans_3: Z) (i_2: Z) (present: Z) (count: Z) (l: Z)  (PreH1 : (count > ans_3)) (PreH2 : (l = d)) (PreH3 : (present = 0)) (PreH4 : (i_2 >= n)) (PreH5 : (a_5 <> 0)) (PreH6 : (n = ((@Zlength Z) (original)))) (PreH7 : (((@Zlength Z) (copied)) = n)) (PreH8 : (((@Zlength Z) (sorted)) = n)) (PreH9 : (1 <= n)) (PreH10 : (n <= 2000)) (PreH11 : (1 <= mx_5)) (PreH12 : (mx_5 <= 1000000000)) (PreH13 : (all_4 = mx_5)) (PreH14 : (1 <= q_3)) (PreH15 : (q_3 <= 31623)) (PreH16 : ((q_3 * q_3 ) <= mx_5)) (PreH17 : ((mx_5 % ( q_3 ) ) = 0)) (PreH18 : (0 <= z_2)) (PreH19 : (z_2 < 2)) (PreH20 : (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0))) (PreH21 : (1 <= d)) (PreH22 : (d <= mx_5)) (PreH23 : (0 <= ans_3)) (PreH24 : (ans_3 <= n)) (PreH25 : (0 <= i_2)) (PreH26 : (i_2 <= n)) (PreH27 : (0 <= present)) (PreH28 : (present <= 1)) (PreH29 : (0 <= count)) (PreH30 : (count <= i_2)) (PreH31 : (1 <= l)) (PreH32 : (l <= (d + 1 ))) (PreH33 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH34 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH35 : (CopyMaxState original copied n mx_5 )) (PreH36 : (LcmPrefixState copied n mx_5 all_4 )) (PreH37 : (Permutation copied sorted )) (PreH38 : (DivisorBestState original mx_5 q_3 z_2 ans_3 )) (PreH39 : (DivisorScanState sorted d i_2 present count l )) (PreH40 : (z < 2)) (PreH41 : (a_4 <> 0)) (PreH42 : (n = ((@Zlength Z) (original)))) (PreH43 : (((@Zlength Z) (copied)) = n)) (PreH44 : (((@Zlength Z) (sorted)) = n)) (PreH45 : (1 <= n)) (PreH46 : (n <= 2000)) (PreH47 : (1 <= mx_4)) (PreH48 : (mx_4 <= 1000000000)) (PreH49 : (all_3 = mx_4)) (PreH50 : (1 <= q_2)) (PreH51 : (q_2 <= 31623)) (PreH52 : ((q_2 * q_2 ) <= mx_4)) (PreH53 : ((mx_4 % ( q_2 ) ) = 0)) (PreH54 : (0 <= z)) (PreH55 : (z <= 2)) (PreH56 : (0 <= ans_2)) (PreH57 : (ans_2 <= n)) (PreH58 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH59 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH60 : (CopyMaxState original copied n mx_4 )) (PreH61 : (LcmPrefixState copied n mx_4 all_3 )) (PreH62 : (Permutation copied sorted )) (PreH63 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH64 : ((mx_3 % ( q ) ) = 0)) (PreH65 : ((q * q ) <= mx_3)) (PreH66 : (a_3 <> 0)) (PreH67 : (n = ((@Zlength Z) (original)))) (PreH68 : (((@Zlength Z) (copied)) = n)) (PreH69 : (((@Zlength Z) (sorted)) = n)) (PreH70 : (1 <= n)) (PreH71 : (n <= 2000)) (PreH72 : (1 <= mx_3)) (PreH73 : (mx_3 <= 1000000000)) (PreH74 : (all_2 = mx_3)) (PreH75 : (1 <= q)) (PreH76 : (q <= 31624)) (PreH77 : (0 <= ans)) (PreH78 : (ans <= n)) (PreH79 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH80 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH81 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH82 : (CopyMaxState original copied n mx_3 )) (PreH83 : (LcmPrefixState copied n mx_3 all_2 )) (PreH84 : (Permutation copied sorted )) (PreH85 : (DivisorBestState original mx_3 q 0 ans )) (PreH86 : (a_2 <> 0)) (PreH87 : (n = ((@Zlength Z) (original)))) (PreH88 : (((@Zlength Z) (copied)) = n)) (PreH89 : (((@Zlength Z) (sorted)) = n)) (PreH90 : (1 <= n)) (PreH91 : (n <= 2000)) (PreH92 : (1 <= all)) (PreH93 : (all <= 1000000000)) (PreH94 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH95 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH96 : (CopyMaxState original copied n all )) (PreH97 : (LcmPrefixState copied n all all )) (PreH98 : (Permutation copied sorted )) (PreH99 : (Permutation copied sorted )) (PreH100 : (((@Zlength Z) (sorted)) = n)) (PreH101 : (all = mx_2)) (PreH102 : (i >= n)) (PreH103 : (a_2 <> 0)) (PreH104 : (n = ((@Zlength Z) (original)))) (PreH105 : (((@Zlength Z) (copied)) = n)) (PreH106 : (1 <= n)) (PreH107 : (n <= 2000)) (PreH108 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH109 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH110 : (1 <= mx_2)) (PreH111 : (mx_2 <= 1000000000)) (PreH112 : (0 <= i)) (PreH113 : (i <= n)) (PreH114 : (1 <= all)) (PreH115 : (all <= (mx_2 + 1 ))) (PreH116 : (CopyMaxState original copied n mx_2 )) (PreH117 : (LcmPrefixState copied i mx_2 all )) (PreH118 : (finished_i >= n)) (PreH119 : (a <> 0)) (PreH120 : (n = ((@Zlength Z) (original)))) (PreH121 : (1 <= n)) (PreH122 : (n <= 2000)) (PreH123 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH124 : (0 <= finished_i)) (PreH125 : (finished_i <= n)) (PreH126 : (0 <= mx)) (PreH127 : (mx <= 1000000000)) (PreH128 : (CopyMaxState original copied finished_i mx )) (PreH129 : (retval <> 0)) (PreH130 : (original = input_values)) (PreH131 : (n = ((@Zlength Z) (original)))) (PreH132 : (1 <= n)) (PreH133 : (n <= 2000)) (PreH134 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a_5)
  **  ((( &( "mx" ) )) # Int  |-> mx_5)
  **  ((( &( "all" ) )) # Int64  |-> all_4)
  **  ((( &( "q" ) )) # Int  |-> q_3)
  **  ((( &( "z" ) )) # Int  |-> z_2)
  **  ((( &( "ans" ) )) # Int  |-> count)
  **  (IntArray.full input n original )
  **  (IntArray.full a_5 n sorted )
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_42 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z) (a_5: Z) (mx_5: Z) (all_4: Z) (q_3: Z) (z_2: Z) (d: Z) (ans_3: Z) (i_2: Z) (present: Z) (count: Z) (l: Z)  (PreH1 : (l <> d)) (PreH2 : (present = 0)) (PreH3 : (i_2 >= n)) (PreH4 : (a_5 <> 0)) (PreH5 : (n = ((@Zlength Z) (original)))) (PreH6 : (((@Zlength Z) (copied)) = n)) (PreH7 : (((@Zlength Z) (sorted)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : (1 <= mx_5)) (PreH11 : (mx_5 <= 1000000000)) (PreH12 : (all_4 = mx_5)) (PreH13 : (1 <= q_3)) (PreH14 : (q_3 <= 31623)) (PreH15 : ((q_3 * q_3 ) <= mx_5)) (PreH16 : ((mx_5 % ( q_3 ) ) = 0)) (PreH17 : (0 <= z_2)) (PreH18 : (z_2 < 2)) (PreH19 : (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0))) (PreH20 : (1 <= d)) (PreH21 : (d <= mx_5)) (PreH22 : (0 <= ans_3)) (PreH23 : (ans_3 <= n)) (PreH24 : (0 <= i_2)) (PreH25 : (i_2 <= n)) (PreH26 : (0 <= present)) (PreH27 : (present <= 1)) (PreH28 : (0 <= count)) (PreH29 : (count <= i_2)) (PreH30 : (1 <= l)) (PreH31 : (l <= (d + 1 ))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH33 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH34 : (CopyMaxState original copied n mx_5 )) (PreH35 : (LcmPrefixState copied n mx_5 all_4 )) (PreH36 : (Permutation copied sorted )) (PreH37 : (DivisorBestState original mx_5 q_3 z_2 ans_3 )) (PreH38 : (DivisorScanState sorted d i_2 present count l )) (PreH39 : (z < 2)) (PreH40 : (a_4 <> 0)) (PreH41 : (n = ((@Zlength Z) (original)))) (PreH42 : (((@Zlength Z) (copied)) = n)) (PreH43 : (((@Zlength Z) (sorted)) = n)) (PreH44 : (1 <= n)) (PreH45 : (n <= 2000)) (PreH46 : (1 <= mx_4)) (PreH47 : (mx_4 <= 1000000000)) (PreH48 : (all_3 = mx_4)) (PreH49 : (1 <= q_2)) (PreH50 : (q_2 <= 31623)) (PreH51 : ((q_2 * q_2 ) <= mx_4)) (PreH52 : ((mx_4 % ( q_2 ) ) = 0)) (PreH53 : (0 <= z)) (PreH54 : (z <= 2)) (PreH55 : (0 <= ans_2)) (PreH56 : (ans_2 <= n)) (PreH57 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH58 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH59 : (CopyMaxState original copied n mx_4 )) (PreH60 : (LcmPrefixState copied n mx_4 all_3 )) (PreH61 : (Permutation copied sorted )) (PreH62 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH63 : ((mx_3 % ( q ) ) = 0)) (PreH64 : ((q * q ) <= mx_3)) (PreH65 : (a_3 <> 0)) (PreH66 : (n = ((@Zlength Z) (original)))) (PreH67 : (((@Zlength Z) (copied)) = n)) (PreH68 : (((@Zlength Z) (sorted)) = n)) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : (1 <= mx_3)) (PreH72 : (mx_3 <= 1000000000)) (PreH73 : (all_2 = mx_3)) (PreH74 : (1 <= q)) (PreH75 : (q <= 31624)) (PreH76 : (0 <= ans)) (PreH77 : (ans <= n)) (PreH78 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH79 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH80 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH81 : (CopyMaxState original copied n mx_3 )) (PreH82 : (LcmPrefixState copied n mx_3 all_2 )) (PreH83 : (Permutation copied sorted )) (PreH84 : (DivisorBestState original mx_3 q 0 ans )) (PreH85 : (a_2 <> 0)) (PreH86 : (n = ((@Zlength Z) (original)))) (PreH87 : (((@Zlength Z) (copied)) = n)) (PreH88 : (((@Zlength Z) (sorted)) = n)) (PreH89 : (1 <= n)) (PreH90 : (n <= 2000)) (PreH91 : (1 <= all)) (PreH92 : (all <= 1000000000)) (PreH93 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH94 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH95 : (CopyMaxState original copied n all )) (PreH96 : (LcmPrefixState copied n all all )) (PreH97 : (Permutation copied sorted )) (PreH98 : (Permutation copied sorted )) (PreH99 : (((@Zlength Z) (sorted)) = n)) (PreH100 : (all = mx_2)) (PreH101 : (i >= n)) (PreH102 : (a_2 <> 0)) (PreH103 : (n = ((@Zlength Z) (original)))) (PreH104 : (((@Zlength Z) (copied)) = n)) (PreH105 : (1 <= n)) (PreH106 : (n <= 2000)) (PreH107 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH108 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH109 : (1 <= mx_2)) (PreH110 : (mx_2 <= 1000000000)) (PreH111 : (0 <= i)) (PreH112 : (i <= n)) (PreH113 : (1 <= all)) (PreH114 : (all <= (mx_2 + 1 ))) (PreH115 : (CopyMaxState original copied n mx_2 )) (PreH116 : (LcmPrefixState copied i mx_2 all )) (PreH117 : (finished_i >= n)) (PreH118 : (a <> 0)) (PreH119 : (n = ((@Zlength Z) (original)))) (PreH120 : (1 <= n)) (PreH121 : (n <= 2000)) (PreH122 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH123 : (0 <= finished_i)) (PreH124 : (finished_i <= n)) (PreH125 : (0 <= mx)) (PreH126 : (mx <= 1000000000)) (PreH127 : (CopyMaxState original copied finished_i mx )) (PreH128 : (retval <> 0)) (PreH129 : (original = input_values)) (PreH130 : (n = ((@Zlength Z) (original)))) (PreH131 : (1 <= n)) (PreH132 : (n <= 2000)) (PreH133 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a_5)
  **  ((( &( "mx" ) )) # Int  |-> mx_5)
  **  ((( &( "all" ) )) # Int64  |-> all_4)
  **  ((( &( "q" ) )) # Int  |-> q_3)
  **  ((( &( "z" ) )) # Int  |-> z_2)
  **  ((( &( "ans" ) )) # Int  |-> ans_3)
  **  (IntArray.full input n original )
  **  (IntArray.full a_5 n sorted )
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) )
&&
(FnPtrSpec.cmp_int.default))
|--
  “ ((z_2 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (z_2 + 1 )) ”
.

Definition solver_safety_wit_43 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z) (a_5: Z) (mx_5: Z) (all_4: Z) (q_3: Z) (z_2: Z) (d: Z) (ans_3: Z) (i_2: Z) (present: Z) (count: Z) (l: Z)  (PreH1 : (l <> d)) (PreH2 : (present = 0)) (PreH3 : (i_2 >= n)) (PreH4 : (a_5 <> 0)) (PreH5 : (n = ((@Zlength Z) (original)))) (PreH6 : (((@Zlength Z) (copied)) = n)) (PreH7 : (((@Zlength Z) (sorted)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : (1 <= mx_5)) (PreH11 : (mx_5 <= 1000000000)) (PreH12 : (all_4 = mx_5)) (PreH13 : (1 <= q_3)) (PreH14 : (q_3 <= 31623)) (PreH15 : ((q_3 * q_3 ) <= mx_5)) (PreH16 : ((mx_5 % ( q_3 ) ) = 0)) (PreH17 : (0 <= z_2)) (PreH18 : (z_2 < 2)) (PreH19 : (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0))) (PreH20 : (1 <= d)) (PreH21 : (d <= mx_5)) (PreH22 : (0 <= ans_3)) (PreH23 : (ans_3 <= n)) (PreH24 : (0 <= i_2)) (PreH25 : (i_2 <= n)) (PreH26 : (0 <= present)) (PreH27 : (present <= 1)) (PreH28 : (0 <= count)) (PreH29 : (count <= i_2)) (PreH30 : (1 <= l)) (PreH31 : (l <= (d + 1 ))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH33 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH34 : (CopyMaxState original copied n mx_5 )) (PreH35 : (LcmPrefixState copied n mx_5 all_4 )) (PreH36 : (Permutation copied sorted )) (PreH37 : (DivisorBestState original mx_5 q_3 z_2 ans_3 )) (PreH38 : (DivisorScanState sorted d i_2 present count l )) (PreH39 : (z < 2)) (PreH40 : (a_4 <> 0)) (PreH41 : (n = ((@Zlength Z) (original)))) (PreH42 : (((@Zlength Z) (copied)) = n)) (PreH43 : (((@Zlength Z) (sorted)) = n)) (PreH44 : (1 <= n)) (PreH45 : (n <= 2000)) (PreH46 : (1 <= mx_4)) (PreH47 : (mx_4 <= 1000000000)) (PreH48 : (all_3 = mx_4)) (PreH49 : (1 <= q_2)) (PreH50 : (q_2 <= 31623)) (PreH51 : ((q_2 * q_2 ) <= mx_4)) (PreH52 : ((mx_4 % ( q_2 ) ) = 0)) (PreH53 : (0 <= z)) (PreH54 : (z <= 2)) (PreH55 : (0 <= ans_2)) (PreH56 : (ans_2 <= n)) (PreH57 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH58 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH59 : (CopyMaxState original copied n mx_4 )) (PreH60 : (LcmPrefixState copied n mx_4 all_3 )) (PreH61 : (Permutation copied sorted )) (PreH62 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH63 : ((mx_3 % ( q ) ) = 0)) (PreH64 : ((q * q ) <= mx_3)) (PreH65 : (a_3 <> 0)) (PreH66 : (n = ((@Zlength Z) (original)))) (PreH67 : (((@Zlength Z) (copied)) = n)) (PreH68 : (((@Zlength Z) (sorted)) = n)) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : (1 <= mx_3)) (PreH72 : (mx_3 <= 1000000000)) (PreH73 : (all_2 = mx_3)) (PreH74 : (1 <= q)) (PreH75 : (q <= 31624)) (PreH76 : (0 <= ans)) (PreH77 : (ans <= n)) (PreH78 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH79 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH80 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH81 : (CopyMaxState original copied n mx_3 )) (PreH82 : (LcmPrefixState copied n mx_3 all_2 )) (PreH83 : (Permutation copied sorted )) (PreH84 : (DivisorBestState original mx_3 q 0 ans )) (PreH85 : (a_2 <> 0)) (PreH86 : (n = ((@Zlength Z) (original)))) (PreH87 : (((@Zlength Z) (copied)) = n)) (PreH88 : (((@Zlength Z) (sorted)) = n)) (PreH89 : (1 <= n)) (PreH90 : (n <= 2000)) (PreH91 : (1 <= all)) (PreH92 : (all <= 1000000000)) (PreH93 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH94 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH95 : (CopyMaxState original copied n all )) (PreH96 : (LcmPrefixState copied n all all )) (PreH97 : (Permutation copied sorted )) (PreH98 : (Permutation copied sorted )) (PreH99 : (((@Zlength Z) (sorted)) = n)) (PreH100 : (all = mx_2)) (PreH101 : (i >= n)) (PreH102 : (a_2 <> 0)) (PreH103 : (n = ((@Zlength Z) (original)))) (PreH104 : (((@Zlength Z) (copied)) = n)) (PreH105 : (1 <= n)) (PreH106 : (n <= 2000)) (PreH107 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH108 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH109 : (1 <= mx_2)) (PreH110 : (mx_2 <= 1000000000)) (PreH111 : (0 <= i)) (PreH112 : (i <= n)) (PreH113 : (1 <= all)) (PreH114 : (all <= (mx_2 + 1 ))) (PreH115 : (CopyMaxState original copied n mx_2 )) (PreH116 : (LcmPrefixState copied i mx_2 all )) (PreH117 : (finished_i >= n)) (PreH118 : (a <> 0)) (PreH119 : (n = ((@Zlength Z) (original)))) (PreH120 : (1 <= n)) (PreH121 : (n <= 2000)) (PreH122 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH123 : (0 <= finished_i)) (PreH124 : (finished_i <= n)) (PreH125 : (0 <= mx)) (PreH126 : (mx <= 1000000000)) (PreH127 : (CopyMaxState original copied finished_i mx )) (PreH128 : (retval <> 0)) (PreH129 : (original = input_values)) (PreH130 : (n = ((@Zlength Z) (original)))) (PreH131 : (1 <= n)) (PreH132 : (n <= 2000)) (PreH133 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a_5)
  **  ((( &( "mx" ) )) # Int  |-> mx_5)
  **  ((( &( "all" ) )) # Int64  |-> all_4)
  **  ((( &( "q" ) )) # Int  |-> q_3)
  **  ((( &( "z" ) )) # Int  |-> z_2)
  **  ((( &( "ans" ) )) # Int  |-> ans_3)
  **  (IntArray.full input n original )
  **  (IntArray.full a_5 n sorted )
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_44 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z) (a_5: Z) (mx_5: Z) (all_4: Z) (q_3: Z) (z_2: Z) (d: Z) (ans_3: Z) (i_2: Z) (present: Z) (count: Z) (l: Z)  (PreH1 : (present <> 0)) (PreH2 : (i_2 >= n)) (PreH3 : (a_5 <> 0)) (PreH4 : (n = ((@Zlength Z) (original)))) (PreH5 : (((@Zlength Z) (copied)) = n)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 2000)) (PreH9 : (1 <= mx_5)) (PreH10 : (mx_5 <= 1000000000)) (PreH11 : (all_4 = mx_5)) (PreH12 : (1 <= q_3)) (PreH13 : (q_3 <= 31623)) (PreH14 : ((q_3 * q_3 ) <= mx_5)) (PreH15 : ((mx_5 % ( q_3 ) ) = 0)) (PreH16 : (0 <= z_2)) (PreH17 : (z_2 < 2)) (PreH18 : (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0))) (PreH19 : (1 <= d)) (PreH20 : (d <= mx_5)) (PreH21 : (0 <= ans_3)) (PreH22 : (ans_3 <= n)) (PreH23 : (0 <= i_2)) (PreH24 : (i_2 <= n)) (PreH25 : (0 <= present)) (PreH26 : (present <= 1)) (PreH27 : (0 <= count)) (PreH28 : (count <= i_2)) (PreH29 : (1 <= l)) (PreH30 : (l <= (d + 1 ))) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH33 : (CopyMaxState original copied n mx_5 )) (PreH34 : (LcmPrefixState copied n mx_5 all_4 )) (PreH35 : (Permutation copied sorted )) (PreH36 : (DivisorBestState original mx_5 q_3 z_2 ans_3 )) (PreH37 : (DivisorScanState sorted d i_2 present count l )) (PreH38 : (z < 2)) (PreH39 : (a_4 <> 0)) (PreH40 : (n = ((@Zlength Z) (original)))) (PreH41 : (((@Zlength Z) (copied)) = n)) (PreH42 : (((@Zlength Z) (sorted)) = n)) (PreH43 : (1 <= n)) (PreH44 : (n <= 2000)) (PreH45 : (1 <= mx_4)) (PreH46 : (mx_4 <= 1000000000)) (PreH47 : (all_3 = mx_4)) (PreH48 : (1 <= q_2)) (PreH49 : (q_2 <= 31623)) (PreH50 : ((q_2 * q_2 ) <= mx_4)) (PreH51 : ((mx_4 % ( q_2 ) ) = 0)) (PreH52 : (0 <= z)) (PreH53 : (z <= 2)) (PreH54 : (0 <= ans_2)) (PreH55 : (ans_2 <= n)) (PreH56 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH57 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH58 : (CopyMaxState original copied n mx_4 )) (PreH59 : (LcmPrefixState copied n mx_4 all_3 )) (PreH60 : (Permutation copied sorted )) (PreH61 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH62 : ((mx_3 % ( q ) ) = 0)) (PreH63 : ((q * q ) <= mx_3)) (PreH64 : (a_3 <> 0)) (PreH65 : (n = ((@Zlength Z) (original)))) (PreH66 : (((@Zlength Z) (copied)) = n)) (PreH67 : (((@Zlength Z) (sorted)) = n)) (PreH68 : (1 <= n)) (PreH69 : (n <= 2000)) (PreH70 : (1 <= mx_3)) (PreH71 : (mx_3 <= 1000000000)) (PreH72 : (all_2 = mx_3)) (PreH73 : (1 <= q)) (PreH74 : (q <= 31624)) (PreH75 : (0 <= ans)) (PreH76 : (ans <= n)) (PreH77 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH78 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH79 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH80 : (CopyMaxState original copied n mx_3 )) (PreH81 : (LcmPrefixState copied n mx_3 all_2 )) (PreH82 : (Permutation copied sorted )) (PreH83 : (DivisorBestState original mx_3 q 0 ans )) (PreH84 : (a_2 <> 0)) (PreH85 : (n = ((@Zlength Z) (original)))) (PreH86 : (((@Zlength Z) (copied)) = n)) (PreH87 : (((@Zlength Z) (sorted)) = n)) (PreH88 : (1 <= n)) (PreH89 : (n <= 2000)) (PreH90 : (1 <= all)) (PreH91 : (all <= 1000000000)) (PreH92 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH93 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH94 : (CopyMaxState original copied n all )) (PreH95 : (LcmPrefixState copied n all all )) (PreH96 : (Permutation copied sorted )) (PreH97 : (Permutation copied sorted )) (PreH98 : (((@Zlength Z) (sorted)) = n)) (PreH99 : (all = mx_2)) (PreH100 : (i >= n)) (PreH101 : (a_2 <> 0)) (PreH102 : (n = ((@Zlength Z) (original)))) (PreH103 : (((@Zlength Z) (copied)) = n)) (PreH104 : (1 <= n)) (PreH105 : (n <= 2000)) (PreH106 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH107 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH108 : (1 <= mx_2)) (PreH109 : (mx_2 <= 1000000000)) (PreH110 : (0 <= i)) (PreH111 : (i <= n)) (PreH112 : (1 <= all)) (PreH113 : (all <= (mx_2 + 1 ))) (PreH114 : (CopyMaxState original copied n mx_2 )) (PreH115 : (LcmPrefixState copied i mx_2 all )) (PreH116 : (finished_i >= n)) (PreH117 : (a <> 0)) (PreH118 : (n = ((@Zlength Z) (original)))) (PreH119 : (1 <= n)) (PreH120 : (n <= 2000)) (PreH121 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH122 : (0 <= finished_i)) (PreH123 : (finished_i <= n)) (PreH124 : (0 <= mx)) (PreH125 : (mx <= 1000000000)) (PreH126 : (CopyMaxState original copied finished_i mx )) (PreH127 : (retval <> 0)) (PreH128 : (original = input_values)) (PreH129 : (n = ((@Zlength Z) (original)))) (PreH130 : (1 <= n)) (PreH131 : (n <= 2000)) (PreH132 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a_5)
  **  ((( &( "mx" ) )) # Int  |-> mx_5)
  **  ((( &( "all" ) )) # Int64  |-> all_4)
  **  ((( &( "q" ) )) # Int  |-> q_3)
  **  ((( &( "z" ) )) # Int  |-> z_2)
  **  ((( &( "ans" ) )) # Int  |-> ans_3)
  **  (IntArray.full input n original )
  **  (IntArray.full a_5 n sorted )
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) )
&&
(FnPtrSpec.cmp_int.default))
|--
  “ ((z_2 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (z_2 + 1 )) ”
.

Definition solver_safety_wit_45 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z) (a_5: Z) (mx_5: Z) (all_4: Z) (q_3: Z) (z_2: Z) (d: Z) (ans_3: Z) (i_2: Z) (present: Z) (count: Z) (l: Z)  (PreH1 : (present <> 0)) (PreH2 : (i_2 >= n)) (PreH3 : (a_5 <> 0)) (PreH4 : (n = ((@Zlength Z) (original)))) (PreH5 : (((@Zlength Z) (copied)) = n)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 2000)) (PreH9 : (1 <= mx_5)) (PreH10 : (mx_5 <= 1000000000)) (PreH11 : (all_4 = mx_5)) (PreH12 : (1 <= q_3)) (PreH13 : (q_3 <= 31623)) (PreH14 : ((q_3 * q_3 ) <= mx_5)) (PreH15 : ((mx_5 % ( q_3 ) ) = 0)) (PreH16 : (0 <= z_2)) (PreH17 : (z_2 < 2)) (PreH18 : (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0))) (PreH19 : (1 <= d)) (PreH20 : (d <= mx_5)) (PreH21 : (0 <= ans_3)) (PreH22 : (ans_3 <= n)) (PreH23 : (0 <= i_2)) (PreH24 : (i_2 <= n)) (PreH25 : (0 <= present)) (PreH26 : (present <= 1)) (PreH27 : (0 <= count)) (PreH28 : (count <= i_2)) (PreH29 : (1 <= l)) (PreH30 : (l <= (d + 1 ))) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH33 : (CopyMaxState original copied n mx_5 )) (PreH34 : (LcmPrefixState copied n mx_5 all_4 )) (PreH35 : (Permutation copied sorted )) (PreH36 : (DivisorBestState original mx_5 q_3 z_2 ans_3 )) (PreH37 : (DivisorScanState sorted d i_2 present count l )) (PreH38 : (z < 2)) (PreH39 : (a_4 <> 0)) (PreH40 : (n = ((@Zlength Z) (original)))) (PreH41 : (((@Zlength Z) (copied)) = n)) (PreH42 : (((@Zlength Z) (sorted)) = n)) (PreH43 : (1 <= n)) (PreH44 : (n <= 2000)) (PreH45 : (1 <= mx_4)) (PreH46 : (mx_4 <= 1000000000)) (PreH47 : (all_3 = mx_4)) (PreH48 : (1 <= q_2)) (PreH49 : (q_2 <= 31623)) (PreH50 : ((q_2 * q_2 ) <= mx_4)) (PreH51 : ((mx_4 % ( q_2 ) ) = 0)) (PreH52 : (0 <= z)) (PreH53 : (z <= 2)) (PreH54 : (0 <= ans_2)) (PreH55 : (ans_2 <= n)) (PreH56 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH57 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH58 : (CopyMaxState original copied n mx_4 )) (PreH59 : (LcmPrefixState copied n mx_4 all_3 )) (PreH60 : (Permutation copied sorted )) (PreH61 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH62 : ((mx_3 % ( q ) ) = 0)) (PreH63 : ((q * q ) <= mx_3)) (PreH64 : (a_3 <> 0)) (PreH65 : (n = ((@Zlength Z) (original)))) (PreH66 : (((@Zlength Z) (copied)) = n)) (PreH67 : (((@Zlength Z) (sorted)) = n)) (PreH68 : (1 <= n)) (PreH69 : (n <= 2000)) (PreH70 : (1 <= mx_3)) (PreH71 : (mx_3 <= 1000000000)) (PreH72 : (all_2 = mx_3)) (PreH73 : (1 <= q)) (PreH74 : (q <= 31624)) (PreH75 : (0 <= ans)) (PreH76 : (ans <= n)) (PreH77 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH78 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH79 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH80 : (CopyMaxState original copied n mx_3 )) (PreH81 : (LcmPrefixState copied n mx_3 all_2 )) (PreH82 : (Permutation copied sorted )) (PreH83 : (DivisorBestState original mx_3 q 0 ans )) (PreH84 : (a_2 <> 0)) (PreH85 : (n = ((@Zlength Z) (original)))) (PreH86 : (((@Zlength Z) (copied)) = n)) (PreH87 : (((@Zlength Z) (sorted)) = n)) (PreH88 : (1 <= n)) (PreH89 : (n <= 2000)) (PreH90 : (1 <= all)) (PreH91 : (all <= 1000000000)) (PreH92 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH93 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH94 : (CopyMaxState original copied n all )) (PreH95 : (LcmPrefixState copied n all all )) (PreH96 : (Permutation copied sorted )) (PreH97 : (Permutation copied sorted )) (PreH98 : (((@Zlength Z) (sorted)) = n)) (PreH99 : (all = mx_2)) (PreH100 : (i >= n)) (PreH101 : (a_2 <> 0)) (PreH102 : (n = ((@Zlength Z) (original)))) (PreH103 : (((@Zlength Z) (copied)) = n)) (PreH104 : (1 <= n)) (PreH105 : (n <= 2000)) (PreH106 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH107 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH108 : (1 <= mx_2)) (PreH109 : (mx_2 <= 1000000000)) (PreH110 : (0 <= i)) (PreH111 : (i <= n)) (PreH112 : (1 <= all)) (PreH113 : (all <= (mx_2 + 1 ))) (PreH114 : (CopyMaxState original copied n mx_2 )) (PreH115 : (LcmPrefixState copied i mx_2 all )) (PreH116 : (finished_i >= n)) (PreH117 : (a <> 0)) (PreH118 : (n = ((@Zlength Z) (original)))) (PreH119 : (1 <= n)) (PreH120 : (n <= 2000)) (PreH121 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH122 : (0 <= finished_i)) (PreH123 : (finished_i <= n)) (PreH124 : (0 <= mx)) (PreH125 : (mx <= 1000000000)) (PreH126 : (CopyMaxState original copied finished_i mx )) (PreH127 : (retval <> 0)) (PreH128 : (original = input_values)) (PreH129 : (n = ((@Zlength Z) (original)))) (PreH130 : (1 <= n)) (PreH131 : (n <= 2000)) (PreH132 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a_5)
  **  ((( &( "mx" ) )) # Int  |-> mx_5)
  **  ((( &( "all" ) )) # Int64  |-> all_4)
  **  ((( &( "q" ) )) # Int  |-> q_3)
  **  ((( &( "z" ) )) # Int  |-> z_2)
  **  ((( &( "ans" ) )) # Int  |-> ans_3)
  **  (IntArray.full input n original )
  **  (IntArray.full a_5 n sorted )
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_46 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z) (a_5: Z) (mx_5: Z) (all_4: Z) (q_3: Z) (z_2: Z) (d: Z) (ans_3: Z) (i_2: Z) (present: Z) (count: Z) (l: Z)  (PreH1 : (count <= ans_3)) (PreH2 : (l = d)) (PreH3 : (present = 0)) (PreH4 : (i_2 >= n)) (PreH5 : (a_5 <> 0)) (PreH6 : (n = ((@Zlength Z) (original)))) (PreH7 : (((@Zlength Z) (copied)) = n)) (PreH8 : (((@Zlength Z) (sorted)) = n)) (PreH9 : (1 <= n)) (PreH10 : (n <= 2000)) (PreH11 : (1 <= mx_5)) (PreH12 : (mx_5 <= 1000000000)) (PreH13 : (all_4 = mx_5)) (PreH14 : (1 <= q_3)) (PreH15 : (q_3 <= 31623)) (PreH16 : ((q_3 * q_3 ) <= mx_5)) (PreH17 : ((mx_5 % ( q_3 ) ) = 0)) (PreH18 : (0 <= z_2)) (PreH19 : (z_2 < 2)) (PreH20 : (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0))) (PreH21 : (1 <= d)) (PreH22 : (d <= mx_5)) (PreH23 : (0 <= ans_3)) (PreH24 : (ans_3 <= n)) (PreH25 : (0 <= i_2)) (PreH26 : (i_2 <= n)) (PreH27 : (0 <= present)) (PreH28 : (present <= 1)) (PreH29 : (0 <= count)) (PreH30 : (count <= i_2)) (PreH31 : (1 <= l)) (PreH32 : (l <= (d + 1 ))) (PreH33 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH34 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH35 : (CopyMaxState original copied n mx_5 )) (PreH36 : (LcmPrefixState copied n mx_5 all_4 )) (PreH37 : (Permutation copied sorted )) (PreH38 : (DivisorBestState original mx_5 q_3 z_2 ans_3 )) (PreH39 : (DivisorScanState sorted d i_2 present count l )) (PreH40 : (z < 2)) (PreH41 : (a_4 <> 0)) (PreH42 : (n = ((@Zlength Z) (original)))) (PreH43 : (((@Zlength Z) (copied)) = n)) (PreH44 : (((@Zlength Z) (sorted)) = n)) (PreH45 : (1 <= n)) (PreH46 : (n <= 2000)) (PreH47 : (1 <= mx_4)) (PreH48 : (mx_4 <= 1000000000)) (PreH49 : (all_3 = mx_4)) (PreH50 : (1 <= q_2)) (PreH51 : (q_2 <= 31623)) (PreH52 : ((q_2 * q_2 ) <= mx_4)) (PreH53 : ((mx_4 % ( q_2 ) ) = 0)) (PreH54 : (0 <= z)) (PreH55 : (z <= 2)) (PreH56 : (0 <= ans_2)) (PreH57 : (ans_2 <= n)) (PreH58 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH59 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH60 : (CopyMaxState original copied n mx_4 )) (PreH61 : (LcmPrefixState copied n mx_4 all_3 )) (PreH62 : (Permutation copied sorted )) (PreH63 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH64 : ((mx_3 % ( q ) ) = 0)) (PreH65 : ((q * q ) <= mx_3)) (PreH66 : (a_3 <> 0)) (PreH67 : (n = ((@Zlength Z) (original)))) (PreH68 : (((@Zlength Z) (copied)) = n)) (PreH69 : (((@Zlength Z) (sorted)) = n)) (PreH70 : (1 <= n)) (PreH71 : (n <= 2000)) (PreH72 : (1 <= mx_3)) (PreH73 : (mx_3 <= 1000000000)) (PreH74 : (all_2 = mx_3)) (PreH75 : (1 <= q)) (PreH76 : (q <= 31624)) (PreH77 : (0 <= ans)) (PreH78 : (ans <= n)) (PreH79 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH80 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH81 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH82 : (CopyMaxState original copied n mx_3 )) (PreH83 : (LcmPrefixState copied n mx_3 all_2 )) (PreH84 : (Permutation copied sorted )) (PreH85 : (DivisorBestState original mx_3 q 0 ans )) (PreH86 : (a_2 <> 0)) (PreH87 : (n = ((@Zlength Z) (original)))) (PreH88 : (((@Zlength Z) (copied)) = n)) (PreH89 : (((@Zlength Z) (sorted)) = n)) (PreH90 : (1 <= n)) (PreH91 : (n <= 2000)) (PreH92 : (1 <= all)) (PreH93 : (all <= 1000000000)) (PreH94 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH95 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH96 : (CopyMaxState original copied n all )) (PreH97 : (LcmPrefixState copied n all all )) (PreH98 : (Permutation copied sorted )) (PreH99 : (Permutation copied sorted )) (PreH100 : (((@Zlength Z) (sorted)) = n)) (PreH101 : (all = mx_2)) (PreH102 : (i >= n)) (PreH103 : (a_2 <> 0)) (PreH104 : (n = ((@Zlength Z) (original)))) (PreH105 : (((@Zlength Z) (copied)) = n)) (PreH106 : (1 <= n)) (PreH107 : (n <= 2000)) (PreH108 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH109 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH110 : (1 <= mx_2)) (PreH111 : (mx_2 <= 1000000000)) (PreH112 : (0 <= i)) (PreH113 : (i <= n)) (PreH114 : (1 <= all)) (PreH115 : (all <= (mx_2 + 1 ))) (PreH116 : (CopyMaxState original copied n mx_2 )) (PreH117 : (LcmPrefixState copied i mx_2 all )) (PreH118 : (finished_i >= n)) (PreH119 : (a <> 0)) (PreH120 : (n = ((@Zlength Z) (original)))) (PreH121 : (1 <= n)) (PreH122 : (n <= 2000)) (PreH123 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH124 : (0 <= finished_i)) (PreH125 : (finished_i <= n)) (PreH126 : (0 <= mx)) (PreH127 : (mx <= 1000000000)) (PreH128 : (CopyMaxState original copied finished_i mx )) (PreH129 : (retval <> 0)) (PreH130 : (original = input_values)) (PreH131 : (n = ((@Zlength Z) (original)))) (PreH132 : (1 <= n)) (PreH133 : (n <= 2000)) (PreH134 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a_5)
  **  ((( &( "mx" ) )) # Int  |-> mx_5)
  **  ((( &( "all" ) )) # Int64  |-> all_4)
  **  ((( &( "q" ) )) # Int  |-> q_3)
  **  ((( &( "z" ) )) # Int  |-> z_2)
  **  ((( &( "ans" ) )) # Int  |-> ans_3)
  **  (IntArray.full input n original )
  **  (IntArray.full a_5 n sorted )
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) )
&&
(FnPtrSpec.cmp_int.default))
|--
  “ ((z_2 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (z_2 + 1 )) ”
.

Definition solver_safety_wit_47 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z) (a_5: Z) (mx_5: Z) (all_4: Z) (q_3: Z) (z_2: Z) (d: Z) (ans_3: Z) (i_2: Z) (present: Z) (count: Z) (l: Z)  (PreH1 : (count <= ans_3)) (PreH2 : (l = d)) (PreH3 : (present = 0)) (PreH4 : (i_2 >= n)) (PreH5 : (a_5 <> 0)) (PreH6 : (n = ((@Zlength Z) (original)))) (PreH7 : (((@Zlength Z) (copied)) = n)) (PreH8 : (((@Zlength Z) (sorted)) = n)) (PreH9 : (1 <= n)) (PreH10 : (n <= 2000)) (PreH11 : (1 <= mx_5)) (PreH12 : (mx_5 <= 1000000000)) (PreH13 : (all_4 = mx_5)) (PreH14 : (1 <= q_3)) (PreH15 : (q_3 <= 31623)) (PreH16 : ((q_3 * q_3 ) <= mx_5)) (PreH17 : ((mx_5 % ( q_3 ) ) = 0)) (PreH18 : (0 <= z_2)) (PreH19 : (z_2 < 2)) (PreH20 : (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0))) (PreH21 : (1 <= d)) (PreH22 : (d <= mx_5)) (PreH23 : (0 <= ans_3)) (PreH24 : (ans_3 <= n)) (PreH25 : (0 <= i_2)) (PreH26 : (i_2 <= n)) (PreH27 : (0 <= present)) (PreH28 : (present <= 1)) (PreH29 : (0 <= count)) (PreH30 : (count <= i_2)) (PreH31 : (1 <= l)) (PreH32 : (l <= (d + 1 ))) (PreH33 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH34 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH35 : (CopyMaxState original copied n mx_5 )) (PreH36 : (LcmPrefixState copied n mx_5 all_4 )) (PreH37 : (Permutation copied sorted )) (PreH38 : (DivisorBestState original mx_5 q_3 z_2 ans_3 )) (PreH39 : (DivisorScanState sorted d i_2 present count l )) (PreH40 : (z < 2)) (PreH41 : (a_4 <> 0)) (PreH42 : (n = ((@Zlength Z) (original)))) (PreH43 : (((@Zlength Z) (copied)) = n)) (PreH44 : (((@Zlength Z) (sorted)) = n)) (PreH45 : (1 <= n)) (PreH46 : (n <= 2000)) (PreH47 : (1 <= mx_4)) (PreH48 : (mx_4 <= 1000000000)) (PreH49 : (all_3 = mx_4)) (PreH50 : (1 <= q_2)) (PreH51 : (q_2 <= 31623)) (PreH52 : ((q_2 * q_2 ) <= mx_4)) (PreH53 : ((mx_4 % ( q_2 ) ) = 0)) (PreH54 : (0 <= z)) (PreH55 : (z <= 2)) (PreH56 : (0 <= ans_2)) (PreH57 : (ans_2 <= n)) (PreH58 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH59 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH60 : (CopyMaxState original copied n mx_4 )) (PreH61 : (LcmPrefixState copied n mx_4 all_3 )) (PreH62 : (Permutation copied sorted )) (PreH63 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH64 : ((mx_3 % ( q ) ) = 0)) (PreH65 : ((q * q ) <= mx_3)) (PreH66 : (a_3 <> 0)) (PreH67 : (n = ((@Zlength Z) (original)))) (PreH68 : (((@Zlength Z) (copied)) = n)) (PreH69 : (((@Zlength Z) (sorted)) = n)) (PreH70 : (1 <= n)) (PreH71 : (n <= 2000)) (PreH72 : (1 <= mx_3)) (PreH73 : (mx_3 <= 1000000000)) (PreH74 : (all_2 = mx_3)) (PreH75 : (1 <= q)) (PreH76 : (q <= 31624)) (PreH77 : (0 <= ans)) (PreH78 : (ans <= n)) (PreH79 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH80 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH81 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH82 : (CopyMaxState original copied n mx_3 )) (PreH83 : (LcmPrefixState copied n mx_3 all_2 )) (PreH84 : (Permutation copied sorted )) (PreH85 : (DivisorBestState original mx_3 q 0 ans )) (PreH86 : (a_2 <> 0)) (PreH87 : (n = ((@Zlength Z) (original)))) (PreH88 : (((@Zlength Z) (copied)) = n)) (PreH89 : (((@Zlength Z) (sorted)) = n)) (PreH90 : (1 <= n)) (PreH91 : (n <= 2000)) (PreH92 : (1 <= all)) (PreH93 : (all <= 1000000000)) (PreH94 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH95 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH96 : (CopyMaxState original copied n all )) (PreH97 : (LcmPrefixState copied n all all )) (PreH98 : (Permutation copied sorted )) (PreH99 : (Permutation copied sorted )) (PreH100 : (((@Zlength Z) (sorted)) = n)) (PreH101 : (all = mx_2)) (PreH102 : (i >= n)) (PreH103 : (a_2 <> 0)) (PreH104 : (n = ((@Zlength Z) (original)))) (PreH105 : (((@Zlength Z) (copied)) = n)) (PreH106 : (1 <= n)) (PreH107 : (n <= 2000)) (PreH108 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH109 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH110 : (1 <= mx_2)) (PreH111 : (mx_2 <= 1000000000)) (PreH112 : (0 <= i)) (PreH113 : (i <= n)) (PreH114 : (1 <= all)) (PreH115 : (all <= (mx_2 + 1 ))) (PreH116 : (CopyMaxState original copied n mx_2 )) (PreH117 : (LcmPrefixState copied i mx_2 all )) (PreH118 : (finished_i >= n)) (PreH119 : (a <> 0)) (PreH120 : (n = ((@Zlength Z) (original)))) (PreH121 : (1 <= n)) (PreH122 : (n <= 2000)) (PreH123 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH124 : (0 <= finished_i)) (PreH125 : (finished_i <= n)) (PreH126 : (0 <= mx)) (PreH127 : (mx <= 1000000000)) (PreH128 : (CopyMaxState original copied finished_i mx )) (PreH129 : (retval <> 0)) (PreH130 : (original = input_values)) (PreH131 : (n = ((@Zlength Z) (original)))) (PreH132 : (1 <= n)) (PreH133 : (n <= 2000)) (PreH134 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a_5)
  **  ((( &( "mx" ) )) # Int  |-> mx_5)
  **  ((( &( "all" ) )) # Int64  |-> all_4)
  **  ((( &( "q" ) )) # Int  |-> q_3)
  **  ((( &( "z" ) )) # Int  |-> z_2)
  **  ((( &( "ans" ) )) # Int  |-> ans_3)
  **  (IntArray.full input n original )
  **  (IntArray.full a_5 n sorted )
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_48 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z)  (PreH1 : (z >= 2)) (PreH2 : (a_4 <> 0)) (PreH3 : (n = ((@Zlength Z) (original)))) (PreH4 : (((@Zlength Z) (copied)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (1 <= mx_4)) (PreH9 : (mx_4 <= 1000000000)) (PreH10 : (all_3 = mx_4)) (PreH11 : (1 <= q_2)) (PreH12 : (q_2 <= 31623)) (PreH13 : ((q_2 * q_2 ) <= mx_4)) (PreH14 : ((mx_4 % ( q_2 ) ) = 0)) (PreH15 : (0 <= z)) (PreH16 : (z <= 2)) (PreH17 : (0 <= ans_2)) (PreH18 : (ans_2 <= n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH21 : (CopyMaxState original copied n mx_4 )) (PreH22 : (LcmPrefixState copied n mx_4 all_3 )) (PreH23 : (Permutation copied sorted )) (PreH24 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH25 : ((mx_3 % ( q ) ) = 0)) (PreH26 : ((q * q ) <= mx_3)) (PreH27 : (a_3 <> 0)) (PreH28 : (n = ((@Zlength Z) (original)))) (PreH29 : (((@Zlength Z) (copied)) = n)) (PreH30 : (((@Zlength Z) (sorted)) = n)) (PreH31 : (1 <= n)) (PreH32 : (n <= 2000)) (PreH33 : (1 <= mx_3)) (PreH34 : (mx_3 <= 1000000000)) (PreH35 : (all_2 = mx_3)) (PreH36 : (1 <= q)) (PreH37 : (q <= 31624)) (PreH38 : (0 <= ans)) (PreH39 : (ans <= n)) (PreH40 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH41 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH42 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH43 : (CopyMaxState original copied n mx_3 )) (PreH44 : (LcmPrefixState copied n mx_3 all_2 )) (PreH45 : (Permutation copied sorted )) (PreH46 : (DivisorBestState original mx_3 q 0 ans )) (PreH47 : (a_2 <> 0)) (PreH48 : (n = ((@Zlength Z) (original)))) (PreH49 : (((@Zlength Z) (copied)) = n)) (PreH50 : (((@Zlength Z) (sorted)) = n)) (PreH51 : (1 <= n)) (PreH52 : (n <= 2000)) (PreH53 : (1 <= all)) (PreH54 : (all <= 1000000000)) (PreH55 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH56 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH57 : (CopyMaxState original copied n all )) (PreH58 : (LcmPrefixState copied n all all )) (PreH59 : (Permutation copied sorted )) (PreH60 : (Permutation copied sorted )) (PreH61 : (((@Zlength Z) (sorted)) = n)) (PreH62 : (all = mx_2)) (PreH63 : (i >= n)) (PreH64 : (a_2 <> 0)) (PreH65 : (n = ((@Zlength Z) (original)))) (PreH66 : (((@Zlength Z) (copied)) = n)) (PreH67 : (1 <= n)) (PreH68 : (n <= 2000)) (PreH69 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH70 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH71 : (1 <= mx_2)) (PreH72 : (mx_2 <= 1000000000)) (PreH73 : (0 <= i)) (PreH74 : (i <= n)) (PreH75 : (1 <= all)) (PreH76 : (all <= (mx_2 + 1 ))) (PreH77 : (CopyMaxState original copied n mx_2 )) (PreH78 : (LcmPrefixState copied i mx_2 all )) (PreH79 : (finished_i >= n)) (PreH80 : (a <> 0)) (PreH81 : (n = ((@Zlength Z) (original)))) (PreH82 : (1 <= n)) (PreH83 : (n <= 2000)) (PreH84 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH85 : (0 <= finished_i)) (PreH86 : (finished_i <= n)) (PreH87 : (0 <= mx)) (PreH88 : (mx <= 1000000000)) (PreH89 : (CopyMaxState original copied finished_i mx )) (PreH90 : (retval <> 0)) (PreH91 : (original = input_values)) (PreH92 : (n = ((@Zlength Z) (original)))) (PreH93 : (1 <= n)) (PreH94 : (n <= 2000)) (PreH95 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a_4)
  **  ((( &( "mx" ) )) # Int  |-> mx_4)
  **  ((( &( "all" ) )) # Int64  |-> all_3)
  **  ((( &( "q" ) )) # Int  |-> q_2)
  **  ((( &( "ans" ) )) # Int  |-> ans_2)
  **  (IntArray.full input n original )
  **  (IntArray.full a_4 n sorted )
&&
(FnPtrSpec.cmp_int.default))
|--
  “ ((q_2 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (q_2 + 1 )) ”
.

Definition solver_safety_wit_49 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z)  (PreH1 : (z >= 2)) (PreH2 : (a_4 <> 0)) (PreH3 : (n = ((@Zlength Z) (original)))) (PreH4 : (((@Zlength Z) (copied)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (1 <= mx_4)) (PreH9 : (mx_4 <= 1000000000)) (PreH10 : (all_3 = mx_4)) (PreH11 : (1 <= q_2)) (PreH12 : (q_2 <= 31623)) (PreH13 : ((q_2 * q_2 ) <= mx_4)) (PreH14 : ((mx_4 % ( q_2 ) ) = 0)) (PreH15 : (0 <= z)) (PreH16 : (z <= 2)) (PreH17 : (0 <= ans_2)) (PreH18 : (ans_2 <= n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH21 : (CopyMaxState original copied n mx_4 )) (PreH22 : (LcmPrefixState copied n mx_4 all_3 )) (PreH23 : (Permutation copied sorted )) (PreH24 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH25 : ((mx_3 % ( q ) ) = 0)) (PreH26 : ((q * q ) <= mx_3)) (PreH27 : (a_3 <> 0)) (PreH28 : (n = ((@Zlength Z) (original)))) (PreH29 : (((@Zlength Z) (copied)) = n)) (PreH30 : (((@Zlength Z) (sorted)) = n)) (PreH31 : (1 <= n)) (PreH32 : (n <= 2000)) (PreH33 : (1 <= mx_3)) (PreH34 : (mx_3 <= 1000000000)) (PreH35 : (all_2 = mx_3)) (PreH36 : (1 <= q)) (PreH37 : (q <= 31624)) (PreH38 : (0 <= ans)) (PreH39 : (ans <= n)) (PreH40 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH41 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH42 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH43 : (CopyMaxState original copied n mx_3 )) (PreH44 : (LcmPrefixState copied n mx_3 all_2 )) (PreH45 : (Permutation copied sorted )) (PreH46 : (DivisorBestState original mx_3 q 0 ans )) (PreH47 : (a_2 <> 0)) (PreH48 : (n = ((@Zlength Z) (original)))) (PreH49 : (((@Zlength Z) (copied)) = n)) (PreH50 : (((@Zlength Z) (sorted)) = n)) (PreH51 : (1 <= n)) (PreH52 : (n <= 2000)) (PreH53 : (1 <= all)) (PreH54 : (all <= 1000000000)) (PreH55 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH56 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH57 : (CopyMaxState original copied n all )) (PreH58 : (LcmPrefixState copied n all all )) (PreH59 : (Permutation copied sorted )) (PreH60 : (Permutation copied sorted )) (PreH61 : (((@Zlength Z) (sorted)) = n)) (PreH62 : (all = mx_2)) (PreH63 : (i >= n)) (PreH64 : (a_2 <> 0)) (PreH65 : (n = ((@Zlength Z) (original)))) (PreH66 : (((@Zlength Z) (copied)) = n)) (PreH67 : (1 <= n)) (PreH68 : (n <= 2000)) (PreH69 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH70 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH71 : (1 <= mx_2)) (PreH72 : (mx_2 <= 1000000000)) (PreH73 : (0 <= i)) (PreH74 : (i <= n)) (PreH75 : (1 <= all)) (PreH76 : (all <= (mx_2 + 1 ))) (PreH77 : (CopyMaxState original copied n mx_2 )) (PreH78 : (LcmPrefixState copied i mx_2 all )) (PreH79 : (finished_i >= n)) (PreH80 : (a <> 0)) (PreH81 : (n = ((@Zlength Z) (original)))) (PreH82 : (1 <= n)) (PreH83 : (n <= 2000)) (PreH84 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH85 : (0 <= finished_i)) (PreH86 : (finished_i <= n)) (PreH87 : (0 <= mx)) (PreH88 : (mx <= 1000000000)) (PreH89 : (CopyMaxState original copied finished_i mx )) (PreH90 : (retval <> 0)) (PreH91 : (original = input_values)) (PreH92 : (n = ((@Zlength Z) (original)))) (PreH93 : (1 <= n)) (PreH94 : (n <= 2000)) (PreH95 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a_4)
  **  ((( &( "mx" ) )) # Int  |-> mx_4)
  **  ((( &( "all" ) )) # Int64  |-> all_3)
  **  ((( &( "q" ) )) # Int  |-> q_2)
  **  ((( &( "ans" ) )) # Int  |-> ans_2)
  **  (IntArray.full input n original )
  **  (IntArray.full a_4 n sorted )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_50 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z)  (PreH1 : ((mx_3 % ( q ) ) <> 0)) (PreH2 : ((q * q ) <= mx_3)) (PreH3 : (a_3 <> 0)) (PreH4 : (n = ((@Zlength Z) (original)))) (PreH5 : (((@Zlength Z) (copied)) = n)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 2000)) (PreH9 : (1 <= mx_3)) (PreH10 : (mx_3 <= 1000000000)) (PreH11 : (all_2 = mx_3)) (PreH12 : (1 <= q)) (PreH13 : (q <= 31624)) (PreH14 : (0 <= ans)) (PreH15 : (ans <= n)) (PreH16 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH19 : (CopyMaxState original copied n mx_3 )) (PreH20 : (LcmPrefixState copied n mx_3 all_2 )) (PreH21 : (Permutation copied sorted )) (PreH22 : (DivisorBestState original mx_3 q 0 ans )) (PreH23 : (a_2 <> 0)) (PreH24 : (n = ((@Zlength Z) (original)))) (PreH25 : (((@Zlength Z) (copied)) = n)) (PreH26 : (((@Zlength Z) (sorted)) = n)) (PreH27 : (1 <= n)) (PreH28 : (n <= 2000)) (PreH29 : (1 <= all)) (PreH30 : (all <= 1000000000)) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH33 : (CopyMaxState original copied n all )) (PreH34 : (LcmPrefixState copied n all all )) (PreH35 : (Permutation copied sorted )) (PreH36 : (Permutation copied sorted )) (PreH37 : (((@Zlength Z) (sorted)) = n)) (PreH38 : (all = mx_2)) (PreH39 : (i >= n)) (PreH40 : (a_2 <> 0)) (PreH41 : (n = ((@Zlength Z) (original)))) (PreH42 : (((@Zlength Z) (copied)) = n)) (PreH43 : (1 <= n)) (PreH44 : (n <= 2000)) (PreH45 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH46 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH47 : (1 <= mx_2)) (PreH48 : (mx_2 <= 1000000000)) (PreH49 : (0 <= i)) (PreH50 : (i <= n)) (PreH51 : (1 <= all)) (PreH52 : (all <= (mx_2 + 1 ))) (PreH53 : (CopyMaxState original copied n mx_2 )) (PreH54 : (LcmPrefixState copied i mx_2 all )) (PreH55 : (finished_i >= n)) (PreH56 : (a <> 0)) (PreH57 : (n = ((@Zlength Z) (original)))) (PreH58 : (1 <= n)) (PreH59 : (n <= 2000)) (PreH60 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH61 : (0 <= finished_i)) (PreH62 : (finished_i <= n)) (PreH63 : (0 <= mx)) (PreH64 : (mx <= 1000000000)) (PreH65 : (CopyMaxState original copied finished_i mx )) (PreH66 : (retval <> 0)) (PreH67 : (original = input_values)) (PreH68 : (n = ((@Zlength Z) (original)))) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a_3)
  **  ((( &( "mx" ) )) # Int  |-> mx_3)
  **  ((( &( "all" ) )) # Int64  |-> all_2)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.full input n original )
  **  (IntArray.full a_3 n sorted )
&&
(FnPtrSpec.cmp_int.default))
|--
  “ ((q + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (q + 1 )) ”
.

Definition solver_safety_wit_51 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z)  (PreH1 : ((mx_3 % ( q ) ) <> 0)) (PreH2 : ((q * q ) <= mx_3)) (PreH3 : (a_3 <> 0)) (PreH4 : (n = ((@Zlength Z) (original)))) (PreH5 : (((@Zlength Z) (copied)) = n)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 2000)) (PreH9 : (1 <= mx_3)) (PreH10 : (mx_3 <= 1000000000)) (PreH11 : (all_2 = mx_3)) (PreH12 : (1 <= q)) (PreH13 : (q <= 31624)) (PreH14 : (0 <= ans)) (PreH15 : (ans <= n)) (PreH16 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH19 : (CopyMaxState original copied n mx_3 )) (PreH20 : (LcmPrefixState copied n mx_3 all_2 )) (PreH21 : (Permutation copied sorted )) (PreH22 : (DivisorBestState original mx_3 q 0 ans )) (PreH23 : (a_2 <> 0)) (PreH24 : (n = ((@Zlength Z) (original)))) (PreH25 : (((@Zlength Z) (copied)) = n)) (PreH26 : (((@Zlength Z) (sorted)) = n)) (PreH27 : (1 <= n)) (PreH28 : (n <= 2000)) (PreH29 : (1 <= all)) (PreH30 : (all <= 1000000000)) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH33 : (CopyMaxState original copied n all )) (PreH34 : (LcmPrefixState copied n all all )) (PreH35 : (Permutation copied sorted )) (PreH36 : (Permutation copied sorted )) (PreH37 : (((@Zlength Z) (sorted)) = n)) (PreH38 : (all = mx_2)) (PreH39 : (i >= n)) (PreH40 : (a_2 <> 0)) (PreH41 : (n = ((@Zlength Z) (original)))) (PreH42 : (((@Zlength Z) (copied)) = n)) (PreH43 : (1 <= n)) (PreH44 : (n <= 2000)) (PreH45 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH46 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH47 : (1 <= mx_2)) (PreH48 : (mx_2 <= 1000000000)) (PreH49 : (0 <= i)) (PreH50 : (i <= n)) (PreH51 : (1 <= all)) (PreH52 : (all <= (mx_2 + 1 ))) (PreH53 : (CopyMaxState original copied n mx_2 )) (PreH54 : (LcmPrefixState copied i mx_2 all )) (PreH55 : (finished_i >= n)) (PreH56 : (a <> 0)) (PreH57 : (n = ((@Zlength Z) (original)))) (PreH58 : (1 <= n)) (PreH59 : (n <= 2000)) (PreH60 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH61 : (0 <= finished_i)) (PreH62 : (finished_i <= n)) (PreH63 : (0 <= mx)) (PreH64 : (mx <= 1000000000)) (PreH65 : (CopyMaxState original copied finished_i mx )) (PreH66 : (retval <> 0)) (PreH67 : (original = input_values)) (PreH68 : (n = ((@Zlength Z) (original)))) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a_3)
  **  ((( &( "mx" ) )) # Int  |-> mx_3)
  **  ((( &( "all" ) )) # Int64  |-> all_2)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.full input n original )
  **  (IntArray.full a_3 n sorted )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
forall (input_values: (@list Z)) (input: Z) (n: Z)  (PreH1 : (1 <= ((@Zlength Z) (input_values)))) (PreH2 : (((@Zlength Z) (input_values)) <= 2000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input_values)))) -> ((1 <= (Znth i input_values 0)) /\ ((Znth i input_values 0) <= 1000000000)))) (PreH4 : (n = ((@Zlength Z) (input_values)))),
  (IntArray.full input n input_values )
|--
  EX (original: (@list Z)) ,
  “ (original = input_values) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  (IntArray.full input n original )
.

Definition solver_entail_wit_2 :=
(
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (original = input_values)) (PreH3 : (n = ((@Zlength Z) (original)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  (IntArray.undef_full retval n )
  **  (IntArray.full input n original )
|--
  EX (copied: (@list Z)) ,
  “ (retval <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 1000000000) ”
  &&  “ (CopyMaxState original copied 0 0 ) ”
  &&  “ (retval <> 0) ”
  &&  “ (original = input_values) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  (IntArray.full input n original )
  **  (IntArray.seg retval 0 0 copied )
  **  (IntArray.undef_seg retval 0 n )
) \/
(
forall (input_values: (@list Z)) (n: Z) (original: (@list Z)) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (original = input_values)) (PreH3 : (n = ((@Zlength Z) (original)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  TT && emp 
|--
  “ (CopyMaxState input_values (@nil Z) 0 0 ) ”
  &&  emp
).

Definition solver_entail_wit_2_split_goal_1 :=
forall (input_values: (@list Z)) (n: Z) (original: (@list Z)) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (original = input_values)) (PreH3 : (n = ((@Zlength Z) (original)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  (CopyMaxState input_values (@nil Z) 0 0 )
.

Definition solver_entail_wit_3_1 :=
(
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (retval: Z) (copied: (@list Z)) (a: Z) (i: Z) (mx: Z)  (PreH1 : ((Znth (i - 0 ) ((@app Z) (copied) (((@cons Z) ((Znth i original 0)) ((@nil Z))))) 0) > mx)) (PreH2 : (i < n)) (PreH3 : (a <> 0)) (PreH4 : (n = ((@Zlength Z) (original)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= mx)) (PreH11 : (mx <= 1000000000)) (PreH12 : (CopyMaxState original copied i mx )) (PreH13 : (retval <> 0)) (PreH14 : (original = input_values)) (PreH15 : (n = ((@Zlength Z) (original)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 2000)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  (IntArray.seg a 0 (i + 1 ) ((@app Z) (copied) (((@cons Z) ((Znth i original 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg a (i + 1 ) n )
  **  (IntArray.full input n original )
|--
  EX (copied_2: (@list Z)) ,
  “ (a <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (Znth (i - 0 ) ((@app Z) (copied) (((@cons Z) ((Znth i original 0)) ((@nil Z))))) 0)) ”
  &&  “ ((Znth (i - 0 ) ((@app Z) (copied) (((@cons Z) ((Znth i original 0)) ((@nil Z))))) 0) <= 1000000000) ”
  &&  “ (CopyMaxState original copied_2 (i + 1 ) (Znth (i - 0 ) ((@app Z) (copied) (((@cons Z) ((Znth i original 0)) ((@nil Z))))) 0) ) ”
  &&  “ (retval <> 0) ”
  &&  “ (original = input_values) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  (IntArray.full input n original )
  **  (IntArray.seg a 0 (i + 1 ) copied_2 )
  **  (IntArray.undef_seg a (i + 1 ) n )
) \/
(
forall (input_values: (@list Z)) (n: Z) (original: (@list Z)) (retval: Z) (copied: (@list Z)) (a: Z) (i: Z) (mx: Z)  (PreH1 : ((Znth (i - 0 ) ((@app Z) (copied) (((@cons Z) ((Znth i original 0)) ((@nil Z))))) 0) > mx)) (PreH2 : (i < n)) (PreH3 : (a <> 0)) (PreH4 : (n = ((@Zlength Z) (original)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= mx)) (PreH11 : (mx <= 1000000000)) (PreH12 : (CopyMaxState original copied i mx )) (PreH13 : (retval <> 0)) (PreH14 : (original = input_values)) (PreH15 : (n = ((@Zlength Z) (original)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 2000)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  TT && emp 
|--
  “ (CopyMaxState input_values ((@app Z) (copied) (((@cons Z) ((Znth i input_values 0)) ((@nil Z))))) (i + 1 ) (Znth (i - 0 ) ((@app Z) (copied) (((@cons Z) ((Znth i input_values 0)) ((@nil Z))))) 0) ) ”
  &&  “ ((Znth (i - 0 ) ((@app Z) (copied) (((@cons Z) ((Znth i input_values 0)) ((@nil Z))))) 0) <= 1000000000) ”
  &&  emp
).

Definition solver_entail_wit_3_1_split_goal_1 :=
forall (input_values: (@list Z)) (n: Z) (original: (@list Z)) (retval: Z) (copied: (@list Z)) (a: Z) (i: Z) (mx: Z)  (PreH1 : ((Znth (i - 0 ) ((@app Z) (copied) (((@cons Z) ((Znth i original 0)) ((@nil Z))))) 0) > mx)) (PreH2 : (i < n)) (PreH3 : (a <> 0)) (PreH4 : (n = ((@Zlength Z) (original)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= mx)) (PreH11 : (mx <= 1000000000)) (PreH12 : (CopyMaxState original copied i mx )) (PreH13 : (retval <> 0)) (PreH14 : (original = input_values)) (PreH15 : (n = ((@Zlength Z) (original)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 2000)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  (CopyMaxState input_values ((@app Z) (copied) (((@cons Z) ((Znth i input_values 0)) ((@nil Z))))) (i + 1 ) (Znth (i - 0 ) ((@app Z) (copied) (((@cons Z) ((Znth i input_values 0)) ((@nil Z))))) 0) )
.

Definition solver_entail_wit_3_1_split_goal_2 :=
forall (input_values: (@list Z)) (n: Z) (original: (@list Z)) (retval: Z) (copied: (@list Z)) (a: Z) (i: Z) (mx: Z)  (PreH1 : ((Znth (i - 0 ) ((@app Z) (copied) (((@cons Z) ((Znth i original 0)) ((@nil Z))))) 0) > mx)) (PreH2 : (i < n)) (PreH3 : (a <> 0)) (PreH4 : (n = ((@Zlength Z) (original)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= mx)) (PreH11 : (mx <= 1000000000)) (PreH12 : (CopyMaxState original copied i mx )) (PreH13 : (retval <> 0)) (PreH14 : (original = input_values)) (PreH15 : (n = ((@Zlength Z) (original)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 2000)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  ((Znth (i - 0 ) ((@app Z) (copied) (((@cons Z) ((Znth i input_values 0)) ((@nil Z))))) 0) <= 1000000000)
.

Definition solver_entail_wit_3_2 :=
(
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (retval: Z) (copied: (@list Z)) (a: Z) (i: Z) (mx: Z)  (PreH1 : ((Znth (i - 0 ) ((@app Z) (copied) (((@cons Z) ((Znth i original 0)) ((@nil Z))))) 0) <= mx)) (PreH2 : (i < n)) (PreH3 : (a <> 0)) (PreH4 : (n = ((@Zlength Z) (original)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= mx)) (PreH11 : (mx <= 1000000000)) (PreH12 : (CopyMaxState original copied i mx )) (PreH13 : (retval <> 0)) (PreH14 : (original = input_values)) (PreH15 : (n = ((@Zlength Z) (original)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 2000)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  (IntArray.seg a 0 (i + 1 ) ((@app Z) (copied) (((@cons Z) ((Znth i original 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg a (i + 1 ) n )
  **  (IntArray.full input n original )
|--
  EX (copied_2: (@list Z)) ,
  “ (a <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= mx) ”
  &&  “ (mx <= 1000000000) ”
  &&  “ (CopyMaxState original copied_2 (i + 1 ) mx ) ”
  &&  “ (retval <> 0) ”
  &&  “ (original = input_values) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  (IntArray.full input n original )
  **  (IntArray.seg a 0 (i + 1 ) copied_2 )
  **  (IntArray.undef_seg a (i + 1 ) n )
) \/
(
forall (input_values: (@list Z)) (n: Z) (original: (@list Z)) (retval: Z) (copied: (@list Z)) (a: Z) (i: Z) (mx: Z)  (PreH1 : ((Znth (i - 0 ) ((@app Z) (copied) (((@cons Z) ((Znth i original 0)) ((@nil Z))))) 0) <= mx)) (PreH2 : (i < n)) (PreH3 : (a <> 0)) (PreH4 : (n = ((@Zlength Z) (original)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= mx)) (PreH11 : (mx <= 1000000000)) (PreH12 : (CopyMaxState original copied i mx )) (PreH13 : (retval <> 0)) (PreH14 : (original = input_values)) (PreH15 : (n = ((@Zlength Z) (original)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 2000)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  TT && emp 
|--
  “ (CopyMaxState input_values ((@app Z) (copied) (((@cons Z) ((Znth i input_values 0)) ((@nil Z))))) (i + 1 ) mx ) ”
  &&  emp
).

Definition solver_entail_wit_3_2_split_goal_1 :=
forall (input_values: (@list Z)) (n: Z) (original: (@list Z)) (retval: Z) (copied: (@list Z)) (a: Z) (i: Z) (mx: Z)  (PreH1 : ((Znth (i - 0 ) ((@app Z) (copied) (((@cons Z) ((Znth i original 0)) ((@nil Z))))) 0) <= mx)) (PreH2 : (i < n)) (PreH3 : (a <> 0)) (PreH4 : (n = ((@Zlength Z) (original)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= mx)) (PreH11 : (mx <= 1000000000)) (PreH12 : (CopyMaxState original copied i mx )) (PreH13 : (retval <> 0)) (PreH14 : (original = input_values)) (PreH15 : (n = ((@Zlength Z) (original)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 2000)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  (CopyMaxState input_values ((@app Z) (copied) (((@cons Z) ((Znth i input_values 0)) ((@nil Z))))) (i + 1 ) mx )
.

Definition solver_entail_wit_4 :=
(
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (retval: Z) (a: Z) (mx: Z)  (PreH1 : (finished_i >= n)) (PreH2 : (a <> 0)) (PreH3 : (n = ((@Zlength Z) (original)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH7 : (0 <= finished_i)) (PreH8 : (finished_i <= n)) (PreH9 : (0 <= mx)) (PreH10 : (mx <= 1000000000)) (PreH11 : (CopyMaxState original copied finished_i mx )) (PreH12 : (retval <> 0)) (PreH13 : (original = input_values)) (PreH14 : (n = ((@Zlength Z) (original)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 2000)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  (IntArray.full a n copied )
  **  (IntArray.full input n original )
|--
  “ (a <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000))) ”
  &&  “ (1 <= mx) ”
  &&  “ (mx <= 1000000000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (mx + 1 )) ”
  &&  “ (CopyMaxState original copied n mx ) ”
  &&  “ (LcmPrefixState copied 0 mx 1 ) ”
  &&  “ (finished_i >= n) ”
  &&  “ (a <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ (0 <= finished_i) ”
  &&  “ (finished_i <= n) ”
  &&  “ (0 <= mx) ”
  &&  “ (mx <= 1000000000) ”
  &&  “ (CopyMaxState original copied finished_i mx ) ”
  &&  “ (retval <> 0) ”
  &&  “ (original = input_values) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  (IntArray.full input n original )
  **  (IntArray.full a n copied )
) \/
(
forall (input_values: (@list Z)) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (retval: Z) (a: Z) (mx: Z)  (PreH1 : (finished_i >= n)) (PreH2 : (a <> 0)) (PreH3 : (n = ((@Zlength Z) (original)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH7 : (0 <= finished_i)) (PreH8 : (finished_i <= n)) (PreH9 : (0 <= mx)) (PreH10 : (mx <= 1000000000)) (PreH11 : (CopyMaxState original copied finished_i mx )) (PreH12 : (retval <> 0)) (PreH13 : (original = input_values)) (PreH14 : (n = ((@Zlength Z) (original)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 2000)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  TT && emp 
|--
  “ (LcmPrefixState copied 0 mx 1 ) ”
  &&  “ (CopyMaxState input_values copied n mx ) ”
  &&  “ (1 <= mx) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  emp
).

Definition solver_entail_wit_4_split_goal_1 :=
forall (input_values: (@list Z)) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (retval: Z) (a: Z) (mx: Z)  (PreH1 : (finished_i >= n)) (PreH2 : (a <> 0)) (PreH3 : (n = ((@Zlength Z) (original)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH7 : (0 <= finished_i)) (PreH8 : (finished_i <= n)) (PreH9 : (0 <= mx)) (PreH10 : (mx <= 1000000000)) (PreH11 : (CopyMaxState original copied finished_i mx )) (PreH12 : (retval <> 0)) (PreH13 : (original = input_values)) (PreH14 : (n = ((@Zlength Z) (original)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 2000)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  (LcmPrefixState copied 0 mx 1 )
.

Definition solver_entail_wit_4_split_goal_2 :=
forall (input_values: (@list Z)) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (retval: Z) (a: Z) (mx: Z)  (PreH1 : (finished_i >= n)) (PreH2 : (a <> 0)) (PreH3 : (n = ((@Zlength Z) (original)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH7 : (0 <= finished_i)) (PreH8 : (finished_i <= n)) (PreH9 : (0 <= mx)) (PreH10 : (mx <= 1000000000)) (PreH11 : (CopyMaxState original copied finished_i mx )) (PreH12 : (retval <> 0)) (PreH13 : (original = input_values)) (PreH14 : (n = ((@Zlength Z) (original)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 2000)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  (CopyMaxState input_values copied n mx )
.

Definition solver_entail_wit_4_split_goal_3 :=
forall (input_values: (@list Z)) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (retval: Z) (a: Z) (mx: Z)  (PreH1 : (finished_i >= n)) (PreH2 : (a <> 0)) (PreH3 : (n = ((@Zlength Z) (original)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH7 : (0 <= finished_i)) (PreH8 : (finished_i <= n)) (PreH9 : (0 <= mx)) (PreH10 : (mx <= 1000000000)) (PreH11 : (CopyMaxState original copied finished_i mx )) (PreH12 : (retval <> 0)) (PreH13 : (original = input_values)) (PreH14 : (n = ((@Zlength Z) (original)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 2000)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  (1 <= mx)
.

Definition solver_entail_wit_4_split_goal_4 :=
forall (input_values: (@list Z)) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (retval: Z) (a: Z) (mx: Z)  (PreH1 : (finished_i >= n)) (PreH2 : (a <> 0)) (PreH3 : (n = ((@Zlength Z) (original)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH7 : (0 <= finished_i)) (PreH8 : (finished_i <= n)) (PreH9 : (0 <= mx)) (PreH10 : (mx <= 1000000000)) (PreH11 : (CopyMaxState original copied finished_i mx )) (PreH12 : (retval <> 0)) (PreH13 : (original = input_values)) (PreH14 : (n = ((@Zlength Z) (original)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 2000)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))
.

Definition solver_entail_wit_4_split_goal_5 :=
forall (input_values: (@list Z)) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (retval: Z) (a: Z) (mx: Z)  (PreH1 : (finished_i >= n)) (PreH2 : (a <> 0)) (PreH3 : (n = ((@Zlength Z) (original)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH7 : (0 <= finished_i)) (PreH8 : (finished_i <= n)) (PreH9 : (0 <= mx)) (PreH10 : (mx <= 1000000000)) (PreH11 : (CopyMaxState original copied finished_i mx )) (PreH12 : (retval <> 0)) (PreH13 : (original = input_values)) (PreH14 : (n = ((@Zlength Z) (original)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 2000)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  (((@Zlength Z) (copied)) = n)
.

Definition solver_entail_wit_5 :=
(
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (retval_2: Z)  (PreH1 : (1 <= retval_2)) (PreH2 : (retval_2 <= (mx_2 + 1 ))) (PreH3 : (LcmCapValue all (Znth i copied 0) mx_2 retval_2 )) (PreH4 : (i < n)) (PreH5 : (a_2 <> 0)) (PreH6 : (n = ((@Zlength Z) (original)))) (PreH7 : (((@Zlength Z) (copied)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH12 : (1 <= mx_2)) (PreH13 : (mx_2 <= 1000000000)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (1 <= all)) (PreH17 : (all <= (mx_2 + 1 ))) (PreH18 : (CopyMaxState original copied n mx_2 )) (PreH19 : (LcmPrefixState copied i mx_2 all )) (PreH20 : (finished_i >= n)) (PreH21 : (a <> 0)) (PreH22 : (n = ((@Zlength Z) (original)))) (PreH23 : (1 <= n)) (PreH24 : (n <= 2000)) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH26 : (0 <= finished_i)) (PreH27 : (finished_i <= n)) (PreH28 : (0 <= mx)) (PreH29 : (mx <= 1000000000)) (PreH30 : (CopyMaxState original copied finished_i mx )) (PreH31 : (retval <> 0)) (PreH32 : (original = input_values)) (PreH33 : (n = ((@Zlength Z) (original)))) (PreH34 : (1 <= n)) (PreH35 : (n <= 2000)) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  (IntArray.full a_2 n copied )
  **  (IntArray.full input n original )
|--
  “ (a_2 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000))) ”
  &&  “ (1 <= mx_2) ”
  &&  “ (mx_2 <= 1000000000) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (1 <= retval_2) ”
  &&  “ (retval_2 <= (mx_2 + 1 )) ”
  &&  “ (CopyMaxState original copied n mx_2 ) ”
  &&  “ (LcmPrefixState copied (i + 1 ) mx_2 retval_2 ) ”
  &&  “ (finished_i >= n) ”
  &&  “ (a <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ (0 <= finished_i) ”
  &&  “ (finished_i <= n) ”
  &&  “ (0 <= mx) ”
  &&  “ (mx <= 1000000000) ”
  &&  “ (CopyMaxState original copied finished_i mx ) ”
  &&  “ (retval <> 0) ”
  &&  “ (original = input_values) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  (IntArray.full input n original )
  **  (IntArray.full a_2 n copied )
) \/
(
forall (input_values: (@list Z)) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (retval_2: Z)  (PreH1 : (1 <= retval_2)) (PreH2 : (retval_2 <= (mx_2 + 1 ))) (PreH3 : (LcmCapValue all (Znth i copied 0) mx_2 retval_2 )) (PreH4 : (i < n)) (PreH5 : (a_2 <> 0)) (PreH6 : (n = ((@Zlength Z) (original)))) (PreH7 : (((@Zlength Z) (copied)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH12 : (1 <= mx_2)) (PreH13 : (mx_2 <= 1000000000)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (1 <= all)) (PreH17 : (all <= (mx_2 + 1 ))) (PreH18 : (CopyMaxState original copied n mx_2 )) (PreH19 : (LcmPrefixState copied i mx_2 all )) (PreH20 : (finished_i >= n)) (PreH21 : (a <> 0)) (PreH22 : (n = ((@Zlength Z) (original)))) (PreH23 : (1 <= n)) (PreH24 : (n <= 2000)) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH26 : (0 <= finished_i)) (PreH27 : (finished_i <= n)) (PreH28 : (0 <= mx)) (PreH29 : (mx <= 1000000000)) (PreH30 : (CopyMaxState original copied finished_i mx )) (PreH31 : (retval <> 0)) (PreH32 : (original = input_values)) (PreH33 : (n = ((@Zlength Z) (original)))) (PreH34 : (1 <= n)) (PreH35 : (n <= 2000)) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  TT && emp 
|--
  “ (LcmPrefixState copied (i + 1 ) mx_2 retval_2 ) ”
  &&  emp
).

Definition solver_entail_wit_5_split_goal_1 :=
forall (input_values: (@list Z)) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (retval_2: Z)  (PreH1 : (1 <= retval_2)) (PreH2 : (retval_2 <= (mx_2 + 1 ))) (PreH3 : (LcmCapValue all (Znth i copied 0) mx_2 retval_2 )) (PreH4 : (i < n)) (PreH5 : (a_2 <> 0)) (PreH6 : (n = ((@Zlength Z) (original)))) (PreH7 : (((@Zlength Z) (copied)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH12 : (1 <= mx_2)) (PreH13 : (mx_2 <= 1000000000)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (1 <= all)) (PreH17 : (all <= (mx_2 + 1 ))) (PreH18 : (CopyMaxState original copied n mx_2 )) (PreH19 : (LcmPrefixState copied i mx_2 all )) (PreH20 : (finished_i >= n)) (PreH21 : (a <> 0)) (PreH22 : (n = ((@Zlength Z) (original)))) (PreH23 : (1 <= n)) (PreH24 : (n <= 2000)) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH26 : (0 <= finished_i)) (PreH27 : (finished_i <= n)) (PreH28 : (0 <= mx)) (PreH29 : (mx <= 1000000000)) (PreH30 : (CopyMaxState original copied finished_i mx )) (PreH31 : (retval <> 0)) (PreH32 : (original = input_values)) (PreH33 : (n = ((@Zlength Z) (original)))) (PreH34 : (1 <= n)) (PreH35 : (n <= 2000)) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  (LcmPrefixState copied (i + 1 ) mx_2 retval_2 )
.

Definition solver_entail_wit_6 :=
(
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z)  (PreH1 : (all <> mx_2)) (PreH2 : (i >= n)) (PreH3 : (a_2 <> 0)) (PreH4 : (n = ((@Zlength Z) (original)))) (PreH5 : (((@Zlength Z) (copied)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH10 : (1 <= mx_2)) (PreH11 : (mx_2 <= 1000000000)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (1 <= all)) (PreH15 : (all <= (mx_2 + 1 ))) (PreH16 : (CopyMaxState original copied n mx_2 )) (PreH17 : (LcmPrefixState copied i mx_2 all )) (PreH18 : (finished_i >= n)) (PreH19 : (a <> 0)) (PreH20 : (n = ((@Zlength Z) (original)))) (PreH21 : (1 <= n)) (PreH22 : (n <= 2000)) (PreH23 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH24 : (0 <= finished_i)) (PreH25 : (finished_i <= n)) (PreH26 : (0 <= mx)) (PreH27 : (mx <= 1000000000)) (PreH28 : (CopyMaxState original copied finished_i mx )) (PreH29 : (retval <> 0)) (PreH30 : (original = input_values)) (PreH31 : (n = ((@Zlength Z) (original)))) (PreH32 : (1 <= n)) (PreH33 : (n <= 2000)) (PreH34 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  (IntArray.full input n original )
  **  (IntArray.full a_2 n copied )
|--
  “ (a_2 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= mx_2) ”
  &&  “ (mx_2 <= 1000000000) ”
  &&  “ (all <> mx_2) ”
  &&  “ (CopyMaxState original copied n mx_2 ) ”
  &&  “ (LcmPrefixState copied n mx_2 all ) ”
  &&  “ (Spec original n ) ”
  &&  “ (all <> mx_2) ”
  &&  “ (i >= n) ”
  &&  “ (a_2 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000))) ”
  &&  “ (1 <= mx_2) ”
  &&  “ (mx_2 <= 1000000000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= all) ”
  &&  “ (all <= (mx_2 + 1 )) ”
  &&  “ (CopyMaxState original copied n mx_2 ) ”
  &&  “ (LcmPrefixState copied i mx_2 all ) ”
  &&  “ (finished_i >= n) ”
  &&  “ (a <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ (0 <= finished_i) ”
  &&  “ (finished_i <= n) ”
  &&  “ (0 <= mx) ”
  &&  “ (mx <= 1000000000) ”
  &&  “ (CopyMaxState original copied finished_i mx ) ”
  &&  “ (retval <> 0) ”
  &&  “ (original = input_values) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  (IntArray.full input n original )
  **  (IntArray.full a_2 n copied )
) \/
(
forall (input_values: (@list Z)) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z)  (PreH1 : (all <> mx_2)) (PreH2 : (i >= n)) (PreH3 : (a_2 <> 0)) (PreH4 : (n = ((@Zlength Z) (original)))) (PreH5 : (((@Zlength Z) (copied)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH10 : (1 <= mx_2)) (PreH11 : (mx_2 <= 1000000000)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (1 <= all)) (PreH15 : (all <= (mx_2 + 1 ))) (PreH16 : (CopyMaxState original copied n mx_2 )) (PreH17 : (LcmPrefixState copied i mx_2 all )) (PreH18 : (finished_i >= n)) (PreH19 : (a <> 0)) (PreH20 : (n = ((@Zlength Z) (original)))) (PreH21 : (1 <= n)) (PreH22 : (n <= 2000)) (PreH23 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH24 : (0 <= finished_i)) (PreH25 : (finished_i <= n)) (PreH26 : (0 <= mx)) (PreH27 : (mx <= 1000000000)) (PreH28 : (CopyMaxState original copied finished_i mx )) (PreH29 : (retval <> 0)) (PreH30 : (original = input_values)) (PreH31 : (n = ((@Zlength Z) (original)))) (PreH32 : (1 <= n)) (PreH33 : (n <= 2000)) (PreH34 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  TT && emp 
|--
  “ (Spec input_values n ) ”
  &&  “ (LcmPrefixState copied n mx_2 all ) ”
  &&  emp
).

Definition solver_entail_wit_6_split_goal_1 :=
forall (input_values: (@list Z)) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z)  (PreH1 : (all <> mx_2)) (PreH2 : (i >= n)) (PreH3 : (a_2 <> 0)) (PreH4 : (n = ((@Zlength Z) (original)))) (PreH5 : (((@Zlength Z) (copied)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH10 : (1 <= mx_2)) (PreH11 : (mx_2 <= 1000000000)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (1 <= all)) (PreH15 : (all <= (mx_2 + 1 ))) (PreH16 : (CopyMaxState original copied n mx_2 )) (PreH17 : (LcmPrefixState copied i mx_2 all )) (PreH18 : (finished_i >= n)) (PreH19 : (a <> 0)) (PreH20 : (n = ((@Zlength Z) (original)))) (PreH21 : (1 <= n)) (PreH22 : (n <= 2000)) (PreH23 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH24 : (0 <= finished_i)) (PreH25 : (finished_i <= n)) (PreH26 : (0 <= mx)) (PreH27 : (mx <= 1000000000)) (PreH28 : (CopyMaxState original copied finished_i mx )) (PreH29 : (retval <> 0)) (PreH30 : (original = input_values)) (PreH31 : (n = ((@Zlength Z) (original)))) (PreH32 : (1 <= n)) (PreH33 : (n <= 2000)) (PreH34 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  (Spec input_values n )
.

Definition solver_entail_wit_6_split_goal_2 :=
forall (input_values: (@list Z)) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z)  (PreH1 : (all <> mx_2)) (PreH2 : (i >= n)) (PreH3 : (a_2 <> 0)) (PreH4 : (n = ((@Zlength Z) (original)))) (PreH5 : (((@Zlength Z) (copied)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH10 : (1 <= mx_2)) (PreH11 : (mx_2 <= 1000000000)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (1 <= all)) (PreH15 : (all <= (mx_2 + 1 ))) (PreH16 : (CopyMaxState original copied n mx_2 )) (PreH17 : (LcmPrefixState copied i mx_2 all )) (PreH18 : (finished_i >= n)) (PreH19 : (a <> 0)) (PreH20 : (n = ((@Zlength Z) (original)))) (PreH21 : (1 <= n)) (PreH22 : (n <= 2000)) (PreH23 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH24 : (0 <= finished_i)) (PreH25 : (finished_i <= n)) (PreH26 : (0 <= mx)) (PreH27 : (mx <= 1000000000)) (PreH28 : (CopyMaxState original copied finished_i mx )) (PreH29 : (retval <> 0)) (PreH30 : (original = input_values)) (PreH31 : (n = ((@Zlength Z) (original)))) (PreH32 : (1 <= n)) (PreH33 : (n <= 2000)) (PreH34 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  (LcmPrefixState copied n mx_2 all )
.

Definition solver_entail_wit_7 :=
(
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z)  (PreH1 : (Permutation copied sorted )) (PreH2 : (((@Zlength Z) (sorted)) = n)) (PreH3 : (all = mx_2)) (PreH4 : (i >= n)) (PreH5 : (a_2 <> 0)) (PreH6 : (n = ((@Zlength Z) (original)))) (PreH7 : (((@Zlength Z) (copied)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH12 : (1 <= mx_2)) (PreH13 : (mx_2 <= 1000000000)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (1 <= all)) (PreH17 : (all <= (mx_2 + 1 ))) (PreH18 : (CopyMaxState original copied n mx_2 )) (PreH19 : (LcmPrefixState copied i mx_2 all )) (PreH20 : (finished_i >= n)) (PreH21 : (a <> 0)) (PreH22 : (n = ((@Zlength Z) (original)))) (PreH23 : (1 <= n)) (PreH24 : (n <= 2000)) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH26 : (0 <= finished_i)) (PreH27 : (finished_i <= n)) (PreH28 : (0 <= mx)) (PreH29 : (mx <= 1000000000)) (PreH30 : (CopyMaxState original copied finished_i mx )) (PreH31 : (retval <> 0)) (PreH32 : (original = input_values)) (PreH33 : (n = ((@Zlength Z) (original)))) (PreH34 : (1 <= n)) (PreH35 : (n <= 2000)) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  (IntArray.full a_2 n sorted )
  **  (IntArray.full input n original )
&&
(FnPtrSpec.cmp_int.default))
|--
(  “ (a_2 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= all) ”
  &&  “ (all <= 1000000000) ”
  &&  “ (all = all) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n all ) ”
  &&  “ (LcmPrefixState copied n all all ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (all = all) ”
  &&  “ (i >= n) ”
  &&  “ (a_2 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000))) ”
  &&  “ (1 <= all) ”
  &&  “ (all <= 1000000000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= all) ”
  &&  “ (all <= (all + 1 )) ”
  &&  “ (CopyMaxState original copied n all ) ”
  &&  “ (LcmPrefixState copied i all all ) ”
  &&  “ (finished_i >= n) ”
  &&  “ (a <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ (0 <= finished_i) ”
  &&  “ (finished_i <= n) ”
  &&  “ (0 <= mx) ”
  &&  “ (mx <= 1000000000) ”
  &&  “ (CopyMaxState original copied finished_i mx ) ”
  &&  “ (retval <> 0) ”
  &&  “ (original = input_values) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  (IntArray.full input n original )
  **  (IntArray.full a_2 n sorted )
&&
(FnPtrSpec.cmp_int.default))
) \/
(
forall (input_values: (@list Z)) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z)  (PreH1 : (Permutation copied sorted )) (PreH2 : (((@Zlength Z) (sorted)) = n)) (PreH3 : (all = mx_2)) (PreH4 : (i >= n)) (PreH5 : (a_2 <> 0)) (PreH6 : (n = ((@Zlength Z) (original)))) (PreH7 : (((@Zlength Z) (copied)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH12 : (1 <= mx_2)) (PreH13 : (mx_2 <= 1000000000)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (1 <= all)) (PreH17 : (all <= (mx_2 + 1 ))) (PreH18 : (CopyMaxState original copied n mx_2 )) (PreH19 : (LcmPrefixState copied i mx_2 all )) (PreH20 : (finished_i >= n)) (PreH21 : (a <> 0)) (PreH22 : (n = ((@Zlength Z) (original)))) (PreH23 : (1 <= n)) (PreH24 : (n <= 2000)) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH26 : (0 <= finished_i)) (PreH27 : (finished_i <= n)) (PreH28 : (0 <= mx)) (PreH29 : (mx <= 1000000000)) (PreH30 : (CopyMaxState original copied finished_i mx )) (PreH31 : (retval <> 0)) (PreH32 : (original = input_values)) (PreH33 : (n = ((@Zlength Z) (original)))) (PreH34 : (1 <= n)) (PreH35 : (n <= 2000)) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  TT && emp 
&&
(FnPtrSpec.cmp_int.default))
|--
(  “ (LcmPrefixState copied n mx_2 mx_2 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  emp
&&
(FnPtrSpec.cmp_int.default))
).

Definition solver_entail_wit_7_split_goal_1 :=
forall (input_values: (@list Z)) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z)  (PreH1 : (Permutation copied sorted )) (PreH2 : (((@Zlength Z) (sorted)) = n)) (PreH3 : (all = mx_2)) (PreH4 : (i >= n)) (PreH5 : (a_2 <> 0)) (PreH6 : (n = ((@Zlength Z) (original)))) (PreH7 : (((@Zlength Z) (copied)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH12 : (1 <= mx_2)) (PreH13 : (mx_2 <= 1000000000)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (1 <= all)) (PreH17 : (all <= (mx_2 + 1 ))) (PreH18 : (CopyMaxState original copied n mx_2 )) (PreH19 : (LcmPrefixState copied i mx_2 all )) (PreH20 : (finished_i >= n)) (PreH21 : (a <> 0)) (PreH22 : (n = ((@Zlength Z) (original)))) (PreH23 : (1 <= n)) (PreH24 : (n <= 2000)) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH26 : (0 <= finished_i)) (PreH27 : (finished_i <= n)) (PreH28 : (0 <= mx)) (PreH29 : (mx <= 1000000000)) (PreH30 : (CopyMaxState original copied finished_i mx )) (PreH31 : (retval <> 0)) (PreH32 : (original = input_values)) (PreH33 : (n = ((@Zlength Z) (original)))) (PreH34 : (1 <= n)) (PreH35 : (n <= 2000)) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  (LcmPrefixState copied n mx_2 mx_2 )
.

Definition solver_entail_wit_7_split_goal_2 :=
forall (input_values: (@list Z)) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z)  (PreH1 : (Permutation copied sorted )) (PreH2 : (((@Zlength Z) (sorted)) = n)) (PreH3 : (all = mx_2)) (PreH4 : (i >= n)) (PreH5 : (a_2 <> 0)) (PreH6 : (n = ((@Zlength Z) (original)))) (PreH7 : (((@Zlength Z) (copied)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH12 : (1 <= mx_2)) (PreH13 : (mx_2 <= 1000000000)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (1 <= all)) (PreH17 : (all <= (mx_2 + 1 ))) (PreH18 : (CopyMaxState original copied n mx_2 )) (PreH19 : (LcmPrefixState copied i mx_2 all )) (PreH20 : (finished_i >= n)) (PreH21 : (a <> 0)) (PreH22 : (n = ((@Zlength Z) (original)))) (PreH23 : (1 <= n)) (PreH24 : (n <= 2000)) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH26 : (0 <= finished_i)) (PreH27 : (finished_i <= n)) (PreH28 : (0 <= mx)) (PreH29 : (mx <= 1000000000)) (PreH30 : (CopyMaxState original copied finished_i mx )) (PreH31 : (retval <> 0)) (PreH32 : (original = input_values)) (PreH33 : (n = ((@Zlength Z) (original)))) (PreH34 : (1 <= n)) (PreH35 : (n <= 2000)) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))
.

Definition solver_entail_wit_8 :=
(
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z)  (PreH1 : (a_2 <> 0)) (PreH2 : (n = ((@Zlength Z) (original)))) (PreH3 : (((@Zlength Z) (copied)) = n)) (PreH4 : (((@Zlength Z) (sorted)) = n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000)) (PreH7 : (1 <= all)) (PreH8 : (all <= 1000000000)) (PreH9 : (all = all)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH12 : (CopyMaxState original copied n all )) (PreH13 : (LcmPrefixState copied n all all )) (PreH14 : (Permutation copied sorted )) (PreH15 : (Permutation copied sorted )) (PreH16 : (((@Zlength Z) (sorted)) = n)) (PreH17 : (all = mx_2)) (PreH18 : (i >= n)) (PreH19 : (a_2 <> 0)) (PreH20 : (n = ((@Zlength Z) (original)))) (PreH21 : (((@Zlength Z) (copied)) = n)) (PreH22 : (1 <= n)) (PreH23 : (n <= 2000)) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH26 : (1 <= mx_2)) (PreH27 : (mx_2 <= 1000000000)) (PreH28 : (0 <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= all)) (PreH31 : (all <= (mx_2 + 1 ))) (PreH32 : (CopyMaxState original copied n mx_2 )) (PreH33 : (LcmPrefixState copied i mx_2 all )) (PreH34 : (finished_i >= n)) (PreH35 : (a <> 0)) (PreH36 : (n = ((@Zlength Z) (original)))) (PreH37 : (1 <= n)) (PreH38 : (n <= 2000)) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH40 : (0 <= finished_i)) (PreH41 : (finished_i <= n)) (PreH42 : (0 <= mx)) (PreH43 : (mx <= 1000000000)) (PreH44 : (CopyMaxState original copied finished_i mx )) (PreH45 : (retval <> 0)) (PreH46 : (original = input_values)) (PreH47 : (n = ((@Zlength Z) (original)))) (PreH48 : (1 <= n)) (PreH49 : (n <= 2000)) (PreH50 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  (IntArray.full input n original )
  **  (IntArray.full a_2 n sorted )
&&
(FnPtrSpec.cmp_int.default))
|--
(  “ (a_2 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= all) ”
  &&  “ (all <= 1000000000) ”
  &&  “ (all = all) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= 31624) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (((1 - 1 ) * (1 - 1 ) ) <= all) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n all ) ”
  &&  “ (LcmPrefixState copied n all all ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (DivisorBestState original all 1 0 0 ) ”
  &&  “ (a_2 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= all) ”
  &&  “ (all <= 1000000000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n all ) ”
  &&  “ (LcmPrefixState copied n all all ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (all = mx_2) ”
  &&  “ (i >= n) ”
  &&  “ (a_2 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000))) ”
  &&  “ (1 <= mx_2) ”
  &&  “ (mx_2 <= 1000000000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= all) ”
  &&  “ (all <= (mx_2 + 1 )) ”
  &&  “ (CopyMaxState original copied n mx_2 ) ”
  &&  “ (LcmPrefixState copied i mx_2 all ) ”
  &&  “ (finished_i >= n) ”
  &&  “ (a <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ (0 <= finished_i) ”
  &&  “ (finished_i <= n) ”
  &&  “ (0 <= mx) ”
  &&  “ (mx <= 1000000000) ”
  &&  “ (CopyMaxState original copied finished_i mx ) ”
  &&  “ (retval <> 0) ”
  &&  “ (original = input_values) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  (IntArray.full input n original )
  **  (IntArray.full a_2 n sorted )
&&
(FnPtrSpec.cmp_int.default))
) \/
(
forall (input_values: (@list Z)) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z)  (PreH1 : (a_2 <> 0)) (PreH2 : (n = ((@Zlength Z) (original)))) (PreH3 : (((@Zlength Z) (copied)) = n)) (PreH4 : (((@Zlength Z) (sorted)) = n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000)) (PreH7 : (1 <= all)) (PreH8 : (all <= 1000000000)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH11 : (CopyMaxState original copied n all )) (PreH12 : (LcmPrefixState copied n all all )) (PreH13 : (Permutation copied sorted )) (PreH14 : (Permutation copied sorted )) (PreH15 : (((@Zlength Z) (sorted)) = n)) (PreH16 : (all = mx_2)) (PreH17 : (i >= n)) (PreH18 : (a_2 <> 0)) (PreH19 : (n = ((@Zlength Z) (original)))) (PreH20 : (((@Zlength Z) (copied)) = n)) (PreH21 : (1 <= n)) (PreH22 : (n <= 2000)) (PreH23 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH25 : (1 <= mx_2)) (PreH26 : (mx_2 <= 1000000000)) (PreH27 : (0 <= i)) (PreH28 : (i <= n)) (PreH29 : (1 <= all)) (PreH30 : (all <= (mx_2 + 1 ))) (PreH31 : (CopyMaxState original copied n mx_2 )) (PreH32 : (LcmPrefixState copied i mx_2 all )) (PreH33 : (finished_i >= n)) (PreH34 : (a <> 0)) (PreH35 : (n = ((@Zlength Z) (original)))) (PreH36 : (1 <= n)) (PreH37 : (n <= 2000)) (PreH38 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH39 : (0 <= finished_i)) (PreH40 : (finished_i <= n)) (PreH41 : (0 <= mx)) (PreH42 : (mx <= 1000000000)) (PreH43 : (CopyMaxState original copied finished_i mx )) (PreH44 : (retval <> 0)) (PreH45 : (original = input_values)) (PreH46 : (n = ((@Zlength Z) (original)))) (PreH47 : (1 <= n)) (PreH48 : (n <= 2000)) (PreH49 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  TT && emp 
&&
(FnPtrSpec.cmp_int.default))
|--
(  “ (DivisorBestState input_values mx_2 1 0 0 ) ”
  &&  emp
&&
(FnPtrSpec.cmp_int.default))
).

Definition solver_entail_wit_8_split_goal_1 :=
forall (input_values: (@list Z)) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z)  (PreH1 : (a_2 <> 0)) (PreH2 : (n = ((@Zlength Z) (original)))) (PreH3 : (((@Zlength Z) (copied)) = n)) (PreH4 : (((@Zlength Z) (sorted)) = n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000)) (PreH7 : (1 <= all)) (PreH8 : (all <= 1000000000)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH11 : (CopyMaxState original copied n all )) (PreH12 : (LcmPrefixState copied n all all )) (PreH13 : (Permutation copied sorted )) (PreH14 : (Permutation copied sorted )) (PreH15 : (((@Zlength Z) (sorted)) = n)) (PreH16 : (all = mx_2)) (PreH17 : (i >= n)) (PreH18 : (a_2 <> 0)) (PreH19 : (n = ((@Zlength Z) (original)))) (PreH20 : (((@Zlength Z) (copied)) = n)) (PreH21 : (1 <= n)) (PreH22 : (n <= 2000)) (PreH23 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH25 : (1 <= mx_2)) (PreH26 : (mx_2 <= 1000000000)) (PreH27 : (0 <= i)) (PreH28 : (i <= n)) (PreH29 : (1 <= all)) (PreH30 : (all <= (mx_2 + 1 ))) (PreH31 : (CopyMaxState original copied n mx_2 )) (PreH32 : (LcmPrefixState copied i mx_2 all )) (PreH33 : (finished_i >= n)) (PreH34 : (a <> 0)) (PreH35 : (n = ((@Zlength Z) (original)))) (PreH36 : (1 <= n)) (PreH37 : (n <= 2000)) (PreH38 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH39 : (0 <= finished_i)) (PreH40 : (finished_i <= n)) (PreH41 : (0 <= mx)) (PreH42 : (mx <= 1000000000)) (PreH43 : (CopyMaxState original copied finished_i mx )) (PreH44 : (retval <> 0)) (PreH45 : (original = input_values)) (PreH46 : (n = ((@Zlength Z) (original)))) (PreH47 : (1 <= n)) (PreH48 : (n <= 2000)) (PreH49 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  (DivisorBestState input_values mx_2 1 0 0 )
.

Definition solver_entail_wit_9 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z)  (PreH1 : ((mx_3 % ( q ) ) = 0)) (PreH2 : ((q * q ) <= mx_3)) (PreH3 : (a_3 <> 0)) (PreH4 : (n = ((@Zlength Z) (original)))) (PreH5 : (((@Zlength Z) (copied)) = n)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 2000)) (PreH9 : (1 <= mx_3)) (PreH10 : (mx_3 <= 1000000000)) (PreH11 : (all_2 = mx_3)) (PreH12 : (1 <= q)) (PreH13 : (q <= 31624)) (PreH14 : (0 <= ans)) (PreH15 : (ans <= n)) (PreH16 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH19 : (CopyMaxState original copied n mx_3 )) (PreH20 : (LcmPrefixState copied n mx_3 all_2 )) (PreH21 : (Permutation copied sorted )) (PreH22 : (DivisorBestState original mx_3 q 0 ans )) (PreH23 : (a_2 <> 0)) (PreH24 : (n = ((@Zlength Z) (original)))) (PreH25 : (((@Zlength Z) (copied)) = n)) (PreH26 : (((@Zlength Z) (sorted)) = n)) (PreH27 : (1 <= n)) (PreH28 : (n <= 2000)) (PreH29 : (1 <= all)) (PreH30 : (all <= 1000000000)) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH33 : (CopyMaxState original copied n all )) (PreH34 : (LcmPrefixState copied n all all )) (PreH35 : (Permutation copied sorted )) (PreH36 : (Permutation copied sorted )) (PreH37 : (((@Zlength Z) (sorted)) = n)) (PreH38 : (all = mx_2)) (PreH39 : (i >= n)) (PreH40 : (a_2 <> 0)) (PreH41 : (n = ((@Zlength Z) (original)))) (PreH42 : (((@Zlength Z) (copied)) = n)) (PreH43 : (1 <= n)) (PreH44 : (n <= 2000)) (PreH45 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH46 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH47 : (1 <= mx_2)) (PreH48 : (mx_2 <= 1000000000)) (PreH49 : (0 <= i)) (PreH50 : (i <= n)) (PreH51 : (1 <= all)) (PreH52 : (all <= (mx_2 + 1 ))) (PreH53 : (CopyMaxState original copied n mx_2 )) (PreH54 : (LcmPrefixState copied i mx_2 all )) (PreH55 : (finished_i >= n)) (PreH56 : (a <> 0)) (PreH57 : (n = ((@Zlength Z) (original)))) (PreH58 : (1 <= n)) (PreH59 : (n <= 2000)) (PreH60 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH61 : (0 <= finished_i)) (PreH62 : (finished_i <= n)) (PreH63 : (0 <= mx)) (PreH64 : (mx <= 1000000000)) (PreH65 : (CopyMaxState original copied finished_i mx )) (PreH66 : (retval <> 0)) (PreH67 : (original = input_values)) (PreH68 : (n = ((@Zlength Z) (original)))) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q) (((@cons Z) ((mx_3 ÷ q )) ((@nil Z))))) )
  **  (IntArray.full input n original )
  **  (IntArray.full a_3 n sorted )
&&
(FnPtrSpec.cmp_int.default))
|--
(  “ (a_3 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= mx_3) ”
  &&  “ (mx_3 <= 1000000000) ”
  &&  “ (all_2 = mx_3) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 31623) ”
  &&  “ ((q * q ) <= mx_3) ”
  &&  “ ((mx_3 % ( q ) ) = 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 2) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n mx_3 ) ”
  &&  “ (LcmPrefixState copied n mx_3 all_2 ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (DivisorBestState original mx_3 q 0 ans ) ”
  &&  “ ((mx_3 % ( q ) ) = 0) ”
  &&  “ ((q * q ) <= mx_3) ”
  &&  “ (a_3 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= mx_3) ”
  &&  “ (mx_3 <= 1000000000) ”
  &&  “ (all_2 = mx_3) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 31624) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= n) ”
  &&  “ (((q - 1 ) * (q - 1 ) ) <= mx_3) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n mx_3 ) ”
  &&  “ (LcmPrefixState copied n mx_3 all_2 ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (DivisorBestState original mx_3 q 0 ans ) ”
  &&  “ (a_2 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= all) ”
  &&  “ (all <= 1000000000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n all ) ”
  &&  “ (LcmPrefixState copied n all all ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (all = mx_2) ”
  &&  “ (i >= n) ”
  &&  “ (a_2 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000))) ”
  &&  “ (1 <= mx_2) ”
  &&  “ (mx_2 <= 1000000000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= all) ”
  &&  “ (all <= (mx_2 + 1 )) ”
  &&  “ (CopyMaxState original copied n mx_2 ) ”
  &&  “ (LcmPrefixState copied i mx_2 all ) ”
  &&  “ (finished_i >= n) ”
  &&  “ (a <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ (0 <= finished_i) ”
  &&  “ (finished_i <= n) ”
  &&  “ (0 <= mx) ”
  &&  “ (mx <= 1000000000) ”
  &&  “ (CopyMaxState original copied finished_i mx ) ”
  &&  “ (retval <> 0) ”
  &&  “ (original = input_values) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  (IntArray.full input n original )
  **  (IntArray.full a_3 n sorted )
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q) (((@cons Z) ((mx_3 ÷ q )) ((@nil Z))))) )
&&
(FnPtrSpec.cmp_int.default))
.

Definition solver_entail_wit_10 :=
(
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z)  (PreH1 : (z < 2)) (PreH2 : (a_4 <> 0)) (PreH3 : (n = ((@Zlength Z) (original)))) (PreH4 : (((@Zlength Z) (copied)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (1 <= mx_4)) (PreH9 : (mx_4 <= 1000000000)) (PreH10 : (all_3 = mx_4)) (PreH11 : (1 <= q_2)) (PreH12 : (q_2 <= 31623)) (PreH13 : ((q_2 * q_2 ) <= mx_4)) (PreH14 : ((mx_4 % ( q_2 ) ) = 0)) (PreH15 : (0 <= z)) (PreH16 : (z <= 2)) (PreH17 : (0 <= ans_2)) (PreH18 : (ans_2 <= n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH21 : (CopyMaxState original copied n mx_4 )) (PreH22 : (LcmPrefixState copied n mx_4 all_3 )) (PreH23 : (Permutation copied sorted )) (PreH24 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH25 : ((mx_3 % ( q ) ) = 0)) (PreH26 : ((q * q ) <= mx_3)) (PreH27 : (a_3 <> 0)) (PreH28 : (n = ((@Zlength Z) (original)))) (PreH29 : (((@Zlength Z) (copied)) = n)) (PreH30 : (((@Zlength Z) (sorted)) = n)) (PreH31 : (1 <= n)) (PreH32 : (n <= 2000)) (PreH33 : (1 <= mx_3)) (PreH34 : (mx_3 <= 1000000000)) (PreH35 : (all_2 = mx_3)) (PreH36 : (1 <= q)) (PreH37 : (q <= 31624)) (PreH38 : (0 <= ans)) (PreH39 : (ans <= n)) (PreH40 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH41 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH42 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH43 : (CopyMaxState original copied n mx_3 )) (PreH44 : (LcmPrefixState copied n mx_3 all_2 )) (PreH45 : (Permutation copied sorted )) (PreH46 : (DivisorBestState original mx_3 q 0 ans )) (PreH47 : (a_2 <> 0)) (PreH48 : (n = ((@Zlength Z) (original)))) (PreH49 : (((@Zlength Z) (copied)) = n)) (PreH50 : (((@Zlength Z) (sorted)) = n)) (PreH51 : (1 <= n)) (PreH52 : (n <= 2000)) (PreH53 : (1 <= all)) (PreH54 : (all <= 1000000000)) (PreH55 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH56 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH57 : (CopyMaxState original copied n all )) (PreH58 : (LcmPrefixState copied n all all )) (PreH59 : (Permutation copied sorted )) (PreH60 : (Permutation copied sorted )) (PreH61 : (((@Zlength Z) (sorted)) = n)) (PreH62 : (all = mx_2)) (PreH63 : (i >= n)) (PreH64 : (a_2 <> 0)) (PreH65 : (n = ((@Zlength Z) (original)))) (PreH66 : (((@Zlength Z) (copied)) = n)) (PreH67 : (1 <= n)) (PreH68 : (n <= 2000)) (PreH69 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH70 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH71 : (1 <= mx_2)) (PreH72 : (mx_2 <= 1000000000)) (PreH73 : (0 <= i)) (PreH74 : (i <= n)) (PreH75 : (1 <= all)) (PreH76 : (all <= (mx_2 + 1 ))) (PreH77 : (CopyMaxState original copied n mx_2 )) (PreH78 : (LcmPrefixState copied i mx_2 all )) (PreH79 : (finished_i >= n)) (PreH80 : (a <> 0)) (PreH81 : (n = ((@Zlength Z) (original)))) (PreH82 : (1 <= n)) (PreH83 : (n <= 2000)) (PreH84 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH85 : (0 <= finished_i)) (PreH86 : (finished_i <= n)) (PreH87 : (0 <= mx)) (PreH88 : (mx <= 1000000000)) (PreH89 : (CopyMaxState original copied finished_i mx )) (PreH90 : (retval <> 0)) (PreH91 : (original = input_values)) (PreH92 : (n = ((@Zlength Z) (original)))) (PreH93 : (1 <= n)) (PreH94 : (n <= 2000)) (PreH95 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q_2) (((@cons Z) ((mx_4 ÷ q_2 )) ((@nil Z))))) )
  **  (IntArray.full input n original )
  **  (IntArray.full a_4 n sorted )
&&
(FnPtrSpec.cmp_int.default))
|--
(  “ (a_4 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= mx_4) ”
  &&  “ (mx_4 <= 1000000000) ”
  &&  “ (all_3 = mx_4) ”
  &&  “ (1 <= q_2) ”
  &&  “ (q_2 <= 31623) ”
  &&  “ ((q_2 * q_2 ) <= mx_4) ”
  &&  “ ((mx_4 % ( q_2 ) ) = 0) ”
  &&  “ (0 <= z) ”
  &&  “ (z < 2) ”
  &&  “ ((Znth z ((@cons Z) (q_2) (((@cons Z) ((mx_4 ÷ q_2 )) ((@nil Z))))) 0) = (Znth z ((@cons Z) (q_2) (((@cons Z) ((mx_4 ÷ q_2 )) ((@nil Z))))) 0)) ”
  &&  “ (1 <= (Znth z ((@cons Z) (q_2) (((@cons Z) ((mx_4 ÷ q_2 )) ((@nil Z))))) 0)) ”
  &&  “ ((Znth z ((@cons Z) (q_2) (((@cons Z) ((mx_4 ÷ q_2 )) ((@nil Z))))) 0) <= mx_4) ”
  &&  “ (0 <= ans_2) ”
  &&  “ (ans_2 <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 1) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= ((Znth z ((@cons Z) (q_2) (((@cons Z) ((mx_4 ÷ q_2 )) ((@nil Z))))) 0) + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n mx_4 ) ”
  &&  “ (LcmPrefixState copied n mx_4 all_3 ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (DivisorBestState original mx_4 q_2 z ans_2 ) ”
  &&  “ (DivisorScanState sorted (Znth z ((@cons Z) (q_2) (((@cons Z) ((mx_4 ÷ q_2 )) ((@nil Z))))) 0) 0 0 0 1 ) ”
  &&  “ (z < 2) ”
  &&  “ (a_4 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= mx_4) ”
  &&  “ (mx_4 <= 1000000000) ”
  &&  “ (all_3 = mx_4) ”
  &&  “ (1 <= q_2) ”
  &&  “ (q_2 <= 31623) ”
  &&  “ ((q_2 * q_2 ) <= mx_4) ”
  &&  “ ((mx_4 % ( q_2 ) ) = 0) ”
  &&  “ (0 <= z) ”
  &&  “ (z <= 2) ”
  &&  “ (0 <= ans_2) ”
  &&  “ (ans_2 <= n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n mx_4 ) ”
  &&  “ (LcmPrefixState copied n mx_4 all_3 ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (DivisorBestState original mx_4 q_2 z ans_2 ) ”
  &&  “ ((mx_3 % ( q ) ) = 0) ”
  &&  “ ((q * q ) <= mx_3) ”
  &&  “ (a_3 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= mx_3) ”
  &&  “ (mx_3 <= 1000000000) ”
  &&  “ (all_2 = mx_3) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 31624) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= n) ”
  &&  “ (((q - 1 ) * (q - 1 ) ) <= mx_3) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n mx_3 ) ”
  &&  “ (LcmPrefixState copied n mx_3 all_2 ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (DivisorBestState original mx_3 q 0 ans ) ”
  &&  “ (a_2 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= all) ”
  &&  “ (all <= 1000000000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n all ) ”
  &&  “ (LcmPrefixState copied n all all ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (all = mx_2) ”
  &&  “ (i >= n) ”
  &&  “ (a_2 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000))) ”
  &&  “ (1 <= mx_2) ”
  &&  “ (mx_2 <= 1000000000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= all) ”
  &&  “ (all <= (mx_2 + 1 )) ”
  &&  “ (CopyMaxState original copied n mx_2 ) ”
  &&  “ (LcmPrefixState copied i mx_2 all ) ”
  &&  “ (finished_i >= n) ”
  &&  “ (a <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ (0 <= finished_i) ”
  &&  “ (finished_i <= n) ”
  &&  “ (0 <= mx) ”
  &&  “ (mx <= 1000000000) ”
  &&  “ (CopyMaxState original copied finished_i mx ) ”
  &&  “ (retval <> 0) ”
  &&  “ (original = input_values) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  (IntArray.full input n original )
  **  (IntArray.full a_4 n sorted )
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q_2) (((@cons Z) ((mx_4 ÷ q_2 )) ((@nil Z))))) )
&&
(FnPtrSpec.cmp_int.default))
) \/
(
forall (input_values: (@list Z)) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z)  (PreH1 : (z < 2)) (PreH2 : (a_4 <> 0)) (PreH3 : (n = ((@Zlength Z) (original)))) (PreH4 : (((@Zlength Z) (copied)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (1 <= mx_4)) (PreH9 : (mx_4 <= 1000000000)) (PreH10 : (all_3 = mx_4)) (PreH11 : (1 <= q_2)) (PreH12 : (q_2 <= 31623)) (PreH13 : ((q_2 * q_2 ) <= mx_4)) (PreH14 : ((mx_4 % ( q_2 ) ) = 0)) (PreH15 : (0 <= z)) (PreH16 : (z <= 2)) (PreH17 : (0 <= ans_2)) (PreH18 : (ans_2 <= n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH21 : (CopyMaxState original copied n mx_4 )) (PreH22 : (LcmPrefixState copied n mx_4 all_3 )) (PreH23 : (Permutation copied sorted )) (PreH24 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH25 : ((mx_3 % ( q ) ) = 0)) (PreH26 : ((q * q ) <= mx_3)) (PreH27 : (a_3 <> 0)) (PreH28 : (n = ((@Zlength Z) (original)))) (PreH29 : (((@Zlength Z) (copied)) = n)) (PreH30 : (((@Zlength Z) (sorted)) = n)) (PreH31 : (1 <= n)) (PreH32 : (n <= 2000)) (PreH33 : (1 <= mx_3)) (PreH34 : (mx_3 <= 1000000000)) (PreH35 : (all_2 = mx_3)) (PreH36 : (1 <= q)) (PreH37 : (q <= 31624)) (PreH38 : (0 <= ans)) (PreH39 : (ans <= n)) (PreH40 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH41 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH42 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH43 : (CopyMaxState original copied n mx_3 )) (PreH44 : (LcmPrefixState copied n mx_3 all_2 )) (PreH45 : (Permutation copied sorted )) (PreH46 : (DivisorBestState original mx_3 q 0 ans )) (PreH47 : (a_2 <> 0)) (PreH48 : (n = ((@Zlength Z) (original)))) (PreH49 : (((@Zlength Z) (copied)) = n)) (PreH50 : (((@Zlength Z) (sorted)) = n)) (PreH51 : (1 <= n)) (PreH52 : (n <= 2000)) (PreH53 : (1 <= all)) (PreH54 : (all <= 1000000000)) (PreH55 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH56 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH57 : (CopyMaxState original copied n all )) (PreH58 : (LcmPrefixState copied n all all )) (PreH59 : (Permutation copied sorted )) (PreH60 : (Permutation copied sorted )) (PreH61 : (((@Zlength Z) (sorted)) = n)) (PreH62 : (all = mx_2)) (PreH63 : (i >= n)) (PreH64 : (a_2 <> 0)) (PreH65 : (n = ((@Zlength Z) (original)))) (PreH66 : (((@Zlength Z) (copied)) = n)) (PreH67 : (1 <= n)) (PreH68 : (n <= 2000)) (PreH69 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH70 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH71 : (1 <= mx_2)) (PreH72 : (mx_2 <= 1000000000)) (PreH73 : (0 <= i)) (PreH74 : (i <= n)) (PreH75 : (1 <= all)) (PreH76 : (all <= (mx_2 + 1 ))) (PreH77 : (CopyMaxState original copied n mx_2 )) (PreH78 : (LcmPrefixState copied i mx_2 all )) (PreH79 : (finished_i >= n)) (PreH80 : (a <> 0)) (PreH81 : (n = ((@Zlength Z) (original)))) (PreH82 : (1 <= n)) (PreH83 : (n <= 2000)) (PreH84 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH85 : (0 <= finished_i)) (PreH86 : (finished_i <= n)) (PreH87 : (0 <= mx)) (PreH88 : (mx <= 1000000000)) (PreH89 : (CopyMaxState original copied finished_i mx )) (PreH90 : (retval <> 0)) (PreH91 : (original = input_values)) (PreH92 : (n = ((@Zlength Z) (original)))) (PreH93 : (1 <= n)) (PreH94 : (n <= 2000)) (PreH95 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  TT && emp 
&&
(FnPtrSpec.cmp_int.default))
|--
(  “ (DivisorScanState sorted (Znth z ((@cons Z) (q_2) (((@cons Z) ((mx_4 ÷ q_2 )) ((@nil Z))))) 0) 0 0 0 1 ) ”
  &&  “ (1 <= ((Znth z ((@cons Z) (q_2) (((@cons Z) ((mx_4 ÷ q_2 )) ((@nil Z))))) 0) + 1 )) ”
  &&  “ ((Znth z ((@cons Z) (q_2) (((@cons Z) ((mx_4 ÷ q_2 )) ((@nil Z))))) 0) <= mx_4) ”
  &&  “ (1 <= (Znth z ((@cons Z) (q_2) (((@cons Z) ((mx_4 ÷ q_2 )) ((@nil Z))))) 0)) ”
  &&  emp
&&
(FnPtrSpec.cmp_int.default))
).

Definition solver_entail_wit_10_split_goal_1 :=
forall (input_values: (@list Z)) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z)  (PreH1 : (z < 2)) (PreH2 : (a_4 <> 0)) (PreH3 : (n = ((@Zlength Z) (original)))) (PreH4 : (((@Zlength Z) (copied)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (1 <= mx_4)) (PreH9 : (mx_4 <= 1000000000)) (PreH10 : (all_3 = mx_4)) (PreH11 : (1 <= q_2)) (PreH12 : (q_2 <= 31623)) (PreH13 : ((q_2 * q_2 ) <= mx_4)) (PreH14 : ((mx_4 % ( q_2 ) ) = 0)) (PreH15 : (0 <= z)) (PreH16 : (z <= 2)) (PreH17 : (0 <= ans_2)) (PreH18 : (ans_2 <= n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH21 : (CopyMaxState original copied n mx_4 )) (PreH22 : (LcmPrefixState copied n mx_4 all_3 )) (PreH23 : (Permutation copied sorted )) (PreH24 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH25 : ((mx_3 % ( q ) ) = 0)) (PreH26 : ((q * q ) <= mx_3)) (PreH27 : (a_3 <> 0)) (PreH28 : (n = ((@Zlength Z) (original)))) (PreH29 : (((@Zlength Z) (copied)) = n)) (PreH30 : (((@Zlength Z) (sorted)) = n)) (PreH31 : (1 <= n)) (PreH32 : (n <= 2000)) (PreH33 : (1 <= mx_3)) (PreH34 : (mx_3 <= 1000000000)) (PreH35 : (all_2 = mx_3)) (PreH36 : (1 <= q)) (PreH37 : (q <= 31624)) (PreH38 : (0 <= ans)) (PreH39 : (ans <= n)) (PreH40 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH41 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH42 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH43 : (CopyMaxState original copied n mx_3 )) (PreH44 : (LcmPrefixState copied n mx_3 all_2 )) (PreH45 : (Permutation copied sorted )) (PreH46 : (DivisorBestState original mx_3 q 0 ans )) (PreH47 : (a_2 <> 0)) (PreH48 : (n = ((@Zlength Z) (original)))) (PreH49 : (((@Zlength Z) (copied)) = n)) (PreH50 : (((@Zlength Z) (sorted)) = n)) (PreH51 : (1 <= n)) (PreH52 : (n <= 2000)) (PreH53 : (1 <= all)) (PreH54 : (all <= 1000000000)) (PreH55 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH56 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH57 : (CopyMaxState original copied n all )) (PreH58 : (LcmPrefixState copied n all all )) (PreH59 : (Permutation copied sorted )) (PreH60 : (Permutation copied sorted )) (PreH61 : (((@Zlength Z) (sorted)) = n)) (PreH62 : (all = mx_2)) (PreH63 : (i >= n)) (PreH64 : (a_2 <> 0)) (PreH65 : (n = ((@Zlength Z) (original)))) (PreH66 : (((@Zlength Z) (copied)) = n)) (PreH67 : (1 <= n)) (PreH68 : (n <= 2000)) (PreH69 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH70 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH71 : (1 <= mx_2)) (PreH72 : (mx_2 <= 1000000000)) (PreH73 : (0 <= i)) (PreH74 : (i <= n)) (PreH75 : (1 <= all)) (PreH76 : (all <= (mx_2 + 1 ))) (PreH77 : (CopyMaxState original copied n mx_2 )) (PreH78 : (LcmPrefixState copied i mx_2 all )) (PreH79 : (finished_i >= n)) (PreH80 : (a <> 0)) (PreH81 : (n = ((@Zlength Z) (original)))) (PreH82 : (1 <= n)) (PreH83 : (n <= 2000)) (PreH84 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH85 : (0 <= finished_i)) (PreH86 : (finished_i <= n)) (PreH87 : (0 <= mx)) (PreH88 : (mx <= 1000000000)) (PreH89 : (CopyMaxState original copied finished_i mx )) (PreH90 : (retval <> 0)) (PreH91 : (original = input_values)) (PreH92 : (n = ((@Zlength Z) (original)))) (PreH93 : (1 <= n)) (PreH94 : (n <= 2000)) (PreH95 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  (DivisorScanState sorted (Znth z ((@cons Z) (q_2) (((@cons Z) ((mx_4 ÷ q_2 )) ((@nil Z))))) 0) 0 0 0 1 )
.

Definition solver_entail_wit_10_split_goal_2 :=
forall (input_values: (@list Z)) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z)  (PreH1 : (z < 2)) (PreH2 : (a_4 <> 0)) (PreH3 : (n = ((@Zlength Z) (original)))) (PreH4 : (((@Zlength Z) (copied)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (1 <= mx_4)) (PreH9 : (mx_4 <= 1000000000)) (PreH10 : (all_3 = mx_4)) (PreH11 : (1 <= q_2)) (PreH12 : (q_2 <= 31623)) (PreH13 : ((q_2 * q_2 ) <= mx_4)) (PreH14 : ((mx_4 % ( q_2 ) ) = 0)) (PreH15 : (0 <= z)) (PreH16 : (z <= 2)) (PreH17 : (0 <= ans_2)) (PreH18 : (ans_2 <= n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH21 : (CopyMaxState original copied n mx_4 )) (PreH22 : (LcmPrefixState copied n mx_4 all_3 )) (PreH23 : (Permutation copied sorted )) (PreH24 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH25 : ((mx_3 % ( q ) ) = 0)) (PreH26 : ((q * q ) <= mx_3)) (PreH27 : (a_3 <> 0)) (PreH28 : (n = ((@Zlength Z) (original)))) (PreH29 : (((@Zlength Z) (copied)) = n)) (PreH30 : (((@Zlength Z) (sorted)) = n)) (PreH31 : (1 <= n)) (PreH32 : (n <= 2000)) (PreH33 : (1 <= mx_3)) (PreH34 : (mx_3 <= 1000000000)) (PreH35 : (all_2 = mx_3)) (PreH36 : (1 <= q)) (PreH37 : (q <= 31624)) (PreH38 : (0 <= ans)) (PreH39 : (ans <= n)) (PreH40 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH41 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH42 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH43 : (CopyMaxState original copied n mx_3 )) (PreH44 : (LcmPrefixState copied n mx_3 all_2 )) (PreH45 : (Permutation copied sorted )) (PreH46 : (DivisorBestState original mx_3 q 0 ans )) (PreH47 : (a_2 <> 0)) (PreH48 : (n = ((@Zlength Z) (original)))) (PreH49 : (((@Zlength Z) (copied)) = n)) (PreH50 : (((@Zlength Z) (sorted)) = n)) (PreH51 : (1 <= n)) (PreH52 : (n <= 2000)) (PreH53 : (1 <= all)) (PreH54 : (all <= 1000000000)) (PreH55 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH56 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH57 : (CopyMaxState original copied n all )) (PreH58 : (LcmPrefixState copied n all all )) (PreH59 : (Permutation copied sorted )) (PreH60 : (Permutation copied sorted )) (PreH61 : (((@Zlength Z) (sorted)) = n)) (PreH62 : (all = mx_2)) (PreH63 : (i >= n)) (PreH64 : (a_2 <> 0)) (PreH65 : (n = ((@Zlength Z) (original)))) (PreH66 : (((@Zlength Z) (copied)) = n)) (PreH67 : (1 <= n)) (PreH68 : (n <= 2000)) (PreH69 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH70 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH71 : (1 <= mx_2)) (PreH72 : (mx_2 <= 1000000000)) (PreH73 : (0 <= i)) (PreH74 : (i <= n)) (PreH75 : (1 <= all)) (PreH76 : (all <= (mx_2 + 1 ))) (PreH77 : (CopyMaxState original copied n mx_2 )) (PreH78 : (LcmPrefixState copied i mx_2 all )) (PreH79 : (finished_i >= n)) (PreH80 : (a <> 0)) (PreH81 : (n = ((@Zlength Z) (original)))) (PreH82 : (1 <= n)) (PreH83 : (n <= 2000)) (PreH84 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH85 : (0 <= finished_i)) (PreH86 : (finished_i <= n)) (PreH87 : (0 <= mx)) (PreH88 : (mx <= 1000000000)) (PreH89 : (CopyMaxState original copied finished_i mx )) (PreH90 : (retval <> 0)) (PreH91 : (original = input_values)) (PreH92 : (n = ((@Zlength Z) (original)))) (PreH93 : (1 <= n)) (PreH94 : (n <= 2000)) (PreH95 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  (1 <= ((Znth z ((@cons Z) (q_2) (((@cons Z) ((mx_4 ÷ q_2 )) ((@nil Z))))) 0) + 1 ))
.

Definition solver_entail_wit_10_split_goal_3 :=
forall (input_values: (@list Z)) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z)  (PreH1 : (z < 2)) (PreH2 : (a_4 <> 0)) (PreH3 : (n = ((@Zlength Z) (original)))) (PreH4 : (((@Zlength Z) (copied)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (1 <= mx_4)) (PreH9 : (mx_4 <= 1000000000)) (PreH10 : (all_3 = mx_4)) (PreH11 : (1 <= q_2)) (PreH12 : (q_2 <= 31623)) (PreH13 : ((q_2 * q_2 ) <= mx_4)) (PreH14 : ((mx_4 % ( q_2 ) ) = 0)) (PreH15 : (0 <= z)) (PreH16 : (z <= 2)) (PreH17 : (0 <= ans_2)) (PreH18 : (ans_2 <= n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH21 : (CopyMaxState original copied n mx_4 )) (PreH22 : (LcmPrefixState copied n mx_4 all_3 )) (PreH23 : (Permutation copied sorted )) (PreH24 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH25 : ((mx_3 % ( q ) ) = 0)) (PreH26 : ((q * q ) <= mx_3)) (PreH27 : (a_3 <> 0)) (PreH28 : (n = ((@Zlength Z) (original)))) (PreH29 : (((@Zlength Z) (copied)) = n)) (PreH30 : (((@Zlength Z) (sorted)) = n)) (PreH31 : (1 <= n)) (PreH32 : (n <= 2000)) (PreH33 : (1 <= mx_3)) (PreH34 : (mx_3 <= 1000000000)) (PreH35 : (all_2 = mx_3)) (PreH36 : (1 <= q)) (PreH37 : (q <= 31624)) (PreH38 : (0 <= ans)) (PreH39 : (ans <= n)) (PreH40 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH41 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH42 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH43 : (CopyMaxState original copied n mx_3 )) (PreH44 : (LcmPrefixState copied n mx_3 all_2 )) (PreH45 : (Permutation copied sorted )) (PreH46 : (DivisorBestState original mx_3 q 0 ans )) (PreH47 : (a_2 <> 0)) (PreH48 : (n = ((@Zlength Z) (original)))) (PreH49 : (((@Zlength Z) (copied)) = n)) (PreH50 : (((@Zlength Z) (sorted)) = n)) (PreH51 : (1 <= n)) (PreH52 : (n <= 2000)) (PreH53 : (1 <= all)) (PreH54 : (all <= 1000000000)) (PreH55 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH56 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH57 : (CopyMaxState original copied n all )) (PreH58 : (LcmPrefixState copied n all all )) (PreH59 : (Permutation copied sorted )) (PreH60 : (Permutation copied sorted )) (PreH61 : (((@Zlength Z) (sorted)) = n)) (PreH62 : (all = mx_2)) (PreH63 : (i >= n)) (PreH64 : (a_2 <> 0)) (PreH65 : (n = ((@Zlength Z) (original)))) (PreH66 : (((@Zlength Z) (copied)) = n)) (PreH67 : (1 <= n)) (PreH68 : (n <= 2000)) (PreH69 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH70 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH71 : (1 <= mx_2)) (PreH72 : (mx_2 <= 1000000000)) (PreH73 : (0 <= i)) (PreH74 : (i <= n)) (PreH75 : (1 <= all)) (PreH76 : (all <= (mx_2 + 1 ))) (PreH77 : (CopyMaxState original copied n mx_2 )) (PreH78 : (LcmPrefixState copied i mx_2 all )) (PreH79 : (finished_i >= n)) (PreH80 : (a <> 0)) (PreH81 : (n = ((@Zlength Z) (original)))) (PreH82 : (1 <= n)) (PreH83 : (n <= 2000)) (PreH84 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH85 : (0 <= finished_i)) (PreH86 : (finished_i <= n)) (PreH87 : (0 <= mx)) (PreH88 : (mx <= 1000000000)) (PreH89 : (CopyMaxState original copied finished_i mx )) (PreH90 : (retval <> 0)) (PreH91 : (original = input_values)) (PreH92 : (n = ((@Zlength Z) (original)))) (PreH93 : (1 <= n)) (PreH94 : (n <= 2000)) (PreH95 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  ((Znth z ((@cons Z) (q_2) (((@cons Z) ((mx_4 ÷ q_2 )) ((@nil Z))))) 0) <= mx_4)
.

Definition solver_entail_wit_10_split_goal_4 :=
forall (input_values: (@list Z)) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z)  (PreH1 : (z < 2)) (PreH2 : (a_4 <> 0)) (PreH3 : (n = ((@Zlength Z) (original)))) (PreH4 : (((@Zlength Z) (copied)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (1 <= mx_4)) (PreH9 : (mx_4 <= 1000000000)) (PreH10 : (all_3 = mx_4)) (PreH11 : (1 <= q_2)) (PreH12 : (q_2 <= 31623)) (PreH13 : ((q_2 * q_2 ) <= mx_4)) (PreH14 : ((mx_4 % ( q_2 ) ) = 0)) (PreH15 : (0 <= z)) (PreH16 : (z <= 2)) (PreH17 : (0 <= ans_2)) (PreH18 : (ans_2 <= n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH21 : (CopyMaxState original copied n mx_4 )) (PreH22 : (LcmPrefixState copied n mx_4 all_3 )) (PreH23 : (Permutation copied sorted )) (PreH24 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH25 : ((mx_3 % ( q ) ) = 0)) (PreH26 : ((q * q ) <= mx_3)) (PreH27 : (a_3 <> 0)) (PreH28 : (n = ((@Zlength Z) (original)))) (PreH29 : (((@Zlength Z) (copied)) = n)) (PreH30 : (((@Zlength Z) (sorted)) = n)) (PreH31 : (1 <= n)) (PreH32 : (n <= 2000)) (PreH33 : (1 <= mx_3)) (PreH34 : (mx_3 <= 1000000000)) (PreH35 : (all_2 = mx_3)) (PreH36 : (1 <= q)) (PreH37 : (q <= 31624)) (PreH38 : (0 <= ans)) (PreH39 : (ans <= n)) (PreH40 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH41 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH42 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH43 : (CopyMaxState original copied n mx_3 )) (PreH44 : (LcmPrefixState copied n mx_3 all_2 )) (PreH45 : (Permutation copied sorted )) (PreH46 : (DivisorBestState original mx_3 q 0 ans )) (PreH47 : (a_2 <> 0)) (PreH48 : (n = ((@Zlength Z) (original)))) (PreH49 : (((@Zlength Z) (copied)) = n)) (PreH50 : (((@Zlength Z) (sorted)) = n)) (PreH51 : (1 <= n)) (PreH52 : (n <= 2000)) (PreH53 : (1 <= all)) (PreH54 : (all <= 1000000000)) (PreH55 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH56 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH57 : (CopyMaxState original copied n all )) (PreH58 : (LcmPrefixState copied n all all )) (PreH59 : (Permutation copied sorted )) (PreH60 : (Permutation copied sorted )) (PreH61 : (((@Zlength Z) (sorted)) = n)) (PreH62 : (all = mx_2)) (PreH63 : (i >= n)) (PreH64 : (a_2 <> 0)) (PreH65 : (n = ((@Zlength Z) (original)))) (PreH66 : (((@Zlength Z) (copied)) = n)) (PreH67 : (1 <= n)) (PreH68 : (n <= 2000)) (PreH69 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH70 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH71 : (1 <= mx_2)) (PreH72 : (mx_2 <= 1000000000)) (PreH73 : (0 <= i)) (PreH74 : (i <= n)) (PreH75 : (1 <= all)) (PreH76 : (all <= (mx_2 + 1 ))) (PreH77 : (CopyMaxState original copied n mx_2 )) (PreH78 : (LcmPrefixState copied i mx_2 all )) (PreH79 : (finished_i >= n)) (PreH80 : (a <> 0)) (PreH81 : (n = ((@Zlength Z) (original)))) (PreH82 : (1 <= n)) (PreH83 : (n <= 2000)) (PreH84 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH85 : (0 <= finished_i)) (PreH86 : (finished_i <= n)) (PreH87 : (0 <= mx)) (PreH88 : (mx <= 1000000000)) (PreH89 : (CopyMaxState original copied finished_i mx )) (PreH90 : (retval <> 0)) (PreH91 : (original = input_values)) (PreH92 : (n = ((@Zlength Z) (original)))) (PreH93 : (1 <= n)) (PreH94 : (n <= 2000)) (PreH95 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  (1 <= (Znth z ((@cons Z) (q_2) (((@cons Z) ((mx_4 ÷ q_2 )) ((@nil Z))))) 0))
.

Definition solver_entail_wit_11_1 :=
(
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z) (a_5: Z) (mx_5: Z) (all_4: Z) (q_3: Z) (z_2: Z) (d: Z) (ans_3: Z) (i_2: Z) (present: Z) (count: Z) (l: Z) (retval_2: Z)  (PreH1 : (1 <= retval_2)) (PreH2 : (retval_2 <= (d + 1 ))) (PreH3 : (LcmCapValue l (Znth i_2 sorted 0) d retval_2 )) (PreH4 : ((d % ( (Znth i_2 sorted 0) ) ) = 0)) (PreH5 : ((Znth i_2 sorted 0) = d)) (PreH6 : (i_2 < n)) (PreH7 : (a_5 <> 0)) (PreH8 : (n = ((@Zlength Z) (original)))) (PreH9 : (((@Zlength Z) (copied)) = n)) (PreH10 : (((@Zlength Z) (sorted)) = n)) (PreH11 : (1 <= n)) (PreH12 : (n <= 2000)) (PreH13 : (1 <= mx_5)) (PreH14 : (mx_5 <= 1000000000)) (PreH15 : (all_4 = mx_5)) (PreH16 : (1 <= q_3)) (PreH17 : (q_3 <= 31623)) (PreH18 : ((q_3 * q_3 ) <= mx_5)) (PreH19 : ((mx_5 % ( q_3 ) ) = 0)) (PreH20 : (0 <= z_2)) (PreH21 : (z_2 < 2)) (PreH22 : (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0))) (PreH23 : (1 <= d)) (PreH24 : (d <= mx_5)) (PreH25 : (0 <= ans_3)) (PreH26 : (ans_3 <= n)) (PreH27 : (0 <= i_2)) (PreH28 : (i_2 <= n)) (PreH29 : (0 <= present)) (PreH30 : (present <= 1)) (PreH31 : (0 <= count)) (PreH32 : (count <= i_2)) (PreH33 : (1 <= l)) (PreH34 : (l <= (d + 1 ))) (PreH35 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH37 : (CopyMaxState original copied n mx_5 )) (PreH38 : (LcmPrefixState copied n mx_5 all_4 )) (PreH39 : (Permutation copied sorted )) (PreH40 : (DivisorBestState original mx_5 q_3 z_2 ans_3 )) (PreH41 : (DivisorScanState sorted d i_2 present count l )) (PreH42 : (z < 2)) (PreH43 : (a_4 <> 0)) (PreH44 : (n = ((@Zlength Z) (original)))) (PreH45 : (((@Zlength Z) (copied)) = n)) (PreH46 : (((@Zlength Z) (sorted)) = n)) (PreH47 : (1 <= n)) (PreH48 : (n <= 2000)) (PreH49 : (1 <= mx_4)) (PreH50 : (mx_4 <= 1000000000)) (PreH51 : (all_3 = mx_4)) (PreH52 : (1 <= q_2)) (PreH53 : (q_2 <= 31623)) (PreH54 : ((q_2 * q_2 ) <= mx_4)) (PreH55 : ((mx_4 % ( q_2 ) ) = 0)) (PreH56 : (0 <= z)) (PreH57 : (z <= 2)) (PreH58 : (0 <= ans_2)) (PreH59 : (ans_2 <= n)) (PreH60 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH61 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH62 : (CopyMaxState original copied n mx_4 )) (PreH63 : (LcmPrefixState copied n mx_4 all_3 )) (PreH64 : (Permutation copied sorted )) (PreH65 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH66 : ((mx_3 % ( q ) ) = 0)) (PreH67 : ((q * q ) <= mx_3)) (PreH68 : (a_3 <> 0)) (PreH69 : (n = ((@Zlength Z) (original)))) (PreH70 : (((@Zlength Z) (copied)) = n)) (PreH71 : (((@Zlength Z) (sorted)) = n)) (PreH72 : (1 <= n)) (PreH73 : (n <= 2000)) (PreH74 : (1 <= mx_3)) (PreH75 : (mx_3 <= 1000000000)) (PreH76 : (all_2 = mx_3)) (PreH77 : (1 <= q)) (PreH78 : (q <= 31624)) (PreH79 : (0 <= ans)) (PreH80 : (ans <= n)) (PreH81 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH82 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH83 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH84 : (CopyMaxState original copied n mx_3 )) (PreH85 : (LcmPrefixState copied n mx_3 all_2 )) (PreH86 : (Permutation copied sorted )) (PreH87 : (DivisorBestState original mx_3 q 0 ans )) (PreH88 : (a_2 <> 0)) (PreH89 : (n = ((@Zlength Z) (original)))) (PreH90 : (((@Zlength Z) (copied)) = n)) (PreH91 : (((@Zlength Z) (sorted)) = n)) (PreH92 : (1 <= n)) (PreH93 : (n <= 2000)) (PreH94 : (1 <= all)) (PreH95 : (all <= 1000000000)) (PreH96 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH97 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH98 : (CopyMaxState original copied n all )) (PreH99 : (LcmPrefixState copied n all all )) (PreH100 : (Permutation copied sorted )) (PreH101 : (Permutation copied sorted )) (PreH102 : (((@Zlength Z) (sorted)) = n)) (PreH103 : (all = mx_2)) (PreH104 : (i >= n)) (PreH105 : (a_2 <> 0)) (PreH106 : (n = ((@Zlength Z) (original)))) (PreH107 : (((@Zlength Z) (copied)) = n)) (PreH108 : (1 <= n)) (PreH109 : (n <= 2000)) (PreH110 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH111 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH112 : (1 <= mx_2)) (PreH113 : (mx_2 <= 1000000000)) (PreH114 : (0 <= i)) (PreH115 : (i <= n)) (PreH116 : (1 <= all)) (PreH117 : (all <= (mx_2 + 1 ))) (PreH118 : (CopyMaxState original copied n mx_2 )) (PreH119 : (LcmPrefixState copied i mx_2 all )) (PreH120 : (finished_i >= n)) (PreH121 : (a <> 0)) (PreH122 : (n = ((@Zlength Z) (original)))) (PreH123 : (1 <= n)) (PreH124 : (n <= 2000)) (PreH125 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH126 : (0 <= finished_i)) (PreH127 : (finished_i <= n)) (PreH128 : (0 <= mx)) (PreH129 : (mx <= 1000000000)) (PreH130 : (CopyMaxState original copied finished_i mx )) (PreH131 : (retval <> 0)) (PreH132 : (original = input_values)) (PreH133 : (n = ((@Zlength Z) (original)))) (PreH134 : (1 <= n)) (PreH135 : (n <= 2000)) (PreH136 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  (IntArray.full a_5 n sorted )
  **  (IntArray.full input n original )
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) )
&&
(FnPtrSpec.cmp_int.default))
|--
(  “ (a_5 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= mx_5) ”
  &&  “ (mx_5 <= 1000000000) ”
  &&  “ (all_4 = mx_5) ”
  &&  “ (1 <= q_3) ”
  &&  “ (q_3 <= 31623) ”
  &&  “ ((q_3 * q_3 ) <= mx_5) ”
  &&  “ ((mx_5 % ( q_3 ) ) = 0) ”
  &&  “ (0 <= z_2) ”
  &&  “ (z_2 < 2) ”
  &&  “ (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0)) ”
  &&  “ (1 <= d) ”
  &&  “ (d <= mx_5) ”
  &&  “ (0 <= ans_3) ”
  &&  “ (ans_3 <= n) ”
  &&  “ (0 <= (i_2 + 1 )) ”
  &&  “ ((i_2 + 1 ) <= n) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 <= 1) ”
  &&  “ (0 <= (count + 1 )) ”
  &&  “ ((count + 1 ) <= (i_2 + 1 )) ”
  &&  “ (1 <= retval_2) ”
  &&  “ (retval_2 <= (d + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n mx_5 ) ”
  &&  “ (LcmPrefixState copied n mx_5 all_4 ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (DivisorBestState original mx_5 q_3 z_2 ans_3 ) ”
  &&  “ (DivisorScanState sorted d (i_2 + 1 ) 1 (count + 1 ) retval_2 ) ”
  &&  “ (z < 2) ”
  &&  “ (a_4 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= mx_4) ”
  &&  “ (mx_4 <= 1000000000) ”
  &&  “ (all_3 = mx_4) ”
  &&  “ (1 <= q_2) ”
  &&  “ (q_2 <= 31623) ”
  &&  “ ((q_2 * q_2 ) <= mx_4) ”
  &&  “ ((mx_4 % ( q_2 ) ) = 0) ”
  &&  “ (0 <= z) ”
  &&  “ (z <= 2) ”
  &&  “ (0 <= ans_2) ”
  &&  “ (ans_2 <= n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n mx_4 ) ”
  &&  “ (LcmPrefixState copied n mx_4 all_3 ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (DivisorBestState original mx_4 q_2 z ans_2 ) ”
  &&  “ ((mx_3 % ( q ) ) = 0) ”
  &&  “ ((q * q ) <= mx_3) ”
  &&  “ (a_3 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= mx_3) ”
  &&  “ (mx_3 <= 1000000000) ”
  &&  “ (all_2 = mx_3) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 31624) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= n) ”
  &&  “ (((q - 1 ) * (q - 1 ) ) <= mx_3) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n mx_3 ) ”
  &&  “ (LcmPrefixState copied n mx_3 all_2 ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (DivisorBestState original mx_3 q 0 ans ) ”
  &&  “ (a_2 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= all) ”
  &&  “ (all <= 1000000000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n all ) ”
  &&  “ (LcmPrefixState copied n all all ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (all = mx_2) ”
  &&  “ (i >= n) ”
  &&  “ (a_2 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000))) ”
  &&  “ (1 <= mx_2) ”
  &&  “ (mx_2 <= 1000000000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= all) ”
  &&  “ (all <= (mx_2 + 1 )) ”
  &&  “ (CopyMaxState original copied n mx_2 ) ”
  &&  “ (LcmPrefixState copied i mx_2 all ) ”
  &&  “ (finished_i >= n) ”
  &&  “ (a <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ (0 <= finished_i) ”
  &&  “ (finished_i <= n) ”
  &&  “ (0 <= mx) ”
  &&  “ (mx <= 1000000000) ”
  &&  “ (CopyMaxState original copied finished_i mx ) ”
  &&  “ (retval <> 0) ”
  &&  “ (original = input_values) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  (IntArray.full input n original )
  **  (IntArray.full a_5 n sorted )
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) )
&&
(FnPtrSpec.cmp_int.default))
) \/
(
forall (input_values: (@list Z)) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z) (a_5: Z) (mx_5: Z) (all_4: Z) (q_3: Z) (z_2: Z) (d: Z) (ans_3: Z) (i_2: Z) (present: Z) (count: Z) (l: Z) (retval_2: Z)  (PreH1 : (1 <= retval_2)) (PreH2 : (retval_2 <= (d + 1 ))) (PreH3 : (LcmCapValue l (Znth i_2 sorted 0) d retval_2 )) (PreH4 : ((d % ( (Znth i_2 sorted 0) ) ) = 0)) (PreH5 : ((Znth i_2 sorted 0) = d)) (PreH6 : (i_2 < n)) (PreH7 : (a_5 <> 0)) (PreH8 : (n = ((@Zlength Z) (original)))) (PreH9 : (((@Zlength Z) (copied)) = n)) (PreH10 : (((@Zlength Z) (sorted)) = n)) (PreH11 : (1 <= n)) (PreH12 : (n <= 2000)) (PreH13 : (1 <= mx_5)) (PreH14 : (mx_5 <= 1000000000)) (PreH15 : (all_4 = mx_5)) (PreH16 : (1 <= q_3)) (PreH17 : (q_3 <= 31623)) (PreH18 : ((q_3 * q_3 ) <= mx_5)) (PreH19 : ((mx_5 % ( q_3 ) ) = 0)) (PreH20 : (0 <= z_2)) (PreH21 : (z_2 < 2)) (PreH22 : (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0))) (PreH23 : (1 <= d)) (PreH24 : (d <= mx_5)) (PreH25 : (0 <= ans_3)) (PreH26 : (ans_3 <= n)) (PreH27 : (0 <= i_2)) (PreH28 : (i_2 <= n)) (PreH29 : (0 <= present)) (PreH30 : (present <= 1)) (PreH31 : (0 <= count)) (PreH32 : (count <= i_2)) (PreH33 : (1 <= l)) (PreH34 : (l <= (d + 1 ))) (PreH35 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH37 : (CopyMaxState original copied n mx_5 )) (PreH38 : (LcmPrefixState copied n mx_5 all_4 )) (PreH39 : (Permutation copied sorted )) (PreH40 : (DivisorBestState original mx_5 q_3 z_2 ans_3 )) (PreH41 : (DivisorScanState sorted d i_2 present count l )) (PreH42 : (z < 2)) (PreH43 : (a_4 <> 0)) (PreH44 : (n = ((@Zlength Z) (original)))) (PreH45 : (((@Zlength Z) (copied)) = n)) (PreH46 : (((@Zlength Z) (sorted)) = n)) (PreH47 : (1 <= n)) (PreH48 : (n <= 2000)) (PreH49 : (1 <= mx_4)) (PreH50 : (mx_4 <= 1000000000)) (PreH51 : (all_3 = mx_4)) (PreH52 : (1 <= q_2)) (PreH53 : (q_2 <= 31623)) (PreH54 : ((q_2 * q_2 ) <= mx_4)) (PreH55 : ((mx_4 % ( q_2 ) ) = 0)) (PreH56 : (0 <= z)) (PreH57 : (z <= 2)) (PreH58 : (0 <= ans_2)) (PreH59 : (ans_2 <= n)) (PreH60 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH61 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH62 : (CopyMaxState original copied n mx_4 )) (PreH63 : (LcmPrefixState copied n mx_4 all_3 )) (PreH64 : (Permutation copied sorted )) (PreH65 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH66 : ((mx_3 % ( q ) ) = 0)) (PreH67 : ((q * q ) <= mx_3)) (PreH68 : (a_3 <> 0)) (PreH69 : (n = ((@Zlength Z) (original)))) (PreH70 : (((@Zlength Z) (copied)) = n)) (PreH71 : (((@Zlength Z) (sorted)) = n)) (PreH72 : (1 <= n)) (PreH73 : (n <= 2000)) (PreH74 : (1 <= mx_3)) (PreH75 : (mx_3 <= 1000000000)) (PreH76 : (all_2 = mx_3)) (PreH77 : (1 <= q)) (PreH78 : (q <= 31624)) (PreH79 : (0 <= ans)) (PreH80 : (ans <= n)) (PreH81 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH82 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH83 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH84 : (CopyMaxState original copied n mx_3 )) (PreH85 : (LcmPrefixState copied n mx_3 all_2 )) (PreH86 : (Permutation copied sorted )) (PreH87 : (DivisorBestState original mx_3 q 0 ans )) (PreH88 : (a_2 <> 0)) (PreH89 : (n = ((@Zlength Z) (original)))) (PreH90 : (((@Zlength Z) (copied)) = n)) (PreH91 : (((@Zlength Z) (sorted)) = n)) (PreH92 : (1 <= n)) (PreH93 : (n <= 2000)) (PreH94 : (1 <= all)) (PreH95 : (all <= 1000000000)) (PreH96 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH97 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH98 : (CopyMaxState original copied n all )) (PreH99 : (LcmPrefixState copied n all all )) (PreH100 : (Permutation copied sorted )) (PreH101 : (Permutation copied sorted )) (PreH102 : (((@Zlength Z) (sorted)) = n)) (PreH103 : (all = mx_2)) (PreH104 : (i >= n)) (PreH105 : (a_2 <> 0)) (PreH106 : (n = ((@Zlength Z) (original)))) (PreH107 : (((@Zlength Z) (copied)) = n)) (PreH108 : (1 <= n)) (PreH109 : (n <= 2000)) (PreH110 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH111 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH112 : (1 <= mx_2)) (PreH113 : (mx_2 <= 1000000000)) (PreH114 : (0 <= i)) (PreH115 : (i <= n)) (PreH116 : (1 <= all)) (PreH117 : (all <= (mx_2 + 1 ))) (PreH118 : (CopyMaxState original copied n mx_2 )) (PreH119 : (LcmPrefixState copied i mx_2 all )) (PreH120 : (finished_i >= n)) (PreH121 : (a <> 0)) (PreH122 : (n = ((@Zlength Z) (original)))) (PreH123 : (1 <= n)) (PreH124 : (n <= 2000)) (PreH125 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH126 : (0 <= finished_i)) (PreH127 : (finished_i <= n)) (PreH128 : (0 <= mx)) (PreH129 : (mx <= 1000000000)) (PreH130 : (CopyMaxState original copied finished_i mx )) (PreH131 : (retval <> 0)) (PreH132 : (original = input_values)) (PreH133 : (n = ((@Zlength Z) (original)))) (PreH134 : (1 <= n)) (PreH135 : (n <= 2000)) (PreH136 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  TT && emp 
&&
(FnPtrSpec.cmp_int.default))
|--
(  “ (DivisorScanState sorted d (i_2 + 1 ) 1 (count + 1 ) retval_2 ) ”
  &&  emp
&&
(FnPtrSpec.cmp_int.default))
).

Definition solver_entail_wit_11_1_split_goal_1 :=
forall (input_values: (@list Z)) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z) (a_5: Z) (mx_5: Z) (all_4: Z) (q_3: Z) (z_2: Z) (d: Z) (ans_3: Z) (i_2: Z) (present: Z) (count: Z) (l: Z) (retval_2: Z)  (PreH1 : (1 <= retval_2)) (PreH2 : (retval_2 <= (d + 1 ))) (PreH3 : (LcmCapValue l (Znth i_2 sorted 0) d retval_2 )) (PreH4 : ((d % ( (Znth i_2 sorted 0) ) ) = 0)) (PreH5 : ((Znth i_2 sorted 0) = d)) (PreH6 : (i_2 < n)) (PreH7 : (a_5 <> 0)) (PreH8 : (n = ((@Zlength Z) (original)))) (PreH9 : (((@Zlength Z) (copied)) = n)) (PreH10 : (((@Zlength Z) (sorted)) = n)) (PreH11 : (1 <= n)) (PreH12 : (n <= 2000)) (PreH13 : (1 <= mx_5)) (PreH14 : (mx_5 <= 1000000000)) (PreH15 : (all_4 = mx_5)) (PreH16 : (1 <= q_3)) (PreH17 : (q_3 <= 31623)) (PreH18 : ((q_3 * q_3 ) <= mx_5)) (PreH19 : ((mx_5 % ( q_3 ) ) = 0)) (PreH20 : (0 <= z_2)) (PreH21 : (z_2 < 2)) (PreH22 : (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0))) (PreH23 : (1 <= d)) (PreH24 : (d <= mx_5)) (PreH25 : (0 <= ans_3)) (PreH26 : (ans_3 <= n)) (PreH27 : (0 <= i_2)) (PreH28 : (i_2 <= n)) (PreH29 : (0 <= present)) (PreH30 : (present <= 1)) (PreH31 : (0 <= count)) (PreH32 : (count <= i_2)) (PreH33 : (1 <= l)) (PreH34 : (l <= (d + 1 ))) (PreH35 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH37 : (CopyMaxState original copied n mx_5 )) (PreH38 : (LcmPrefixState copied n mx_5 all_4 )) (PreH39 : (Permutation copied sorted )) (PreH40 : (DivisorBestState original mx_5 q_3 z_2 ans_3 )) (PreH41 : (DivisorScanState sorted d i_2 present count l )) (PreH42 : (z < 2)) (PreH43 : (a_4 <> 0)) (PreH44 : (n = ((@Zlength Z) (original)))) (PreH45 : (((@Zlength Z) (copied)) = n)) (PreH46 : (((@Zlength Z) (sorted)) = n)) (PreH47 : (1 <= n)) (PreH48 : (n <= 2000)) (PreH49 : (1 <= mx_4)) (PreH50 : (mx_4 <= 1000000000)) (PreH51 : (all_3 = mx_4)) (PreH52 : (1 <= q_2)) (PreH53 : (q_2 <= 31623)) (PreH54 : ((q_2 * q_2 ) <= mx_4)) (PreH55 : ((mx_4 % ( q_2 ) ) = 0)) (PreH56 : (0 <= z)) (PreH57 : (z <= 2)) (PreH58 : (0 <= ans_2)) (PreH59 : (ans_2 <= n)) (PreH60 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH61 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH62 : (CopyMaxState original copied n mx_4 )) (PreH63 : (LcmPrefixState copied n mx_4 all_3 )) (PreH64 : (Permutation copied sorted )) (PreH65 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH66 : ((mx_3 % ( q ) ) = 0)) (PreH67 : ((q * q ) <= mx_3)) (PreH68 : (a_3 <> 0)) (PreH69 : (n = ((@Zlength Z) (original)))) (PreH70 : (((@Zlength Z) (copied)) = n)) (PreH71 : (((@Zlength Z) (sorted)) = n)) (PreH72 : (1 <= n)) (PreH73 : (n <= 2000)) (PreH74 : (1 <= mx_3)) (PreH75 : (mx_3 <= 1000000000)) (PreH76 : (all_2 = mx_3)) (PreH77 : (1 <= q)) (PreH78 : (q <= 31624)) (PreH79 : (0 <= ans)) (PreH80 : (ans <= n)) (PreH81 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH82 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH83 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH84 : (CopyMaxState original copied n mx_3 )) (PreH85 : (LcmPrefixState copied n mx_3 all_2 )) (PreH86 : (Permutation copied sorted )) (PreH87 : (DivisorBestState original mx_3 q 0 ans )) (PreH88 : (a_2 <> 0)) (PreH89 : (n = ((@Zlength Z) (original)))) (PreH90 : (((@Zlength Z) (copied)) = n)) (PreH91 : (((@Zlength Z) (sorted)) = n)) (PreH92 : (1 <= n)) (PreH93 : (n <= 2000)) (PreH94 : (1 <= all)) (PreH95 : (all <= 1000000000)) (PreH96 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH97 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH98 : (CopyMaxState original copied n all )) (PreH99 : (LcmPrefixState copied n all all )) (PreH100 : (Permutation copied sorted )) (PreH101 : (Permutation copied sorted )) (PreH102 : (((@Zlength Z) (sorted)) = n)) (PreH103 : (all = mx_2)) (PreH104 : (i >= n)) (PreH105 : (a_2 <> 0)) (PreH106 : (n = ((@Zlength Z) (original)))) (PreH107 : (((@Zlength Z) (copied)) = n)) (PreH108 : (1 <= n)) (PreH109 : (n <= 2000)) (PreH110 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH111 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH112 : (1 <= mx_2)) (PreH113 : (mx_2 <= 1000000000)) (PreH114 : (0 <= i)) (PreH115 : (i <= n)) (PreH116 : (1 <= all)) (PreH117 : (all <= (mx_2 + 1 ))) (PreH118 : (CopyMaxState original copied n mx_2 )) (PreH119 : (LcmPrefixState copied i mx_2 all )) (PreH120 : (finished_i >= n)) (PreH121 : (a <> 0)) (PreH122 : (n = ((@Zlength Z) (original)))) (PreH123 : (1 <= n)) (PreH124 : (n <= 2000)) (PreH125 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH126 : (0 <= finished_i)) (PreH127 : (finished_i <= n)) (PreH128 : (0 <= mx)) (PreH129 : (mx <= 1000000000)) (PreH130 : (CopyMaxState original copied finished_i mx )) (PreH131 : (retval <> 0)) (PreH132 : (original = input_values)) (PreH133 : (n = ((@Zlength Z) (original)))) (PreH134 : (1 <= n)) (PreH135 : (n <= 2000)) (PreH136 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  (DivisorScanState sorted d (i_2 + 1 ) 1 (count + 1 ) retval_2 )
.

Definition solver_entail_wit_11_2 :=
(
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z) (a_5: Z) (mx_5: Z) (all_4: Z) (q_3: Z) (z_2: Z) (d: Z) (ans_3: Z) (i_2: Z) (present: Z) (count: Z) (l: Z) (retval_2: Z)  (PreH1 : (1 <= retval_2)) (PreH2 : (retval_2 <= (d + 1 ))) (PreH3 : (LcmCapValue l (Znth i_2 sorted 0) d retval_2 )) (PreH4 : ((d % ( (Znth i_2 sorted 0) ) ) = 0)) (PreH5 : ((Znth i_2 sorted 0) <> d)) (PreH6 : (i_2 < n)) (PreH7 : (a_5 <> 0)) (PreH8 : (n = ((@Zlength Z) (original)))) (PreH9 : (((@Zlength Z) (copied)) = n)) (PreH10 : (((@Zlength Z) (sorted)) = n)) (PreH11 : (1 <= n)) (PreH12 : (n <= 2000)) (PreH13 : (1 <= mx_5)) (PreH14 : (mx_5 <= 1000000000)) (PreH15 : (all_4 = mx_5)) (PreH16 : (1 <= q_3)) (PreH17 : (q_3 <= 31623)) (PreH18 : ((q_3 * q_3 ) <= mx_5)) (PreH19 : ((mx_5 % ( q_3 ) ) = 0)) (PreH20 : (0 <= z_2)) (PreH21 : (z_2 < 2)) (PreH22 : (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0))) (PreH23 : (1 <= d)) (PreH24 : (d <= mx_5)) (PreH25 : (0 <= ans_3)) (PreH26 : (ans_3 <= n)) (PreH27 : (0 <= i_2)) (PreH28 : (i_2 <= n)) (PreH29 : (0 <= present)) (PreH30 : (present <= 1)) (PreH31 : (0 <= count)) (PreH32 : (count <= i_2)) (PreH33 : (1 <= l)) (PreH34 : (l <= (d + 1 ))) (PreH35 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH37 : (CopyMaxState original copied n mx_5 )) (PreH38 : (LcmPrefixState copied n mx_5 all_4 )) (PreH39 : (Permutation copied sorted )) (PreH40 : (DivisorBestState original mx_5 q_3 z_2 ans_3 )) (PreH41 : (DivisorScanState sorted d i_2 present count l )) (PreH42 : (z < 2)) (PreH43 : (a_4 <> 0)) (PreH44 : (n = ((@Zlength Z) (original)))) (PreH45 : (((@Zlength Z) (copied)) = n)) (PreH46 : (((@Zlength Z) (sorted)) = n)) (PreH47 : (1 <= n)) (PreH48 : (n <= 2000)) (PreH49 : (1 <= mx_4)) (PreH50 : (mx_4 <= 1000000000)) (PreH51 : (all_3 = mx_4)) (PreH52 : (1 <= q_2)) (PreH53 : (q_2 <= 31623)) (PreH54 : ((q_2 * q_2 ) <= mx_4)) (PreH55 : ((mx_4 % ( q_2 ) ) = 0)) (PreH56 : (0 <= z)) (PreH57 : (z <= 2)) (PreH58 : (0 <= ans_2)) (PreH59 : (ans_2 <= n)) (PreH60 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH61 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH62 : (CopyMaxState original copied n mx_4 )) (PreH63 : (LcmPrefixState copied n mx_4 all_3 )) (PreH64 : (Permutation copied sorted )) (PreH65 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH66 : ((mx_3 % ( q ) ) = 0)) (PreH67 : ((q * q ) <= mx_3)) (PreH68 : (a_3 <> 0)) (PreH69 : (n = ((@Zlength Z) (original)))) (PreH70 : (((@Zlength Z) (copied)) = n)) (PreH71 : (((@Zlength Z) (sorted)) = n)) (PreH72 : (1 <= n)) (PreH73 : (n <= 2000)) (PreH74 : (1 <= mx_3)) (PreH75 : (mx_3 <= 1000000000)) (PreH76 : (all_2 = mx_3)) (PreH77 : (1 <= q)) (PreH78 : (q <= 31624)) (PreH79 : (0 <= ans)) (PreH80 : (ans <= n)) (PreH81 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH82 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH83 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH84 : (CopyMaxState original copied n mx_3 )) (PreH85 : (LcmPrefixState copied n mx_3 all_2 )) (PreH86 : (Permutation copied sorted )) (PreH87 : (DivisorBestState original mx_3 q 0 ans )) (PreH88 : (a_2 <> 0)) (PreH89 : (n = ((@Zlength Z) (original)))) (PreH90 : (((@Zlength Z) (copied)) = n)) (PreH91 : (((@Zlength Z) (sorted)) = n)) (PreH92 : (1 <= n)) (PreH93 : (n <= 2000)) (PreH94 : (1 <= all)) (PreH95 : (all <= 1000000000)) (PreH96 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH97 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH98 : (CopyMaxState original copied n all )) (PreH99 : (LcmPrefixState copied n all all )) (PreH100 : (Permutation copied sorted )) (PreH101 : (Permutation copied sorted )) (PreH102 : (((@Zlength Z) (sorted)) = n)) (PreH103 : (all = mx_2)) (PreH104 : (i >= n)) (PreH105 : (a_2 <> 0)) (PreH106 : (n = ((@Zlength Z) (original)))) (PreH107 : (((@Zlength Z) (copied)) = n)) (PreH108 : (1 <= n)) (PreH109 : (n <= 2000)) (PreH110 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH111 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH112 : (1 <= mx_2)) (PreH113 : (mx_2 <= 1000000000)) (PreH114 : (0 <= i)) (PreH115 : (i <= n)) (PreH116 : (1 <= all)) (PreH117 : (all <= (mx_2 + 1 ))) (PreH118 : (CopyMaxState original copied n mx_2 )) (PreH119 : (LcmPrefixState copied i mx_2 all )) (PreH120 : (finished_i >= n)) (PreH121 : (a <> 0)) (PreH122 : (n = ((@Zlength Z) (original)))) (PreH123 : (1 <= n)) (PreH124 : (n <= 2000)) (PreH125 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH126 : (0 <= finished_i)) (PreH127 : (finished_i <= n)) (PreH128 : (0 <= mx)) (PreH129 : (mx <= 1000000000)) (PreH130 : (CopyMaxState original copied finished_i mx )) (PreH131 : (retval <> 0)) (PreH132 : (original = input_values)) (PreH133 : (n = ((@Zlength Z) (original)))) (PreH134 : (1 <= n)) (PreH135 : (n <= 2000)) (PreH136 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  (IntArray.full a_5 n sorted )
  **  (IntArray.full input n original )
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) )
&&
(FnPtrSpec.cmp_int.default))
|--
(  “ (a_5 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= mx_5) ”
  &&  “ (mx_5 <= 1000000000) ”
  &&  “ (all_4 = mx_5) ”
  &&  “ (1 <= q_3) ”
  &&  “ (q_3 <= 31623) ”
  &&  “ ((q_3 * q_3 ) <= mx_5) ”
  &&  “ ((mx_5 % ( q_3 ) ) = 0) ”
  &&  “ (0 <= z_2) ”
  &&  “ (z_2 < 2) ”
  &&  “ (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0)) ”
  &&  “ (1 <= d) ”
  &&  “ (d <= mx_5) ”
  &&  “ (0 <= ans_3) ”
  &&  “ (ans_3 <= n) ”
  &&  “ (0 <= (i_2 + 1 )) ”
  &&  “ ((i_2 + 1 ) <= n) ”
  &&  “ (0 <= present) ”
  &&  “ (present <= 1) ”
  &&  “ (0 <= (count + 1 )) ”
  &&  “ ((count + 1 ) <= (i_2 + 1 )) ”
  &&  “ (1 <= retval_2) ”
  &&  “ (retval_2 <= (d + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n mx_5 ) ”
  &&  “ (LcmPrefixState copied n mx_5 all_4 ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (DivisorBestState original mx_5 q_3 z_2 ans_3 ) ”
  &&  “ (DivisorScanState sorted d (i_2 + 1 ) present (count + 1 ) retval_2 ) ”
  &&  “ (z < 2) ”
  &&  “ (a_4 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= mx_4) ”
  &&  “ (mx_4 <= 1000000000) ”
  &&  “ (all_3 = mx_4) ”
  &&  “ (1 <= q_2) ”
  &&  “ (q_2 <= 31623) ”
  &&  “ ((q_2 * q_2 ) <= mx_4) ”
  &&  “ ((mx_4 % ( q_2 ) ) = 0) ”
  &&  “ (0 <= z) ”
  &&  “ (z <= 2) ”
  &&  “ (0 <= ans_2) ”
  &&  “ (ans_2 <= n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n mx_4 ) ”
  &&  “ (LcmPrefixState copied n mx_4 all_3 ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (DivisorBestState original mx_4 q_2 z ans_2 ) ”
  &&  “ ((mx_3 % ( q ) ) = 0) ”
  &&  “ ((q * q ) <= mx_3) ”
  &&  “ (a_3 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= mx_3) ”
  &&  “ (mx_3 <= 1000000000) ”
  &&  “ (all_2 = mx_3) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 31624) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= n) ”
  &&  “ (((q - 1 ) * (q - 1 ) ) <= mx_3) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n mx_3 ) ”
  &&  “ (LcmPrefixState copied n mx_3 all_2 ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (DivisorBestState original mx_3 q 0 ans ) ”
  &&  “ (a_2 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= all) ”
  &&  “ (all <= 1000000000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n all ) ”
  &&  “ (LcmPrefixState copied n all all ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (all = mx_2) ”
  &&  “ (i >= n) ”
  &&  “ (a_2 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000))) ”
  &&  “ (1 <= mx_2) ”
  &&  “ (mx_2 <= 1000000000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= all) ”
  &&  “ (all <= (mx_2 + 1 )) ”
  &&  “ (CopyMaxState original copied n mx_2 ) ”
  &&  “ (LcmPrefixState copied i mx_2 all ) ”
  &&  “ (finished_i >= n) ”
  &&  “ (a <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ (0 <= finished_i) ”
  &&  “ (finished_i <= n) ”
  &&  “ (0 <= mx) ”
  &&  “ (mx <= 1000000000) ”
  &&  “ (CopyMaxState original copied finished_i mx ) ”
  &&  “ (retval <> 0) ”
  &&  “ (original = input_values) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  (IntArray.full input n original )
  **  (IntArray.full a_5 n sorted )
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) )
&&
(FnPtrSpec.cmp_int.default))
) \/
(
forall (input_values: (@list Z)) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z) (a_5: Z) (mx_5: Z) (all_4: Z) (q_3: Z) (z_2: Z) (d: Z) (ans_3: Z) (i_2: Z) (present: Z) (count: Z) (l: Z) (retval_2: Z)  (PreH1 : (1 <= retval_2)) (PreH2 : (retval_2 <= (d + 1 ))) (PreH3 : (LcmCapValue l (Znth i_2 sorted 0) d retval_2 )) (PreH4 : ((d % ( (Znth i_2 sorted 0) ) ) = 0)) (PreH5 : ((Znth i_2 sorted 0) <> d)) (PreH6 : (i_2 < n)) (PreH7 : (a_5 <> 0)) (PreH8 : (n = ((@Zlength Z) (original)))) (PreH9 : (((@Zlength Z) (copied)) = n)) (PreH10 : (((@Zlength Z) (sorted)) = n)) (PreH11 : (1 <= n)) (PreH12 : (n <= 2000)) (PreH13 : (1 <= mx_5)) (PreH14 : (mx_5 <= 1000000000)) (PreH15 : (all_4 = mx_5)) (PreH16 : (1 <= q_3)) (PreH17 : (q_3 <= 31623)) (PreH18 : ((q_3 * q_3 ) <= mx_5)) (PreH19 : ((mx_5 % ( q_3 ) ) = 0)) (PreH20 : (0 <= z_2)) (PreH21 : (z_2 < 2)) (PreH22 : (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0))) (PreH23 : (1 <= d)) (PreH24 : (d <= mx_5)) (PreH25 : (0 <= ans_3)) (PreH26 : (ans_3 <= n)) (PreH27 : (0 <= i_2)) (PreH28 : (i_2 <= n)) (PreH29 : (0 <= present)) (PreH30 : (present <= 1)) (PreH31 : (0 <= count)) (PreH32 : (count <= i_2)) (PreH33 : (1 <= l)) (PreH34 : (l <= (d + 1 ))) (PreH35 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH37 : (CopyMaxState original copied n mx_5 )) (PreH38 : (LcmPrefixState copied n mx_5 all_4 )) (PreH39 : (Permutation copied sorted )) (PreH40 : (DivisorBestState original mx_5 q_3 z_2 ans_3 )) (PreH41 : (DivisorScanState sorted d i_2 present count l )) (PreH42 : (z < 2)) (PreH43 : (a_4 <> 0)) (PreH44 : (n = ((@Zlength Z) (original)))) (PreH45 : (((@Zlength Z) (copied)) = n)) (PreH46 : (((@Zlength Z) (sorted)) = n)) (PreH47 : (1 <= n)) (PreH48 : (n <= 2000)) (PreH49 : (1 <= mx_4)) (PreH50 : (mx_4 <= 1000000000)) (PreH51 : (all_3 = mx_4)) (PreH52 : (1 <= q_2)) (PreH53 : (q_2 <= 31623)) (PreH54 : ((q_2 * q_2 ) <= mx_4)) (PreH55 : ((mx_4 % ( q_2 ) ) = 0)) (PreH56 : (0 <= z)) (PreH57 : (z <= 2)) (PreH58 : (0 <= ans_2)) (PreH59 : (ans_2 <= n)) (PreH60 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH61 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH62 : (CopyMaxState original copied n mx_4 )) (PreH63 : (LcmPrefixState copied n mx_4 all_3 )) (PreH64 : (Permutation copied sorted )) (PreH65 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH66 : ((mx_3 % ( q ) ) = 0)) (PreH67 : ((q * q ) <= mx_3)) (PreH68 : (a_3 <> 0)) (PreH69 : (n = ((@Zlength Z) (original)))) (PreH70 : (((@Zlength Z) (copied)) = n)) (PreH71 : (((@Zlength Z) (sorted)) = n)) (PreH72 : (1 <= n)) (PreH73 : (n <= 2000)) (PreH74 : (1 <= mx_3)) (PreH75 : (mx_3 <= 1000000000)) (PreH76 : (all_2 = mx_3)) (PreH77 : (1 <= q)) (PreH78 : (q <= 31624)) (PreH79 : (0 <= ans)) (PreH80 : (ans <= n)) (PreH81 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH82 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH83 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH84 : (CopyMaxState original copied n mx_3 )) (PreH85 : (LcmPrefixState copied n mx_3 all_2 )) (PreH86 : (Permutation copied sorted )) (PreH87 : (DivisorBestState original mx_3 q 0 ans )) (PreH88 : (a_2 <> 0)) (PreH89 : (n = ((@Zlength Z) (original)))) (PreH90 : (((@Zlength Z) (copied)) = n)) (PreH91 : (((@Zlength Z) (sorted)) = n)) (PreH92 : (1 <= n)) (PreH93 : (n <= 2000)) (PreH94 : (1 <= all)) (PreH95 : (all <= 1000000000)) (PreH96 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH97 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH98 : (CopyMaxState original copied n all )) (PreH99 : (LcmPrefixState copied n all all )) (PreH100 : (Permutation copied sorted )) (PreH101 : (Permutation copied sorted )) (PreH102 : (((@Zlength Z) (sorted)) = n)) (PreH103 : (all = mx_2)) (PreH104 : (i >= n)) (PreH105 : (a_2 <> 0)) (PreH106 : (n = ((@Zlength Z) (original)))) (PreH107 : (((@Zlength Z) (copied)) = n)) (PreH108 : (1 <= n)) (PreH109 : (n <= 2000)) (PreH110 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH111 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH112 : (1 <= mx_2)) (PreH113 : (mx_2 <= 1000000000)) (PreH114 : (0 <= i)) (PreH115 : (i <= n)) (PreH116 : (1 <= all)) (PreH117 : (all <= (mx_2 + 1 ))) (PreH118 : (CopyMaxState original copied n mx_2 )) (PreH119 : (LcmPrefixState copied i mx_2 all )) (PreH120 : (finished_i >= n)) (PreH121 : (a <> 0)) (PreH122 : (n = ((@Zlength Z) (original)))) (PreH123 : (1 <= n)) (PreH124 : (n <= 2000)) (PreH125 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH126 : (0 <= finished_i)) (PreH127 : (finished_i <= n)) (PreH128 : (0 <= mx)) (PreH129 : (mx <= 1000000000)) (PreH130 : (CopyMaxState original copied finished_i mx )) (PreH131 : (retval <> 0)) (PreH132 : (original = input_values)) (PreH133 : (n = ((@Zlength Z) (original)))) (PreH134 : (1 <= n)) (PreH135 : (n <= 2000)) (PreH136 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  TT && emp 
&&
(FnPtrSpec.cmp_int.default))
|--
(  “ (DivisorScanState sorted d (i_2 + 1 ) present (count + 1 ) retval_2 ) ”
  &&  emp
&&
(FnPtrSpec.cmp_int.default))
).

Definition solver_entail_wit_11_2_split_goal_1 :=
forall (input_values: (@list Z)) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z) (a_5: Z) (mx_5: Z) (all_4: Z) (q_3: Z) (z_2: Z) (d: Z) (ans_3: Z) (i_2: Z) (present: Z) (count: Z) (l: Z) (retval_2: Z)  (PreH1 : (1 <= retval_2)) (PreH2 : (retval_2 <= (d + 1 ))) (PreH3 : (LcmCapValue l (Znth i_2 sorted 0) d retval_2 )) (PreH4 : ((d % ( (Znth i_2 sorted 0) ) ) = 0)) (PreH5 : ((Znth i_2 sorted 0) <> d)) (PreH6 : (i_2 < n)) (PreH7 : (a_5 <> 0)) (PreH8 : (n = ((@Zlength Z) (original)))) (PreH9 : (((@Zlength Z) (copied)) = n)) (PreH10 : (((@Zlength Z) (sorted)) = n)) (PreH11 : (1 <= n)) (PreH12 : (n <= 2000)) (PreH13 : (1 <= mx_5)) (PreH14 : (mx_5 <= 1000000000)) (PreH15 : (all_4 = mx_5)) (PreH16 : (1 <= q_3)) (PreH17 : (q_3 <= 31623)) (PreH18 : ((q_3 * q_3 ) <= mx_5)) (PreH19 : ((mx_5 % ( q_3 ) ) = 0)) (PreH20 : (0 <= z_2)) (PreH21 : (z_2 < 2)) (PreH22 : (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0))) (PreH23 : (1 <= d)) (PreH24 : (d <= mx_5)) (PreH25 : (0 <= ans_3)) (PreH26 : (ans_3 <= n)) (PreH27 : (0 <= i_2)) (PreH28 : (i_2 <= n)) (PreH29 : (0 <= present)) (PreH30 : (present <= 1)) (PreH31 : (0 <= count)) (PreH32 : (count <= i_2)) (PreH33 : (1 <= l)) (PreH34 : (l <= (d + 1 ))) (PreH35 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH37 : (CopyMaxState original copied n mx_5 )) (PreH38 : (LcmPrefixState copied n mx_5 all_4 )) (PreH39 : (Permutation copied sorted )) (PreH40 : (DivisorBestState original mx_5 q_3 z_2 ans_3 )) (PreH41 : (DivisorScanState sorted d i_2 present count l )) (PreH42 : (z < 2)) (PreH43 : (a_4 <> 0)) (PreH44 : (n = ((@Zlength Z) (original)))) (PreH45 : (((@Zlength Z) (copied)) = n)) (PreH46 : (((@Zlength Z) (sorted)) = n)) (PreH47 : (1 <= n)) (PreH48 : (n <= 2000)) (PreH49 : (1 <= mx_4)) (PreH50 : (mx_4 <= 1000000000)) (PreH51 : (all_3 = mx_4)) (PreH52 : (1 <= q_2)) (PreH53 : (q_2 <= 31623)) (PreH54 : ((q_2 * q_2 ) <= mx_4)) (PreH55 : ((mx_4 % ( q_2 ) ) = 0)) (PreH56 : (0 <= z)) (PreH57 : (z <= 2)) (PreH58 : (0 <= ans_2)) (PreH59 : (ans_2 <= n)) (PreH60 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH61 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH62 : (CopyMaxState original copied n mx_4 )) (PreH63 : (LcmPrefixState copied n mx_4 all_3 )) (PreH64 : (Permutation copied sorted )) (PreH65 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH66 : ((mx_3 % ( q ) ) = 0)) (PreH67 : ((q * q ) <= mx_3)) (PreH68 : (a_3 <> 0)) (PreH69 : (n = ((@Zlength Z) (original)))) (PreH70 : (((@Zlength Z) (copied)) = n)) (PreH71 : (((@Zlength Z) (sorted)) = n)) (PreH72 : (1 <= n)) (PreH73 : (n <= 2000)) (PreH74 : (1 <= mx_3)) (PreH75 : (mx_3 <= 1000000000)) (PreH76 : (all_2 = mx_3)) (PreH77 : (1 <= q)) (PreH78 : (q <= 31624)) (PreH79 : (0 <= ans)) (PreH80 : (ans <= n)) (PreH81 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH82 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH83 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH84 : (CopyMaxState original copied n mx_3 )) (PreH85 : (LcmPrefixState copied n mx_3 all_2 )) (PreH86 : (Permutation copied sorted )) (PreH87 : (DivisorBestState original mx_3 q 0 ans )) (PreH88 : (a_2 <> 0)) (PreH89 : (n = ((@Zlength Z) (original)))) (PreH90 : (((@Zlength Z) (copied)) = n)) (PreH91 : (((@Zlength Z) (sorted)) = n)) (PreH92 : (1 <= n)) (PreH93 : (n <= 2000)) (PreH94 : (1 <= all)) (PreH95 : (all <= 1000000000)) (PreH96 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH97 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH98 : (CopyMaxState original copied n all )) (PreH99 : (LcmPrefixState copied n all all )) (PreH100 : (Permutation copied sorted )) (PreH101 : (Permutation copied sorted )) (PreH102 : (((@Zlength Z) (sorted)) = n)) (PreH103 : (all = mx_2)) (PreH104 : (i >= n)) (PreH105 : (a_2 <> 0)) (PreH106 : (n = ((@Zlength Z) (original)))) (PreH107 : (((@Zlength Z) (copied)) = n)) (PreH108 : (1 <= n)) (PreH109 : (n <= 2000)) (PreH110 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH111 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH112 : (1 <= mx_2)) (PreH113 : (mx_2 <= 1000000000)) (PreH114 : (0 <= i)) (PreH115 : (i <= n)) (PreH116 : (1 <= all)) (PreH117 : (all <= (mx_2 + 1 ))) (PreH118 : (CopyMaxState original copied n mx_2 )) (PreH119 : (LcmPrefixState copied i mx_2 all )) (PreH120 : (finished_i >= n)) (PreH121 : (a <> 0)) (PreH122 : (n = ((@Zlength Z) (original)))) (PreH123 : (1 <= n)) (PreH124 : (n <= 2000)) (PreH125 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH126 : (0 <= finished_i)) (PreH127 : (finished_i <= n)) (PreH128 : (0 <= mx)) (PreH129 : (mx <= 1000000000)) (PreH130 : (CopyMaxState original copied finished_i mx )) (PreH131 : (retval <> 0)) (PreH132 : (original = input_values)) (PreH133 : (n = ((@Zlength Z) (original)))) (PreH134 : (1 <= n)) (PreH135 : (n <= 2000)) (PreH136 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  (DivisorScanState sorted d (i_2 + 1 ) present (count + 1 ) retval_2 )
.

Definition solver_entail_wit_11_3 :=
(
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z) (a_5: Z) (mx_5: Z) (all_4: Z) (q_3: Z) (z_2: Z) (d: Z) (ans_3: Z) (i_2: Z) (present: Z) (count: Z) (l: Z)  (PreH1 : ((d % ( (Znth i_2 sorted 0) ) ) <> 0)) (PreH2 : ((Znth i_2 sorted 0) = d)) (PreH3 : (i_2 < n)) (PreH4 : (a_5 <> 0)) (PreH5 : (n = ((@Zlength Z) (original)))) (PreH6 : (((@Zlength Z) (copied)) = n)) (PreH7 : (((@Zlength Z) (sorted)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : (1 <= mx_5)) (PreH11 : (mx_5 <= 1000000000)) (PreH12 : (all_4 = mx_5)) (PreH13 : (1 <= q_3)) (PreH14 : (q_3 <= 31623)) (PreH15 : ((q_3 * q_3 ) <= mx_5)) (PreH16 : ((mx_5 % ( q_3 ) ) = 0)) (PreH17 : (0 <= z_2)) (PreH18 : (z_2 < 2)) (PreH19 : (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0))) (PreH20 : (1 <= d)) (PreH21 : (d <= mx_5)) (PreH22 : (0 <= ans_3)) (PreH23 : (ans_3 <= n)) (PreH24 : (0 <= i_2)) (PreH25 : (i_2 <= n)) (PreH26 : (0 <= present)) (PreH27 : (present <= 1)) (PreH28 : (0 <= count)) (PreH29 : (count <= i_2)) (PreH30 : (1 <= l)) (PreH31 : (l <= (d + 1 ))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH33 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH34 : (CopyMaxState original copied n mx_5 )) (PreH35 : (LcmPrefixState copied n mx_5 all_4 )) (PreH36 : (Permutation copied sorted )) (PreH37 : (DivisorBestState original mx_5 q_3 z_2 ans_3 )) (PreH38 : (DivisorScanState sorted d i_2 present count l )) (PreH39 : (z < 2)) (PreH40 : (a_4 <> 0)) (PreH41 : (n = ((@Zlength Z) (original)))) (PreH42 : (((@Zlength Z) (copied)) = n)) (PreH43 : (((@Zlength Z) (sorted)) = n)) (PreH44 : (1 <= n)) (PreH45 : (n <= 2000)) (PreH46 : (1 <= mx_4)) (PreH47 : (mx_4 <= 1000000000)) (PreH48 : (all_3 = mx_4)) (PreH49 : (1 <= q_2)) (PreH50 : (q_2 <= 31623)) (PreH51 : ((q_2 * q_2 ) <= mx_4)) (PreH52 : ((mx_4 % ( q_2 ) ) = 0)) (PreH53 : (0 <= z)) (PreH54 : (z <= 2)) (PreH55 : (0 <= ans_2)) (PreH56 : (ans_2 <= n)) (PreH57 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH58 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH59 : (CopyMaxState original copied n mx_4 )) (PreH60 : (LcmPrefixState copied n mx_4 all_3 )) (PreH61 : (Permutation copied sorted )) (PreH62 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH63 : ((mx_3 % ( q ) ) = 0)) (PreH64 : ((q * q ) <= mx_3)) (PreH65 : (a_3 <> 0)) (PreH66 : (n = ((@Zlength Z) (original)))) (PreH67 : (((@Zlength Z) (copied)) = n)) (PreH68 : (((@Zlength Z) (sorted)) = n)) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : (1 <= mx_3)) (PreH72 : (mx_3 <= 1000000000)) (PreH73 : (all_2 = mx_3)) (PreH74 : (1 <= q)) (PreH75 : (q <= 31624)) (PreH76 : (0 <= ans)) (PreH77 : (ans <= n)) (PreH78 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH79 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH80 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH81 : (CopyMaxState original copied n mx_3 )) (PreH82 : (LcmPrefixState copied n mx_3 all_2 )) (PreH83 : (Permutation copied sorted )) (PreH84 : (DivisorBestState original mx_3 q 0 ans )) (PreH85 : (a_2 <> 0)) (PreH86 : (n = ((@Zlength Z) (original)))) (PreH87 : (((@Zlength Z) (copied)) = n)) (PreH88 : (((@Zlength Z) (sorted)) = n)) (PreH89 : (1 <= n)) (PreH90 : (n <= 2000)) (PreH91 : (1 <= all)) (PreH92 : (all <= 1000000000)) (PreH93 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH94 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH95 : (CopyMaxState original copied n all )) (PreH96 : (LcmPrefixState copied n all all )) (PreH97 : (Permutation copied sorted )) (PreH98 : (Permutation copied sorted )) (PreH99 : (((@Zlength Z) (sorted)) = n)) (PreH100 : (all = mx_2)) (PreH101 : (i >= n)) (PreH102 : (a_2 <> 0)) (PreH103 : (n = ((@Zlength Z) (original)))) (PreH104 : (((@Zlength Z) (copied)) = n)) (PreH105 : (1 <= n)) (PreH106 : (n <= 2000)) (PreH107 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH108 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH109 : (1 <= mx_2)) (PreH110 : (mx_2 <= 1000000000)) (PreH111 : (0 <= i)) (PreH112 : (i <= n)) (PreH113 : (1 <= all)) (PreH114 : (all <= (mx_2 + 1 ))) (PreH115 : (CopyMaxState original copied n mx_2 )) (PreH116 : (LcmPrefixState copied i mx_2 all )) (PreH117 : (finished_i >= n)) (PreH118 : (a <> 0)) (PreH119 : (n = ((@Zlength Z) (original)))) (PreH120 : (1 <= n)) (PreH121 : (n <= 2000)) (PreH122 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH123 : (0 <= finished_i)) (PreH124 : (finished_i <= n)) (PreH125 : (0 <= mx)) (PreH126 : (mx <= 1000000000)) (PreH127 : (CopyMaxState original copied finished_i mx )) (PreH128 : (retval <> 0)) (PreH129 : (original = input_values)) (PreH130 : (n = ((@Zlength Z) (original)))) (PreH131 : (1 <= n)) (PreH132 : (n <= 2000)) (PreH133 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  (IntArray.full a_5 n sorted )
  **  (IntArray.full input n original )
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) )
&&
(FnPtrSpec.cmp_int.default))
|--
(  “ (a_5 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= mx_5) ”
  &&  “ (mx_5 <= 1000000000) ”
  &&  “ (all_4 = mx_5) ”
  &&  “ (1 <= q_3) ”
  &&  “ (q_3 <= 31623) ”
  &&  “ ((q_3 * q_3 ) <= mx_5) ”
  &&  “ ((mx_5 % ( q_3 ) ) = 0) ”
  &&  “ (0 <= z_2) ”
  &&  “ (z_2 < 2) ”
  &&  “ (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0)) ”
  &&  “ (1 <= d) ”
  &&  “ (d <= mx_5) ”
  &&  “ (0 <= ans_3) ”
  &&  “ (ans_3 <= n) ”
  &&  “ (0 <= (i_2 + 1 )) ”
  &&  “ ((i_2 + 1 ) <= n) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 <= 1) ”
  &&  “ (0 <= count) ”
  &&  “ (count <= (i_2 + 1 )) ”
  &&  “ (1 <= l) ”
  &&  “ (l <= (d + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n mx_5 ) ”
  &&  “ (LcmPrefixState copied n mx_5 all_4 ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (DivisorBestState original mx_5 q_3 z_2 ans_3 ) ”
  &&  “ (DivisorScanState sorted d (i_2 + 1 ) 1 count l ) ”
  &&  “ (z < 2) ”
  &&  “ (a_4 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= mx_4) ”
  &&  “ (mx_4 <= 1000000000) ”
  &&  “ (all_3 = mx_4) ”
  &&  “ (1 <= q_2) ”
  &&  “ (q_2 <= 31623) ”
  &&  “ ((q_2 * q_2 ) <= mx_4) ”
  &&  “ ((mx_4 % ( q_2 ) ) = 0) ”
  &&  “ (0 <= z) ”
  &&  “ (z <= 2) ”
  &&  “ (0 <= ans_2) ”
  &&  “ (ans_2 <= n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n mx_4 ) ”
  &&  “ (LcmPrefixState copied n mx_4 all_3 ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (DivisorBestState original mx_4 q_2 z ans_2 ) ”
  &&  “ ((mx_3 % ( q ) ) = 0) ”
  &&  “ ((q * q ) <= mx_3) ”
  &&  “ (a_3 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= mx_3) ”
  &&  “ (mx_3 <= 1000000000) ”
  &&  “ (all_2 = mx_3) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 31624) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= n) ”
  &&  “ (((q - 1 ) * (q - 1 ) ) <= mx_3) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n mx_3 ) ”
  &&  “ (LcmPrefixState copied n mx_3 all_2 ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (DivisorBestState original mx_3 q 0 ans ) ”
  &&  “ (a_2 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= all) ”
  &&  “ (all <= 1000000000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n all ) ”
  &&  “ (LcmPrefixState copied n all all ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (all = mx_2) ”
  &&  “ (i >= n) ”
  &&  “ (a_2 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000))) ”
  &&  “ (1 <= mx_2) ”
  &&  “ (mx_2 <= 1000000000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= all) ”
  &&  “ (all <= (mx_2 + 1 )) ”
  &&  “ (CopyMaxState original copied n mx_2 ) ”
  &&  “ (LcmPrefixState copied i mx_2 all ) ”
  &&  “ (finished_i >= n) ”
  &&  “ (a <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ (0 <= finished_i) ”
  &&  “ (finished_i <= n) ”
  &&  “ (0 <= mx) ”
  &&  “ (mx <= 1000000000) ”
  &&  “ (CopyMaxState original copied finished_i mx ) ”
  &&  “ (retval <> 0) ”
  &&  “ (original = input_values) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  (IntArray.full input n original )
  **  (IntArray.full a_5 n sorted )
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) )
&&
(FnPtrSpec.cmp_int.default))
) \/
(
forall (input_values: (@list Z)) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z) (a_5: Z) (mx_5: Z) (all_4: Z) (q_3: Z) (z_2: Z) (d: Z) (ans_3: Z) (i_2: Z) (present: Z) (count: Z) (l: Z)  (PreH1 : ((d % ( (Znth i_2 sorted 0) ) ) <> 0)) (PreH2 : ((Znth i_2 sorted 0) = d)) (PreH3 : (i_2 < n)) (PreH4 : (a_5 <> 0)) (PreH5 : (n = ((@Zlength Z) (original)))) (PreH6 : (((@Zlength Z) (copied)) = n)) (PreH7 : (((@Zlength Z) (sorted)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : (1 <= mx_5)) (PreH11 : (mx_5 <= 1000000000)) (PreH12 : (all_4 = mx_5)) (PreH13 : (1 <= q_3)) (PreH14 : (q_3 <= 31623)) (PreH15 : ((q_3 * q_3 ) <= mx_5)) (PreH16 : ((mx_5 % ( q_3 ) ) = 0)) (PreH17 : (0 <= z_2)) (PreH18 : (z_2 < 2)) (PreH19 : (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0))) (PreH20 : (1 <= d)) (PreH21 : (d <= mx_5)) (PreH22 : (0 <= ans_3)) (PreH23 : (ans_3 <= n)) (PreH24 : (0 <= i_2)) (PreH25 : (i_2 <= n)) (PreH26 : (0 <= present)) (PreH27 : (present <= 1)) (PreH28 : (0 <= count)) (PreH29 : (count <= i_2)) (PreH30 : (1 <= l)) (PreH31 : (l <= (d + 1 ))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH33 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH34 : (CopyMaxState original copied n mx_5 )) (PreH35 : (LcmPrefixState copied n mx_5 all_4 )) (PreH36 : (Permutation copied sorted )) (PreH37 : (DivisorBestState original mx_5 q_3 z_2 ans_3 )) (PreH38 : (DivisorScanState sorted d i_2 present count l )) (PreH39 : (z < 2)) (PreH40 : (a_4 <> 0)) (PreH41 : (n = ((@Zlength Z) (original)))) (PreH42 : (((@Zlength Z) (copied)) = n)) (PreH43 : (((@Zlength Z) (sorted)) = n)) (PreH44 : (1 <= n)) (PreH45 : (n <= 2000)) (PreH46 : (1 <= mx_4)) (PreH47 : (mx_4 <= 1000000000)) (PreH48 : (all_3 = mx_4)) (PreH49 : (1 <= q_2)) (PreH50 : (q_2 <= 31623)) (PreH51 : ((q_2 * q_2 ) <= mx_4)) (PreH52 : ((mx_4 % ( q_2 ) ) = 0)) (PreH53 : (0 <= z)) (PreH54 : (z <= 2)) (PreH55 : (0 <= ans_2)) (PreH56 : (ans_2 <= n)) (PreH57 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH58 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH59 : (CopyMaxState original copied n mx_4 )) (PreH60 : (LcmPrefixState copied n mx_4 all_3 )) (PreH61 : (Permutation copied sorted )) (PreH62 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH63 : ((mx_3 % ( q ) ) = 0)) (PreH64 : ((q * q ) <= mx_3)) (PreH65 : (a_3 <> 0)) (PreH66 : (n = ((@Zlength Z) (original)))) (PreH67 : (((@Zlength Z) (copied)) = n)) (PreH68 : (((@Zlength Z) (sorted)) = n)) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : (1 <= mx_3)) (PreH72 : (mx_3 <= 1000000000)) (PreH73 : (all_2 = mx_3)) (PreH74 : (1 <= q)) (PreH75 : (q <= 31624)) (PreH76 : (0 <= ans)) (PreH77 : (ans <= n)) (PreH78 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH79 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH80 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH81 : (CopyMaxState original copied n mx_3 )) (PreH82 : (LcmPrefixState copied n mx_3 all_2 )) (PreH83 : (Permutation copied sorted )) (PreH84 : (DivisorBestState original mx_3 q 0 ans )) (PreH85 : (a_2 <> 0)) (PreH86 : (n = ((@Zlength Z) (original)))) (PreH87 : (((@Zlength Z) (copied)) = n)) (PreH88 : (((@Zlength Z) (sorted)) = n)) (PreH89 : (1 <= n)) (PreH90 : (n <= 2000)) (PreH91 : (1 <= all)) (PreH92 : (all <= 1000000000)) (PreH93 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH94 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH95 : (CopyMaxState original copied n all )) (PreH96 : (LcmPrefixState copied n all all )) (PreH97 : (Permutation copied sorted )) (PreH98 : (Permutation copied sorted )) (PreH99 : (((@Zlength Z) (sorted)) = n)) (PreH100 : (all = mx_2)) (PreH101 : (i >= n)) (PreH102 : (a_2 <> 0)) (PreH103 : (n = ((@Zlength Z) (original)))) (PreH104 : (((@Zlength Z) (copied)) = n)) (PreH105 : (1 <= n)) (PreH106 : (n <= 2000)) (PreH107 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH108 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH109 : (1 <= mx_2)) (PreH110 : (mx_2 <= 1000000000)) (PreH111 : (0 <= i)) (PreH112 : (i <= n)) (PreH113 : (1 <= all)) (PreH114 : (all <= (mx_2 + 1 ))) (PreH115 : (CopyMaxState original copied n mx_2 )) (PreH116 : (LcmPrefixState copied i mx_2 all )) (PreH117 : (finished_i >= n)) (PreH118 : (a <> 0)) (PreH119 : (n = ((@Zlength Z) (original)))) (PreH120 : (1 <= n)) (PreH121 : (n <= 2000)) (PreH122 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH123 : (0 <= finished_i)) (PreH124 : (finished_i <= n)) (PreH125 : (0 <= mx)) (PreH126 : (mx <= 1000000000)) (PreH127 : (CopyMaxState original copied finished_i mx )) (PreH128 : (retval <> 0)) (PreH129 : (original = input_values)) (PreH130 : (n = ((@Zlength Z) (original)))) (PreH131 : (1 <= n)) (PreH132 : (n <= 2000)) (PreH133 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  TT && emp 
&&
(FnPtrSpec.cmp_int.default))
|--
(  “ (DivisorScanState sorted d (i_2 + 1 ) 1 count l ) ”
  &&  emp
&&
(FnPtrSpec.cmp_int.default))
).

Definition solver_entail_wit_11_3_split_goal_1 :=
forall (input_values: (@list Z)) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z) (a_5: Z) (mx_5: Z) (all_4: Z) (q_3: Z) (z_2: Z) (d: Z) (ans_3: Z) (i_2: Z) (present: Z) (count: Z) (l: Z)  (PreH1 : ((d % ( (Znth i_2 sorted 0) ) ) <> 0)) (PreH2 : ((Znth i_2 sorted 0) = d)) (PreH3 : (i_2 < n)) (PreH4 : (a_5 <> 0)) (PreH5 : (n = ((@Zlength Z) (original)))) (PreH6 : (((@Zlength Z) (copied)) = n)) (PreH7 : (((@Zlength Z) (sorted)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : (1 <= mx_5)) (PreH11 : (mx_5 <= 1000000000)) (PreH12 : (all_4 = mx_5)) (PreH13 : (1 <= q_3)) (PreH14 : (q_3 <= 31623)) (PreH15 : ((q_3 * q_3 ) <= mx_5)) (PreH16 : ((mx_5 % ( q_3 ) ) = 0)) (PreH17 : (0 <= z_2)) (PreH18 : (z_2 < 2)) (PreH19 : (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0))) (PreH20 : (1 <= d)) (PreH21 : (d <= mx_5)) (PreH22 : (0 <= ans_3)) (PreH23 : (ans_3 <= n)) (PreH24 : (0 <= i_2)) (PreH25 : (i_2 <= n)) (PreH26 : (0 <= present)) (PreH27 : (present <= 1)) (PreH28 : (0 <= count)) (PreH29 : (count <= i_2)) (PreH30 : (1 <= l)) (PreH31 : (l <= (d + 1 ))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH33 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH34 : (CopyMaxState original copied n mx_5 )) (PreH35 : (LcmPrefixState copied n mx_5 all_4 )) (PreH36 : (Permutation copied sorted )) (PreH37 : (DivisorBestState original mx_5 q_3 z_2 ans_3 )) (PreH38 : (DivisorScanState sorted d i_2 present count l )) (PreH39 : (z < 2)) (PreH40 : (a_4 <> 0)) (PreH41 : (n = ((@Zlength Z) (original)))) (PreH42 : (((@Zlength Z) (copied)) = n)) (PreH43 : (((@Zlength Z) (sorted)) = n)) (PreH44 : (1 <= n)) (PreH45 : (n <= 2000)) (PreH46 : (1 <= mx_4)) (PreH47 : (mx_4 <= 1000000000)) (PreH48 : (all_3 = mx_4)) (PreH49 : (1 <= q_2)) (PreH50 : (q_2 <= 31623)) (PreH51 : ((q_2 * q_2 ) <= mx_4)) (PreH52 : ((mx_4 % ( q_2 ) ) = 0)) (PreH53 : (0 <= z)) (PreH54 : (z <= 2)) (PreH55 : (0 <= ans_2)) (PreH56 : (ans_2 <= n)) (PreH57 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH58 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH59 : (CopyMaxState original copied n mx_4 )) (PreH60 : (LcmPrefixState copied n mx_4 all_3 )) (PreH61 : (Permutation copied sorted )) (PreH62 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH63 : ((mx_3 % ( q ) ) = 0)) (PreH64 : ((q * q ) <= mx_3)) (PreH65 : (a_3 <> 0)) (PreH66 : (n = ((@Zlength Z) (original)))) (PreH67 : (((@Zlength Z) (copied)) = n)) (PreH68 : (((@Zlength Z) (sorted)) = n)) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : (1 <= mx_3)) (PreH72 : (mx_3 <= 1000000000)) (PreH73 : (all_2 = mx_3)) (PreH74 : (1 <= q)) (PreH75 : (q <= 31624)) (PreH76 : (0 <= ans)) (PreH77 : (ans <= n)) (PreH78 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH79 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH80 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH81 : (CopyMaxState original copied n mx_3 )) (PreH82 : (LcmPrefixState copied n mx_3 all_2 )) (PreH83 : (Permutation copied sorted )) (PreH84 : (DivisorBestState original mx_3 q 0 ans )) (PreH85 : (a_2 <> 0)) (PreH86 : (n = ((@Zlength Z) (original)))) (PreH87 : (((@Zlength Z) (copied)) = n)) (PreH88 : (((@Zlength Z) (sorted)) = n)) (PreH89 : (1 <= n)) (PreH90 : (n <= 2000)) (PreH91 : (1 <= all)) (PreH92 : (all <= 1000000000)) (PreH93 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH94 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH95 : (CopyMaxState original copied n all )) (PreH96 : (LcmPrefixState copied n all all )) (PreH97 : (Permutation copied sorted )) (PreH98 : (Permutation copied sorted )) (PreH99 : (((@Zlength Z) (sorted)) = n)) (PreH100 : (all = mx_2)) (PreH101 : (i >= n)) (PreH102 : (a_2 <> 0)) (PreH103 : (n = ((@Zlength Z) (original)))) (PreH104 : (((@Zlength Z) (copied)) = n)) (PreH105 : (1 <= n)) (PreH106 : (n <= 2000)) (PreH107 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH108 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH109 : (1 <= mx_2)) (PreH110 : (mx_2 <= 1000000000)) (PreH111 : (0 <= i)) (PreH112 : (i <= n)) (PreH113 : (1 <= all)) (PreH114 : (all <= (mx_2 + 1 ))) (PreH115 : (CopyMaxState original copied n mx_2 )) (PreH116 : (LcmPrefixState copied i mx_2 all )) (PreH117 : (finished_i >= n)) (PreH118 : (a <> 0)) (PreH119 : (n = ((@Zlength Z) (original)))) (PreH120 : (1 <= n)) (PreH121 : (n <= 2000)) (PreH122 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH123 : (0 <= finished_i)) (PreH124 : (finished_i <= n)) (PreH125 : (0 <= mx)) (PreH126 : (mx <= 1000000000)) (PreH127 : (CopyMaxState original copied finished_i mx )) (PreH128 : (retval <> 0)) (PreH129 : (original = input_values)) (PreH130 : (n = ((@Zlength Z) (original)))) (PreH131 : (1 <= n)) (PreH132 : (n <= 2000)) (PreH133 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  (DivisorScanState sorted d (i_2 + 1 ) 1 count l )
.

Definition solver_entail_wit_11_4 :=
(
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z) (a_5: Z) (mx_5: Z) (all_4: Z) (q_3: Z) (z_2: Z) (d: Z) (ans_3: Z) (i_2: Z) (present: Z) (count: Z) (l: Z)  (PreH1 : ((d % ( (Znth i_2 sorted 0) ) ) <> 0)) (PreH2 : ((Znth i_2 sorted 0) <> d)) (PreH3 : (i_2 < n)) (PreH4 : (a_5 <> 0)) (PreH5 : (n = ((@Zlength Z) (original)))) (PreH6 : (((@Zlength Z) (copied)) = n)) (PreH7 : (((@Zlength Z) (sorted)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : (1 <= mx_5)) (PreH11 : (mx_5 <= 1000000000)) (PreH12 : (all_4 = mx_5)) (PreH13 : (1 <= q_3)) (PreH14 : (q_3 <= 31623)) (PreH15 : ((q_3 * q_3 ) <= mx_5)) (PreH16 : ((mx_5 % ( q_3 ) ) = 0)) (PreH17 : (0 <= z_2)) (PreH18 : (z_2 < 2)) (PreH19 : (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0))) (PreH20 : (1 <= d)) (PreH21 : (d <= mx_5)) (PreH22 : (0 <= ans_3)) (PreH23 : (ans_3 <= n)) (PreH24 : (0 <= i_2)) (PreH25 : (i_2 <= n)) (PreH26 : (0 <= present)) (PreH27 : (present <= 1)) (PreH28 : (0 <= count)) (PreH29 : (count <= i_2)) (PreH30 : (1 <= l)) (PreH31 : (l <= (d + 1 ))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH33 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH34 : (CopyMaxState original copied n mx_5 )) (PreH35 : (LcmPrefixState copied n mx_5 all_4 )) (PreH36 : (Permutation copied sorted )) (PreH37 : (DivisorBestState original mx_5 q_3 z_2 ans_3 )) (PreH38 : (DivisorScanState sorted d i_2 present count l )) (PreH39 : (z < 2)) (PreH40 : (a_4 <> 0)) (PreH41 : (n = ((@Zlength Z) (original)))) (PreH42 : (((@Zlength Z) (copied)) = n)) (PreH43 : (((@Zlength Z) (sorted)) = n)) (PreH44 : (1 <= n)) (PreH45 : (n <= 2000)) (PreH46 : (1 <= mx_4)) (PreH47 : (mx_4 <= 1000000000)) (PreH48 : (all_3 = mx_4)) (PreH49 : (1 <= q_2)) (PreH50 : (q_2 <= 31623)) (PreH51 : ((q_2 * q_2 ) <= mx_4)) (PreH52 : ((mx_4 % ( q_2 ) ) = 0)) (PreH53 : (0 <= z)) (PreH54 : (z <= 2)) (PreH55 : (0 <= ans_2)) (PreH56 : (ans_2 <= n)) (PreH57 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH58 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH59 : (CopyMaxState original copied n mx_4 )) (PreH60 : (LcmPrefixState copied n mx_4 all_3 )) (PreH61 : (Permutation copied sorted )) (PreH62 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH63 : ((mx_3 % ( q ) ) = 0)) (PreH64 : ((q * q ) <= mx_3)) (PreH65 : (a_3 <> 0)) (PreH66 : (n = ((@Zlength Z) (original)))) (PreH67 : (((@Zlength Z) (copied)) = n)) (PreH68 : (((@Zlength Z) (sorted)) = n)) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : (1 <= mx_3)) (PreH72 : (mx_3 <= 1000000000)) (PreH73 : (all_2 = mx_3)) (PreH74 : (1 <= q)) (PreH75 : (q <= 31624)) (PreH76 : (0 <= ans)) (PreH77 : (ans <= n)) (PreH78 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH79 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH80 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH81 : (CopyMaxState original copied n mx_3 )) (PreH82 : (LcmPrefixState copied n mx_3 all_2 )) (PreH83 : (Permutation copied sorted )) (PreH84 : (DivisorBestState original mx_3 q 0 ans )) (PreH85 : (a_2 <> 0)) (PreH86 : (n = ((@Zlength Z) (original)))) (PreH87 : (((@Zlength Z) (copied)) = n)) (PreH88 : (((@Zlength Z) (sorted)) = n)) (PreH89 : (1 <= n)) (PreH90 : (n <= 2000)) (PreH91 : (1 <= all)) (PreH92 : (all <= 1000000000)) (PreH93 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH94 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH95 : (CopyMaxState original copied n all )) (PreH96 : (LcmPrefixState copied n all all )) (PreH97 : (Permutation copied sorted )) (PreH98 : (Permutation copied sorted )) (PreH99 : (((@Zlength Z) (sorted)) = n)) (PreH100 : (all = mx_2)) (PreH101 : (i >= n)) (PreH102 : (a_2 <> 0)) (PreH103 : (n = ((@Zlength Z) (original)))) (PreH104 : (((@Zlength Z) (copied)) = n)) (PreH105 : (1 <= n)) (PreH106 : (n <= 2000)) (PreH107 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH108 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH109 : (1 <= mx_2)) (PreH110 : (mx_2 <= 1000000000)) (PreH111 : (0 <= i)) (PreH112 : (i <= n)) (PreH113 : (1 <= all)) (PreH114 : (all <= (mx_2 + 1 ))) (PreH115 : (CopyMaxState original copied n mx_2 )) (PreH116 : (LcmPrefixState copied i mx_2 all )) (PreH117 : (finished_i >= n)) (PreH118 : (a <> 0)) (PreH119 : (n = ((@Zlength Z) (original)))) (PreH120 : (1 <= n)) (PreH121 : (n <= 2000)) (PreH122 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH123 : (0 <= finished_i)) (PreH124 : (finished_i <= n)) (PreH125 : (0 <= mx)) (PreH126 : (mx <= 1000000000)) (PreH127 : (CopyMaxState original copied finished_i mx )) (PreH128 : (retval <> 0)) (PreH129 : (original = input_values)) (PreH130 : (n = ((@Zlength Z) (original)))) (PreH131 : (1 <= n)) (PreH132 : (n <= 2000)) (PreH133 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  (IntArray.full a_5 n sorted )
  **  (IntArray.full input n original )
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) )
&&
(FnPtrSpec.cmp_int.default))
|--
(  “ (a_5 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= mx_5) ”
  &&  “ (mx_5 <= 1000000000) ”
  &&  “ (all_4 = mx_5) ”
  &&  “ (1 <= q_3) ”
  &&  “ (q_3 <= 31623) ”
  &&  “ ((q_3 * q_3 ) <= mx_5) ”
  &&  “ ((mx_5 % ( q_3 ) ) = 0) ”
  &&  “ (0 <= z_2) ”
  &&  “ (z_2 < 2) ”
  &&  “ (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0)) ”
  &&  “ (1 <= d) ”
  &&  “ (d <= mx_5) ”
  &&  “ (0 <= ans_3) ”
  &&  “ (ans_3 <= n) ”
  &&  “ (0 <= (i_2 + 1 )) ”
  &&  “ ((i_2 + 1 ) <= n) ”
  &&  “ (0 <= present) ”
  &&  “ (present <= 1) ”
  &&  “ (0 <= count) ”
  &&  “ (count <= (i_2 + 1 )) ”
  &&  “ (1 <= l) ”
  &&  “ (l <= (d + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n mx_5 ) ”
  &&  “ (LcmPrefixState copied n mx_5 all_4 ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (DivisorBestState original mx_5 q_3 z_2 ans_3 ) ”
  &&  “ (DivisorScanState sorted d (i_2 + 1 ) present count l ) ”
  &&  “ (z < 2) ”
  &&  “ (a_4 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= mx_4) ”
  &&  “ (mx_4 <= 1000000000) ”
  &&  “ (all_3 = mx_4) ”
  &&  “ (1 <= q_2) ”
  &&  “ (q_2 <= 31623) ”
  &&  “ ((q_2 * q_2 ) <= mx_4) ”
  &&  “ ((mx_4 % ( q_2 ) ) = 0) ”
  &&  “ (0 <= z) ”
  &&  “ (z <= 2) ”
  &&  “ (0 <= ans_2) ”
  &&  “ (ans_2 <= n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n mx_4 ) ”
  &&  “ (LcmPrefixState copied n mx_4 all_3 ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (DivisorBestState original mx_4 q_2 z ans_2 ) ”
  &&  “ ((mx_3 % ( q ) ) = 0) ”
  &&  “ ((q * q ) <= mx_3) ”
  &&  “ (a_3 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= mx_3) ”
  &&  “ (mx_3 <= 1000000000) ”
  &&  “ (all_2 = mx_3) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 31624) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= n) ”
  &&  “ (((q - 1 ) * (q - 1 ) ) <= mx_3) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n mx_3 ) ”
  &&  “ (LcmPrefixState copied n mx_3 all_2 ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (DivisorBestState original mx_3 q 0 ans ) ”
  &&  “ (a_2 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= all) ”
  &&  “ (all <= 1000000000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n all ) ”
  &&  “ (LcmPrefixState copied n all all ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (all = mx_2) ”
  &&  “ (i >= n) ”
  &&  “ (a_2 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000))) ”
  &&  “ (1 <= mx_2) ”
  &&  “ (mx_2 <= 1000000000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= all) ”
  &&  “ (all <= (mx_2 + 1 )) ”
  &&  “ (CopyMaxState original copied n mx_2 ) ”
  &&  “ (LcmPrefixState copied i mx_2 all ) ”
  &&  “ (finished_i >= n) ”
  &&  “ (a <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ (0 <= finished_i) ”
  &&  “ (finished_i <= n) ”
  &&  “ (0 <= mx) ”
  &&  “ (mx <= 1000000000) ”
  &&  “ (CopyMaxState original copied finished_i mx ) ”
  &&  “ (retval <> 0) ”
  &&  “ (original = input_values) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  (IntArray.full input n original )
  **  (IntArray.full a_5 n sorted )
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) )
&&
(FnPtrSpec.cmp_int.default))
) \/
(
forall (input_values: (@list Z)) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z) (a_5: Z) (mx_5: Z) (all_4: Z) (q_3: Z) (z_2: Z) (d: Z) (ans_3: Z) (i_2: Z) (present: Z) (count: Z) (l: Z)  (PreH1 : ((d % ( (Znth i_2 sorted 0) ) ) <> 0)) (PreH2 : ((Znth i_2 sorted 0) <> d)) (PreH3 : (i_2 < n)) (PreH4 : (a_5 <> 0)) (PreH5 : (n = ((@Zlength Z) (original)))) (PreH6 : (((@Zlength Z) (copied)) = n)) (PreH7 : (((@Zlength Z) (sorted)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : (1 <= mx_5)) (PreH11 : (mx_5 <= 1000000000)) (PreH12 : (all_4 = mx_5)) (PreH13 : (1 <= q_3)) (PreH14 : (q_3 <= 31623)) (PreH15 : ((q_3 * q_3 ) <= mx_5)) (PreH16 : ((mx_5 % ( q_3 ) ) = 0)) (PreH17 : (0 <= z_2)) (PreH18 : (z_2 < 2)) (PreH19 : (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0))) (PreH20 : (1 <= d)) (PreH21 : (d <= mx_5)) (PreH22 : (0 <= ans_3)) (PreH23 : (ans_3 <= n)) (PreH24 : (0 <= i_2)) (PreH25 : (i_2 <= n)) (PreH26 : (0 <= present)) (PreH27 : (present <= 1)) (PreH28 : (0 <= count)) (PreH29 : (count <= i_2)) (PreH30 : (1 <= l)) (PreH31 : (l <= (d + 1 ))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH33 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH34 : (CopyMaxState original copied n mx_5 )) (PreH35 : (LcmPrefixState copied n mx_5 all_4 )) (PreH36 : (Permutation copied sorted )) (PreH37 : (DivisorBestState original mx_5 q_3 z_2 ans_3 )) (PreH38 : (DivisorScanState sorted d i_2 present count l )) (PreH39 : (z < 2)) (PreH40 : (a_4 <> 0)) (PreH41 : (n = ((@Zlength Z) (original)))) (PreH42 : (((@Zlength Z) (copied)) = n)) (PreH43 : (((@Zlength Z) (sorted)) = n)) (PreH44 : (1 <= n)) (PreH45 : (n <= 2000)) (PreH46 : (1 <= mx_4)) (PreH47 : (mx_4 <= 1000000000)) (PreH48 : (all_3 = mx_4)) (PreH49 : (1 <= q_2)) (PreH50 : (q_2 <= 31623)) (PreH51 : ((q_2 * q_2 ) <= mx_4)) (PreH52 : ((mx_4 % ( q_2 ) ) = 0)) (PreH53 : (0 <= z)) (PreH54 : (z <= 2)) (PreH55 : (0 <= ans_2)) (PreH56 : (ans_2 <= n)) (PreH57 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH58 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH59 : (CopyMaxState original copied n mx_4 )) (PreH60 : (LcmPrefixState copied n mx_4 all_3 )) (PreH61 : (Permutation copied sorted )) (PreH62 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH63 : ((mx_3 % ( q ) ) = 0)) (PreH64 : ((q * q ) <= mx_3)) (PreH65 : (a_3 <> 0)) (PreH66 : (n = ((@Zlength Z) (original)))) (PreH67 : (((@Zlength Z) (copied)) = n)) (PreH68 : (((@Zlength Z) (sorted)) = n)) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : (1 <= mx_3)) (PreH72 : (mx_3 <= 1000000000)) (PreH73 : (all_2 = mx_3)) (PreH74 : (1 <= q)) (PreH75 : (q <= 31624)) (PreH76 : (0 <= ans)) (PreH77 : (ans <= n)) (PreH78 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH79 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH80 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH81 : (CopyMaxState original copied n mx_3 )) (PreH82 : (LcmPrefixState copied n mx_3 all_2 )) (PreH83 : (Permutation copied sorted )) (PreH84 : (DivisorBestState original mx_3 q 0 ans )) (PreH85 : (a_2 <> 0)) (PreH86 : (n = ((@Zlength Z) (original)))) (PreH87 : (((@Zlength Z) (copied)) = n)) (PreH88 : (((@Zlength Z) (sorted)) = n)) (PreH89 : (1 <= n)) (PreH90 : (n <= 2000)) (PreH91 : (1 <= all)) (PreH92 : (all <= 1000000000)) (PreH93 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH94 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH95 : (CopyMaxState original copied n all )) (PreH96 : (LcmPrefixState copied n all all )) (PreH97 : (Permutation copied sorted )) (PreH98 : (Permutation copied sorted )) (PreH99 : (((@Zlength Z) (sorted)) = n)) (PreH100 : (all = mx_2)) (PreH101 : (i >= n)) (PreH102 : (a_2 <> 0)) (PreH103 : (n = ((@Zlength Z) (original)))) (PreH104 : (((@Zlength Z) (copied)) = n)) (PreH105 : (1 <= n)) (PreH106 : (n <= 2000)) (PreH107 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH108 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH109 : (1 <= mx_2)) (PreH110 : (mx_2 <= 1000000000)) (PreH111 : (0 <= i)) (PreH112 : (i <= n)) (PreH113 : (1 <= all)) (PreH114 : (all <= (mx_2 + 1 ))) (PreH115 : (CopyMaxState original copied n mx_2 )) (PreH116 : (LcmPrefixState copied i mx_2 all )) (PreH117 : (finished_i >= n)) (PreH118 : (a <> 0)) (PreH119 : (n = ((@Zlength Z) (original)))) (PreH120 : (1 <= n)) (PreH121 : (n <= 2000)) (PreH122 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH123 : (0 <= finished_i)) (PreH124 : (finished_i <= n)) (PreH125 : (0 <= mx)) (PreH126 : (mx <= 1000000000)) (PreH127 : (CopyMaxState original copied finished_i mx )) (PreH128 : (retval <> 0)) (PreH129 : (original = input_values)) (PreH130 : (n = ((@Zlength Z) (original)))) (PreH131 : (1 <= n)) (PreH132 : (n <= 2000)) (PreH133 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  TT && emp 
&&
(FnPtrSpec.cmp_int.default))
|--
(  “ (DivisorScanState sorted d (i_2 + 1 ) present count l ) ”
  &&  emp
&&
(FnPtrSpec.cmp_int.default))
).

Definition solver_entail_wit_11_4_split_goal_1 :=
forall (input_values: (@list Z)) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z) (a_5: Z) (mx_5: Z) (all_4: Z) (q_3: Z) (z_2: Z) (d: Z) (ans_3: Z) (i_2: Z) (present: Z) (count: Z) (l: Z)  (PreH1 : ((d % ( (Znth i_2 sorted 0) ) ) <> 0)) (PreH2 : ((Znth i_2 sorted 0) <> d)) (PreH3 : (i_2 < n)) (PreH4 : (a_5 <> 0)) (PreH5 : (n = ((@Zlength Z) (original)))) (PreH6 : (((@Zlength Z) (copied)) = n)) (PreH7 : (((@Zlength Z) (sorted)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : (1 <= mx_5)) (PreH11 : (mx_5 <= 1000000000)) (PreH12 : (all_4 = mx_5)) (PreH13 : (1 <= q_3)) (PreH14 : (q_3 <= 31623)) (PreH15 : ((q_3 * q_3 ) <= mx_5)) (PreH16 : ((mx_5 % ( q_3 ) ) = 0)) (PreH17 : (0 <= z_2)) (PreH18 : (z_2 < 2)) (PreH19 : (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0))) (PreH20 : (1 <= d)) (PreH21 : (d <= mx_5)) (PreH22 : (0 <= ans_3)) (PreH23 : (ans_3 <= n)) (PreH24 : (0 <= i_2)) (PreH25 : (i_2 <= n)) (PreH26 : (0 <= present)) (PreH27 : (present <= 1)) (PreH28 : (0 <= count)) (PreH29 : (count <= i_2)) (PreH30 : (1 <= l)) (PreH31 : (l <= (d + 1 ))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH33 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH34 : (CopyMaxState original copied n mx_5 )) (PreH35 : (LcmPrefixState copied n mx_5 all_4 )) (PreH36 : (Permutation copied sorted )) (PreH37 : (DivisorBestState original mx_5 q_3 z_2 ans_3 )) (PreH38 : (DivisorScanState sorted d i_2 present count l )) (PreH39 : (z < 2)) (PreH40 : (a_4 <> 0)) (PreH41 : (n = ((@Zlength Z) (original)))) (PreH42 : (((@Zlength Z) (copied)) = n)) (PreH43 : (((@Zlength Z) (sorted)) = n)) (PreH44 : (1 <= n)) (PreH45 : (n <= 2000)) (PreH46 : (1 <= mx_4)) (PreH47 : (mx_4 <= 1000000000)) (PreH48 : (all_3 = mx_4)) (PreH49 : (1 <= q_2)) (PreH50 : (q_2 <= 31623)) (PreH51 : ((q_2 * q_2 ) <= mx_4)) (PreH52 : ((mx_4 % ( q_2 ) ) = 0)) (PreH53 : (0 <= z)) (PreH54 : (z <= 2)) (PreH55 : (0 <= ans_2)) (PreH56 : (ans_2 <= n)) (PreH57 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH58 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH59 : (CopyMaxState original copied n mx_4 )) (PreH60 : (LcmPrefixState copied n mx_4 all_3 )) (PreH61 : (Permutation copied sorted )) (PreH62 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH63 : ((mx_3 % ( q ) ) = 0)) (PreH64 : ((q * q ) <= mx_3)) (PreH65 : (a_3 <> 0)) (PreH66 : (n = ((@Zlength Z) (original)))) (PreH67 : (((@Zlength Z) (copied)) = n)) (PreH68 : (((@Zlength Z) (sorted)) = n)) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : (1 <= mx_3)) (PreH72 : (mx_3 <= 1000000000)) (PreH73 : (all_2 = mx_3)) (PreH74 : (1 <= q)) (PreH75 : (q <= 31624)) (PreH76 : (0 <= ans)) (PreH77 : (ans <= n)) (PreH78 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH79 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH80 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH81 : (CopyMaxState original copied n mx_3 )) (PreH82 : (LcmPrefixState copied n mx_3 all_2 )) (PreH83 : (Permutation copied sorted )) (PreH84 : (DivisorBestState original mx_3 q 0 ans )) (PreH85 : (a_2 <> 0)) (PreH86 : (n = ((@Zlength Z) (original)))) (PreH87 : (((@Zlength Z) (copied)) = n)) (PreH88 : (((@Zlength Z) (sorted)) = n)) (PreH89 : (1 <= n)) (PreH90 : (n <= 2000)) (PreH91 : (1 <= all)) (PreH92 : (all <= 1000000000)) (PreH93 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH94 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH95 : (CopyMaxState original copied n all )) (PreH96 : (LcmPrefixState copied n all all )) (PreH97 : (Permutation copied sorted )) (PreH98 : (Permutation copied sorted )) (PreH99 : (((@Zlength Z) (sorted)) = n)) (PreH100 : (all = mx_2)) (PreH101 : (i >= n)) (PreH102 : (a_2 <> 0)) (PreH103 : (n = ((@Zlength Z) (original)))) (PreH104 : (((@Zlength Z) (copied)) = n)) (PreH105 : (1 <= n)) (PreH106 : (n <= 2000)) (PreH107 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH108 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH109 : (1 <= mx_2)) (PreH110 : (mx_2 <= 1000000000)) (PreH111 : (0 <= i)) (PreH112 : (i <= n)) (PreH113 : (1 <= all)) (PreH114 : (all <= (mx_2 + 1 ))) (PreH115 : (CopyMaxState original copied n mx_2 )) (PreH116 : (LcmPrefixState copied i mx_2 all )) (PreH117 : (finished_i >= n)) (PreH118 : (a <> 0)) (PreH119 : (n = ((@Zlength Z) (original)))) (PreH120 : (1 <= n)) (PreH121 : (n <= 2000)) (PreH122 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH123 : (0 <= finished_i)) (PreH124 : (finished_i <= n)) (PreH125 : (0 <= mx)) (PreH126 : (mx <= 1000000000)) (PreH127 : (CopyMaxState original copied finished_i mx )) (PreH128 : (retval <> 0)) (PreH129 : (original = input_values)) (PreH130 : (n = ((@Zlength Z) (original)))) (PreH131 : (1 <= n)) (PreH132 : (n <= 2000)) (PreH133 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  (DivisorScanState sorted d (i_2 + 1 ) present count l )
.

Definition solver_entail_wit_12_1 :=
(
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z) (a_5: Z) (mx_5: Z) (all_4: Z) (q_3: Z) (z_2: Z) (d: Z) (ans_3: Z) (i_2: Z) (present: Z) (count: Z) (l: Z)  (PreH1 : (count > ans_3)) (PreH2 : (l = d)) (PreH3 : (present = 0)) (PreH4 : (i_2 >= n)) (PreH5 : (a_5 <> 0)) (PreH6 : (n = ((@Zlength Z) (original)))) (PreH7 : (((@Zlength Z) (copied)) = n)) (PreH8 : (((@Zlength Z) (sorted)) = n)) (PreH9 : (1 <= n)) (PreH10 : (n <= 2000)) (PreH11 : (1 <= mx_5)) (PreH12 : (mx_5 <= 1000000000)) (PreH13 : (all_4 = mx_5)) (PreH14 : (1 <= q_3)) (PreH15 : (q_3 <= 31623)) (PreH16 : ((q_3 * q_3 ) <= mx_5)) (PreH17 : ((mx_5 % ( q_3 ) ) = 0)) (PreH18 : (0 <= z_2)) (PreH19 : (z_2 < 2)) (PreH20 : (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0))) (PreH21 : (1 <= d)) (PreH22 : (d <= mx_5)) (PreH23 : (0 <= ans_3)) (PreH24 : (ans_3 <= n)) (PreH25 : (0 <= i_2)) (PreH26 : (i_2 <= n)) (PreH27 : (0 <= present)) (PreH28 : (present <= 1)) (PreH29 : (0 <= count)) (PreH30 : (count <= i_2)) (PreH31 : (1 <= l)) (PreH32 : (l <= (d + 1 ))) (PreH33 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH34 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH35 : (CopyMaxState original copied n mx_5 )) (PreH36 : (LcmPrefixState copied n mx_5 all_4 )) (PreH37 : (Permutation copied sorted )) (PreH38 : (DivisorBestState original mx_5 q_3 z_2 ans_3 )) (PreH39 : (DivisorScanState sorted d i_2 present count l )) (PreH40 : (z < 2)) (PreH41 : (a_4 <> 0)) (PreH42 : (n = ((@Zlength Z) (original)))) (PreH43 : (((@Zlength Z) (copied)) = n)) (PreH44 : (((@Zlength Z) (sorted)) = n)) (PreH45 : (1 <= n)) (PreH46 : (n <= 2000)) (PreH47 : (1 <= mx_4)) (PreH48 : (mx_4 <= 1000000000)) (PreH49 : (all_3 = mx_4)) (PreH50 : (1 <= q_2)) (PreH51 : (q_2 <= 31623)) (PreH52 : ((q_2 * q_2 ) <= mx_4)) (PreH53 : ((mx_4 % ( q_2 ) ) = 0)) (PreH54 : (0 <= z)) (PreH55 : (z <= 2)) (PreH56 : (0 <= ans_2)) (PreH57 : (ans_2 <= n)) (PreH58 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH59 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH60 : (CopyMaxState original copied n mx_4 )) (PreH61 : (LcmPrefixState copied n mx_4 all_3 )) (PreH62 : (Permutation copied sorted )) (PreH63 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH64 : ((mx_3 % ( q ) ) = 0)) (PreH65 : ((q * q ) <= mx_3)) (PreH66 : (a_3 <> 0)) (PreH67 : (n = ((@Zlength Z) (original)))) (PreH68 : (((@Zlength Z) (copied)) = n)) (PreH69 : (((@Zlength Z) (sorted)) = n)) (PreH70 : (1 <= n)) (PreH71 : (n <= 2000)) (PreH72 : (1 <= mx_3)) (PreH73 : (mx_3 <= 1000000000)) (PreH74 : (all_2 = mx_3)) (PreH75 : (1 <= q)) (PreH76 : (q <= 31624)) (PreH77 : (0 <= ans)) (PreH78 : (ans <= n)) (PreH79 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH80 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH81 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH82 : (CopyMaxState original copied n mx_3 )) (PreH83 : (LcmPrefixState copied n mx_3 all_2 )) (PreH84 : (Permutation copied sorted )) (PreH85 : (DivisorBestState original mx_3 q 0 ans )) (PreH86 : (a_2 <> 0)) (PreH87 : (n = ((@Zlength Z) (original)))) (PreH88 : (((@Zlength Z) (copied)) = n)) (PreH89 : (((@Zlength Z) (sorted)) = n)) (PreH90 : (1 <= n)) (PreH91 : (n <= 2000)) (PreH92 : (1 <= all)) (PreH93 : (all <= 1000000000)) (PreH94 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH95 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH96 : (CopyMaxState original copied n all )) (PreH97 : (LcmPrefixState copied n all all )) (PreH98 : (Permutation copied sorted )) (PreH99 : (Permutation copied sorted )) (PreH100 : (((@Zlength Z) (sorted)) = n)) (PreH101 : (all = mx_2)) (PreH102 : (i >= n)) (PreH103 : (a_2 <> 0)) (PreH104 : (n = ((@Zlength Z) (original)))) (PreH105 : (((@Zlength Z) (copied)) = n)) (PreH106 : (1 <= n)) (PreH107 : (n <= 2000)) (PreH108 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH109 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH110 : (1 <= mx_2)) (PreH111 : (mx_2 <= 1000000000)) (PreH112 : (0 <= i)) (PreH113 : (i <= n)) (PreH114 : (1 <= all)) (PreH115 : (all <= (mx_2 + 1 ))) (PreH116 : (CopyMaxState original copied n mx_2 )) (PreH117 : (LcmPrefixState copied i mx_2 all )) (PreH118 : (finished_i >= n)) (PreH119 : (a <> 0)) (PreH120 : (n = ((@Zlength Z) (original)))) (PreH121 : (1 <= n)) (PreH122 : (n <= 2000)) (PreH123 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH124 : (0 <= finished_i)) (PreH125 : (finished_i <= n)) (PreH126 : (0 <= mx)) (PreH127 : (mx <= 1000000000)) (PreH128 : (CopyMaxState original copied finished_i mx )) (PreH129 : (retval <> 0)) (PreH130 : (original = input_values)) (PreH131 : (n = ((@Zlength Z) (original)))) (PreH132 : (1 <= n)) (PreH133 : (n <= 2000)) (PreH134 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  (IntArray.full input n original )
  **  (IntArray.full a_5 n sorted )
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) )
&&
(FnPtrSpec.cmp_int.default))
|--
(  “ (a_5 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= mx_5) ”
  &&  “ (mx_5 <= 1000000000) ”
  &&  “ (all_4 = mx_5) ”
  &&  “ (1 <= q_3) ”
  &&  “ (q_3 <= 31623) ”
  &&  “ ((q_3 * q_3 ) <= mx_5) ”
  &&  “ ((mx_5 % ( q_3 ) ) = 0) ”
  &&  “ (0 <= (z_2 + 1 )) ”
  &&  “ ((z_2 + 1 ) <= 2) ”
  &&  “ (0 <= count) ”
  &&  “ (count <= n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n mx_5 ) ”
  &&  “ (LcmPrefixState copied n mx_5 all_4 ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (DivisorBestState original mx_5 q_3 (z_2 + 1 ) count ) ”
  &&  “ ((mx_3 % ( q ) ) = 0) ”
  &&  “ ((q * q ) <= mx_3) ”
  &&  “ (a_3 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= mx_3) ”
  &&  “ (mx_3 <= 1000000000) ”
  &&  “ (all_2 = mx_3) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 31624) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= n) ”
  &&  “ (((q - 1 ) * (q - 1 ) ) <= mx_3) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n mx_3 ) ”
  &&  “ (LcmPrefixState copied n mx_3 all_2 ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (DivisorBestState original mx_3 q 0 ans ) ”
  &&  “ (a_2 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= all) ”
  &&  “ (all <= 1000000000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n all ) ”
  &&  “ (LcmPrefixState copied n all all ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (all = mx_2) ”
  &&  “ (i >= n) ”
  &&  “ (a_2 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000))) ”
  &&  “ (1 <= mx_2) ”
  &&  “ (mx_2 <= 1000000000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= all) ”
  &&  “ (all <= (mx_2 + 1 )) ”
  &&  “ (CopyMaxState original copied n mx_2 ) ”
  &&  “ (LcmPrefixState copied i mx_2 all ) ”
  &&  “ (finished_i >= n) ”
  &&  “ (a <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ (0 <= finished_i) ”
  &&  “ (finished_i <= n) ”
  &&  “ (0 <= mx) ”
  &&  “ (mx <= 1000000000) ”
  &&  “ (CopyMaxState original copied finished_i mx ) ”
  &&  “ (retval <> 0) ”
  &&  “ (original = input_values) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  (IntArray.full input n original )
  **  (IntArray.full a_5 n sorted )
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) )
&&
(FnPtrSpec.cmp_int.default))
) \/
(
forall (input_values: (@list Z)) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z) (a_5: Z) (mx_5: Z) (all_4: Z) (q_3: Z) (z_2: Z) (d: Z) (ans_3: Z) (i_2: Z) (present: Z) (count: Z) (l: Z)  (PreH1 : (count > ans_3)) (PreH2 : (l = d)) (PreH3 : (present = 0)) (PreH4 : (i_2 >= n)) (PreH5 : (a_5 <> 0)) (PreH6 : (n = ((@Zlength Z) (original)))) (PreH7 : (((@Zlength Z) (copied)) = n)) (PreH8 : (((@Zlength Z) (sorted)) = n)) (PreH9 : (1 <= n)) (PreH10 : (n <= 2000)) (PreH11 : (1 <= mx_5)) (PreH12 : (mx_5 <= 1000000000)) (PreH13 : (all_4 = mx_5)) (PreH14 : (1 <= q_3)) (PreH15 : (q_3 <= 31623)) (PreH16 : ((q_3 * q_3 ) <= mx_5)) (PreH17 : ((mx_5 % ( q_3 ) ) = 0)) (PreH18 : (0 <= z_2)) (PreH19 : (z_2 < 2)) (PreH20 : (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0))) (PreH21 : (1 <= d)) (PreH22 : (d <= mx_5)) (PreH23 : (0 <= ans_3)) (PreH24 : (ans_3 <= n)) (PreH25 : (0 <= i_2)) (PreH26 : (i_2 <= n)) (PreH27 : (0 <= present)) (PreH28 : (present <= 1)) (PreH29 : (0 <= count)) (PreH30 : (count <= i_2)) (PreH31 : (1 <= l)) (PreH32 : (l <= (d + 1 ))) (PreH33 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH34 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH35 : (CopyMaxState original copied n mx_5 )) (PreH36 : (LcmPrefixState copied n mx_5 all_4 )) (PreH37 : (Permutation copied sorted )) (PreH38 : (DivisorBestState original mx_5 q_3 z_2 ans_3 )) (PreH39 : (DivisorScanState sorted d i_2 present count l )) (PreH40 : (z < 2)) (PreH41 : (a_4 <> 0)) (PreH42 : (n = ((@Zlength Z) (original)))) (PreH43 : (((@Zlength Z) (copied)) = n)) (PreH44 : (((@Zlength Z) (sorted)) = n)) (PreH45 : (1 <= n)) (PreH46 : (n <= 2000)) (PreH47 : (1 <= mx_4)) (PreH48 : (mx_4 <= 1000000000)) (PreH49 : (all_3 = mx_4)) (PreH50 : (1 <= q_2)) (PreH51 : (q_2 <= 31623)) (PreH52 : ((q_2 * q_2 ) <= mx_4)) (PreH53 : ((mx_4 % ( q_2 ) ) = 0)) (PreH54 : (0 <= z)) (PreH55 : (z <= 2)) (PreH56 : (0 <= ans_2)) (PreH57 : (ans_2 <= n)) (PreH58 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH59 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH60 : (CopyMaxState original copied n mx_4 )) (PreH61 : (LcmPrefixState copied n mx_4 all_3 )) (PreH62 : (Permutation copied sorted )) (PreH63 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH64 : ((mx_3 % ( q ) ) = 0)) (PreH65 : ((q * q ) <= mx_3)) (PreH66 : (a_3 <> 0)) (PreH67 : (n = ((@Zlength Z) (original)))) (PreH68 : (((@Zlength Z) (copied)) = n)) (PreH69 : (((@Zlength Z) (sorted)) = n)) (PreH70 : (1 <= n)) (PreH71 : (n <= 2000)) (PreH72 : (1 <= mx_3)) (PreH73 : (mx_3 <= 1000000000)) (PreH74 : (all_2 = mx_3)) (PreH75 : (1 <= q)) (PreH76 : (q <= 31624)) (PreH77 : (0 <= ans)) (PreH78 : (ans <= n)) (PreH79 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH80 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH81 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH82 : (CopyMaxState original copied n mx_3 )) (PreH83 : (LcmPrefixState copied n mx_3 all_2 )) (PreH84 : (Permutation copied sorted )) (PreH85 : (DivisorBestState original mx_3 q 0 ans )) (PreH86 : (a_2 <> 0)) (PreH87 : (n = ((@Zlength Z) (original)))) (PreH88 : (((@Zlength Z) (copied)) = n)) (PreH89 : (((@Zlength Z) (sorted)) = n)) (PreH90 : (1 <= n)) (PreH91 : (n <= 2000)) (PreH92 : (1 <= all)) (PreH93 : (all <= 1000000000)) (PreH94 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH95 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH96 : (CopyMaxState original copied n all )) (PreH97 : (LcmPrefixState copied n all all )) (PreH98 : (Permutation copied sorted )) (PreH99 : (Permutation copied sorted )) (PreH100 : (((@Zlength Z) (sorted)) = n)) (PreH101 : (all = mx_2)) (PreH102 : (i >= n)) (PreH103 : (a_2 <> 0)) (PreH104 : (n = ((@Zlength Z) (original)))) (PreH105 : (((@Zlength Z) (copied)) = n)) (PreH106 : (1 <= n)) (PreH107 : (n <= 2000)) (PreH108 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH109 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH110 : (1 <= mx_2)) (PreH111 : (mx_2 <= 1000000000)) (PreH112 : (0 <= i)) (PreH113 : (i <= n)) (PreH114 : (1 <= all)) (PreH115 : (all <= (mx_2 + 1 ))) (PreH116 : (CopyMaxState original copied n mx_2 )) (PreH117 : (LcmPrefixState copied i mx_2 all )) (PreH118 : (finished_i >= n)) (PreH119 : (a <> 0)) (PreH120 : (n = ((@Zlength Z) (original)))) (PreH121 : (1 <= n)) (PreH122 : (n <= 2000)) (PreH123 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH124 : (0 <= finished_i)) (PreH125 : (finished_i <= n)) (PreH126 : (0 <= mx)) (PreH127 : (mx <= 1000000000)) (PreH128 : (CopyMaxState original copied finished_i mx )) (PreH129 : (retval <> 0)) (PreH130 : (original = input_values)) (PreH131 : (n = ((@Zlength Z) (original)))) (PreH132 : (1 <= n)) (PreH133 : (n <= 2000)) (PreH134 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  TT && emp 
&&
(FnPtrSpec.cmp_int.default))
|--
(  “ (DivisorBestState input_values mx_5 q_3 (z_2 + 1 ) count ) ”
  &&  emp
&&
(FnPtrSpec.cmp_int.default))
).

Definition solver_entail_wit_12_1_split_goal_1 :=
forall (input_values: (@list Z)) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z) (a_5: Z) (mx_5: Z) (all_4: Z) (q_3: Z) (z_2: Z) (d: Z) (ans_3: Z) (i_2: Z) (present: Z) (count: Z) (l: Z)  (PreH1 : (count > ans_3)) (PreH2 : (l = d)) (PreH3 : (present = 0)) (PreH4 : (i_2 >= n)) (PreH5 : (a_5 <> 0)) (PreH6 : (n = ((@Zlength Z) (original)))) (PreH7 : (((@Zlength Z) (copied)) = n)) (PreH8 : (((@Zlength Z) (sorted)) = n)) (PreH9 : (1 <= n)) (PreH10 : (n <= 2000)) (PreH11 : (1 <= mx_5)) (PreH12 : (mx_5 <= 1000000000)) (PreH13 : (all_4 = mx_5)) (PreH14 : (1 <= q_3)) (PreH15 : (q_3 <= 31623)) (PreH16 : ((q_3 * q_3 ) <= mx_5)) (PreH17 : ((mx_5 % ( q_3 ) ) = 0)) (PreH18 : (0 <= z_2)) (PreH19 : (z_2 < 2)) (PreH20 : (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0))) (PreH21 : (1 <= d)) (PreH22 : (d <= mx_5)) (PreH23 : (0 <= ans_3)) (PreH24 : (ans_3 <= n)) (PreH25 : (0 <= i_2)) (PreH26 : (i_2 <= n)) (PreH27 : (0 <= present)) (PreH28 : (present <= 1)) (PreH29 : (0 <= count)) (PreH30 : (count <= i_2)) (PreH31 : (1 <= l)) (PreH32 : (l <= (d + 1 ))) (PreH33 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH34 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH35 : (CopyMaxState original copied n mx_5 )) (PreH36 : (LcmPrefixState copied n mx_5 all_4 )) (PreH37 : (Permutation copied sorted )) (PreH38 : (DivisorBestState original mx_5 q_3 z_2 ans_3 )) (PreH39 : (DivisorScanState sorted d i_2 present count l )) (PreH40 : (z < 2)) (PreH41 : (a_4 <> 0)) (PreH42 : (n = ((@Zlength Z) (original)))) (PreH43 : (((@Zlength Z) (copied)) = n)) (PreH44 : (((@Zlength Z) (sorted)) = n)) (PreH45 : (1 <= n)) (PreH46 : (n <= 2000)) (PreH47 : (1 <= mx_4)) (PreH48 : (mx_4 <= 1000000000)) (PreH49 : (all_3 = mx_4)) (PreH50 : (1 <= q_2)) (PreH51 : (q_2 <= 31623)) (PreH52 : ((q_2 * q_2 ) <= mx_4)) (PreH53 : ((mx_4 % ( q_2 ) ) = 0)) (PreH54 : (0 <= z)) (PreH55 : (z <= 2)) (PreH56 : (0 <= ans_2)) (PreH57 : (ans_2 <= n)) (PreH58 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH59 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH60 : (CopyMaxState original copied n mx_4 )) (PreH61 : (LcmPrefixState copied n mx_4 all_3 )) (PreH62 : (Permutation copied sorted )) (PreH63 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH64 : ((mx_3 % ( q ) ) = 0)) (PreH65 : ((q * q ) <= mx_3)) (PreH66 : (a_3 <> 0)) (PreH67 : (n = ((@Zlength Z) (original)))) (PreH68 : (((@Zlength Z) (copied)) = n)) (PreH69 : (((@Zlength Z) (sorted)) = n)) (PreH70 : (1 <= n)) (PreH71 : (n <= 2000)) (PreH72 : (1 <= mx_3)) (PreH73 : (mx_3 <= 1000000000)) (PreH74 : (all_2 = mx_3)) (PreH75 : (1 <= q)) (PreH76 : (q <= 31624)) (PreH77 : (0 <= ans)) (PreH78 : (ans <= n)) (PreH79 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH80 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH81 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH82 : (CopyMaxState original copied n mx_3 )) (PreH83 : (LcmPrefixState copied n mx_3 all_2 )) (PreH84 : (Permutation copied sorted )) (PreH85 : (DivisorBestState original mx_3 q 0 ans )) (PreH86 : (a_2 <> 0)) (PreH87 : (n = ((@Zlength Z) (original)))) (PreH88 : (((@Zlength Z) (copied)) = n)) (PreH89 : (((@Zlength Z) (sorted)) = n)) (PreH90 : (1 <= n)) (PreH91 : (n <= 2000)) (PreH92 : (1 <= all)) (PreH93 : (all <= 1000000000)) (PreH94 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH95 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH96 : (CopyMaxState original copied n all )) (PreH97 : (LcmPrefixState copied n all all )) (PreH98 : (Permutation copied sorted )) (PreH99 : (Permutation copied sorted )) (PreH100 : (((@Zlength Z) (sorted)) = n)) (PreH101 : (all = mx_2)) (PreH102 : (i >= n)) (PreH103 : (a_2 <> 0)) (PreH104 : (n = ((@Zlength Z) (original)))) (PreH105 : (((@Zlength Z) (copied)) = n)) (PreH106 : (1 <= n)) (PreH107 : (n <= 2000)) (PreH108 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH109 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH110 : (1 <= mx_2)) (PreH111 : (mx_2 <= 1000000000)) (PreH112 : (0 <= i)) (PreH113 : (i <= n)) (PreH114 : (1 <= all)) (PreH115 : (all <= (mx_2 + 1 ))) (PreH116 : (CopyMaxState original copied n mx_2 )) (PreH117 : (LcmPrefixState copied i mx_2 all )) (PreH118 : (finished_i >= n)) (PreH119 : (a <> 0)) (PreH120 : (n = ((@Zlength Z) (original)))) (PreH121 : (1 <= n)) (PreH122 : (n <= 2000)) (PreH123 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH124 : (0 <= finished_i)) (PreH125 : (finished_i <= n)) (PreH126 : (0 <= mx)) (PreH127 : (mx <= 1000000000)) (PreH128 : (CopyMaxState original copied finished_i mx )) (PreH129 : (retval <> 0)) (PreH130 : (original = input_values)) (PreH131 : (n = ((@Zlength Z) (original)))) (PreH132 : (1 <= n)) (PreH133 : (n <= 2000)) (PreH134 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  (DivisorBestState input_values mx_5 q_3 (z_2 + 1 ) count )
.

Definition solver_entail_wit_12_2 :=
(
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z) (a_5: Z) (mx_5: Z) (all_4: Z) (q_3: Z) (z_2: Z) (d: Z) (ans_3: Z) (i_2: Z) (present: Z) (count: Z) (l: Z)  (PreH1 : (l <> d)) (PreH2 : (present = 0)) (PreH3 : (i_2 >= n)) (PreH4 : (a_5 <> 0)) (PreH5 : (n = ((@Zlength Z) (original)))) (PreH6 : (((@Zlength Z) (copied)) = n)) (PreH7 : (((@Zlength Z) (sorted)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : (1 <= mx_5)) (PreH11 : (mx_5 <= 1000000000)) (PreH12 : (all_4 = mx_5)) (PreH13 : (1 <= q_3)) (PreH14 : (q_3 <= 31623)) (PreH15 : ((q_3 * q_3 ) <= mx_5)) (PreH16 : ((mx_5 % ( q_3 ) ) = 0)) (PreH17 : (0 <= z_2)) (PreH18 : (z_2 < 2)) (PreH19 : (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0))) (PreH20 : (1 <= d)) (PreH21 : (d <= mx_5)) (PreH22 : (0 <= ans_3)) (PreH23 : (ans_3 <= n)) (PreH24 : (0 <= i_2)) (PreH25 : (i_2 <= n)) (PreH26 : (0 <= present)) (PreH27 : (present <= 1)) (PreH28 : (0 <= count)) (PreH29 : (count <= i_2)) (PreH30 : (1 <= l)) (PreH31 : (l <= (d + 1 ))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH33 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH34 : (CopyMaxState original copied n mx_5 )) (PreH35 : (LcmPrefixState copied n mx_5 all_4 )) (PreH36 : (Permutation copied sorted )) (PreH37 : (DivisorBestState original mx_5 q_3 z_2 ans_3 )) (PreH38 : (DivisorScanState sorted d i_2 present count l )) (PreH39 : (z < 2)) (PreH40 : (a_4 <> 0)) (PreH41 : (n = ((@Zlength Z) (original)))) (PreH42 : (((@Zlength Z) (copied)) = n)) (PreH43 : (((@Zlength Z) (sorted)) = n)) (PreH44 : (1 <= n)) (PreH45 : (n <= 2000)) (PreH46 : (1 <= mx_4)) (PreH47 : (mx_4 <= 1000000000)) (PreH48 : (all_3 = mx_4)) (PreH49 : (1 <= q_2)) (PreH50 : (q_2 <= 31623)) (PreH51 : ((q_2 * q_2 ) <= mx_4)) (PreH52 : ((mx_4 % ( q_2 ) ) = 0)) (PreH53 : (0 <= z)) (PreH54 : (z <= 2)) (PreH55 : (0 <= ans_2)) (PreH56 : (ans_2 <= n)) (PreH57 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH58 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH59 : (CopyMaxState original copied n mx_4 )) (PreH60 : (LcmPrefixState copied n mx_4 all_3 )) (PreH61 : (Permutation copied sorted )) (PreH62 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH63 : ((mx_3 % ( q ) ) = 0)) (PreH64 : ((q * q ) <= mx_3)) (PreH65 : (a_3 <> 0)) (PreH66 : (n = ((@Zlength Z) (original)))) (PreH67 : (((@Zlength Z) (copied)) = n)) (PreH68 : (((@Zlength Z) (sorted)) = n)) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : (1 <= mx_3)) (PreH72 : (mx_3 <= 1000000000)) (PreH73 : (all_2 = mx_3)) (PreH74 : (1 <= q)) (PreH75 : (q <= 31624)) (PreH76 : (0 <= ans)) (PreH77 : (ans <= n)) (PreH78 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH79 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH80 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH81 : (CopyMaxState original copied n mx_3 )) (PreH82 : (LcmPrefixState copied n mx_3 all_2 )) (PreH83 : (Permutation copied sorted )) (PreH84 : (DivisorBestState original mx_3 q 0 ans )) (PreH85 : (a_2 <> 0)) (PreH86 : (n = ((@Zlength Z) (original)))) (PreH87 : (((@Zlength Z) (copied)) = n)) (PreH88 : (((@Zlength Z) (sorted)) = n)) (PreH89 : (1 <= n)) (PreH90 : (n <= 2000)) (PreH91 : (1 <= all)) (PreH92 : (all <= 1000000000)) (PreH93 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH94 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH95 : (CopyMaxState original copied n all )) (PreH96 : (LcmPrefixState copied n all all )) (PreH97 : (Permutation copied sorted )) (PreH98 : (Permutation copied sorted )) (PreH99 : (((@Zlength Z) (sorted)) = n)) (PreH100 : (all = mx_2)) (PreH101 : (i >= n)) (PreH102 : (a_2 <> 0)) (PreH103 : (n = ((@Zlength Z) (original)))) (PreH104 : (((@Zlength Z) (copied)) = n)) (PreH105 : (1 <= n)) (PreH106 : (n <= 2000)) (PreH107 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH108 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH109 : (1 <= mx_2)) (PreH110 : (mx_2 <= 1000000000)) (PreH111 : (0 <= i)) (PreH112 : (i <= n)) (PreH113 : (1 <= all)) (PreH114 : (all <= (mx_2 + 1 ))) (PreH115 : (CopyMaxState original copied n mx_2 )) (PreH116 : (LcmPrefixState copied i mx_2 all )) (PreH117 : (finished_i >= n)) (PreH118 : (a <> 0)) (PreH119 : (n = ((@Zlength Z) (original)))) (PreH120 : (1 <= n)) (PreH121 : (n <= 2000)) (PreH122 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH123 : (0 <= finished_i)) (PreH124 : (finished_i <= n)) (PreH125 : (0 <= mx)) (PreH126 : (mx <= 1000000000)) (PreH127 : (CopyMaxState original copied finished_i mx )) (PreH128 : (retval <> 0)) (PreH129 : (original = input_values)) (PreH130 : (n = ((@Zlength Z) (original)))) (PreH131 : (1 <= n)) (PreH132 : (n <= 2000)) (PreH133 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  (IntArray.full input n original )
  **  (IntArray.full a_5 n sorted )
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) )
&&
(FnPtrSpec.cmp_int.default))
|--
(  “ (a_5 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= mx_5) ”
  &&  “ (mx_5 <= 1000000000) ”
  &&  “ (all_4 = mx_5) ”
  &&  “ (1 <= q_3) ”
  &&  “ (q_3 <= 31623) ”
  &&  “ ((q_3 * q_3 ) <= mx_5) ”
  &&  “ ((mx_5 % ( q_3 ) ) = 0) ”
  &&  “ (0 <= (z_2 + 1 )) ”
  &&  “ ((z_2 + 1 ) <= 2) ”
  &&  “ (0 <= ans_3) ”
  &&  “ (ans_3 <= n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n mx_5 ) ”
  &&  “ (LcmPrefixState copied n mx_5 all_4 ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (DivisorBestState original mx_5 q_3 (z_2 + 1 ) ans_3 ) ”
  &&  “ ((mx_3 % ( q ) ) = 0) ”
  &&  “ ((q * q ) <= mx_3) ”
  &&  “ (a_3 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= mx_3) ”
  &&  “ (mx_3 <= 1000000000) ”
  &&  “ (all_2 = mx_3) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 31624) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= n) ”
  &&  “ (((q - 1 ) * (q - 1 ) ) <= mx_3) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n mx_3 ) ”
  &&  “ (LcmPrefixState copied n mx_3 all_2 ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (DivisorBestState original mx_3 q 0 ans ) ”
  &&  “ (a_2 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= all) ”
  &&  “ (all <= 1000000000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n all ) ”
  &&  “ (LcmPrefixState copied n all all ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (all = mx_2) ”
  &&  “ (i >= n) ”
  &&  “ (a_2 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000))) ”
  &&  “ (1 <= mx_2) ”
  &&  “ (mx_2 <= 1000000000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= all) ”
  &&  “ (all <= (mx_2 + 1 )) ”
  &&  “ (CopyMaxState original copied n mx_2 ) ”
  &&  “ (LcmPrefixState copied i mx_2 all ) ”
  &&  “ (finished_i >= n) ”
  &&  “ (a <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ (0 <= finished_i) ”
  &&  “ (finished_i <= n) ”
  &&  “ (0 <= mx) ”
  &&  “ (mx <= 1000000000) ”
  &&  “ (CopyMaxState original copied finished_i mx ) ”
  &&  “ (retval <> 0) ”
  &&  “ (original = input_values) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  (IntArray.full input n original )
  **  (IntArray.full a_5 n sorted )
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) )
&&
(FnPtrSpec.cmp_int.default))
) \/
(
forall (input_values: (@list Z)) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z) (a_5: Z) (mx_5: Z) (all_4: Z) (q_3: Z) (z_2: Z) (d: Z) (ans_3: Z) (i_2: Z) (present: Z) (count: Z) (l: Z)  (PreH1 : (l <> d)) (PreH2 : (present = 0)) (PreH3 : (i_2 >= n)) (PreH4 : (a_5 <> 0)) (PreH5 : (n = ((@Zlength Z) (original)))) (PreH6 : (((@Zlength Z) (copied)) = n)) (PreH7 : (((@Zlength Z) (sorted)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : (1 <= mx_5)) (PreH11 : (mx_5 <= 1000000000)) (PreH12 : (all_4 = mx_5)) (PreH13 : (1 <= q_3)) (PreH14 : (q_3 <= 31623)) (PreH15 : ((q_3 * q_3 ) <= mx_5)) (PreH16 : ((mx_5 % ( q_3 ) ) = 0)) (PreH17 : (0 <= z_2)) (PreH18 : (z_2 < 2)) (PreH19 : (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0))) (PreH20 : (1 <= d)) (PreH21 : (d <= mx_5)) (PreH22 : (0 <= ans_3)) (PreH23 : (ans_3 <= n)) (PreH24 : (0 <= i_2)) (PreH25 : (i_2 <= n)) (PreH26 : (0 <= present)) (PreH27 : (present <= 1)) (PreH28 : (0 <= count)) (PreH29 : (count <= i_2)) (PreH30 : (1 <= l)) (PreH31 : (l <= (d + 1 ))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH33 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH34 : (CopyMaxState original copied n mx_5 )) (PreH35 : (LcmPrefixState copied n mx_5 all_4 )) (PreH36 : (Permutation copied sorted )) (PreH37 : (DivisorBestState original mx_5 q_3 z_2 ans_3 )) (PreH38 : (DivisorScanState sorted d i_2 present count l )) (PreH39 : (z < 2)) (PreH40 : (a_4 <> 0)) (PreH41 : (n = ((@Zlength Z) (original)))) (PreH42 : (((@Zlength Z) (copied)) = n)) (PreH43 : (((@Zlength Z) (sorted)) = n)) (PreH44 : (1 <= n)) (PreH45 : (n <= 2000)) (PreH46 : (1 <= mx_4)) (PreH47 : (mx_4 <= 1000000000)) (PreH48 : (all_3 = mx_4)) (PreH49 : (1 <= q_2)) (PreH50 : (q_2 <= 31623)) (PreH51 : ((q_2 * q_2 ) <= mx_4)) (PreH52 : ((mx_4 % ( q_2 ) ) = 0)) (PreH53 : (0 <= z)) (PreH54 : (z <= 2)) (PreH55 : (0 <= ans_2)) (PreH56 : (ans_2 <= n)) (PreH57 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH58 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH59 : (CopyMaxState original copied n mx_4 )) (PreH60 : (LcmPrefixState copied n mx_4 all_3 )) (PreH61 : (Permutation copied sorted )) (PreH62 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH63 : ((mx_3 % ( q ) ) = 0)) (PreH64 : ((q * q ) <= mx_3)) (PreH65 : (a_3 <> 0)) (PreH66 : (n = ((@Zlength Z) (original)))) (PreH67 : (((@Zlength Z) (copied)) = n)) (PreH68 : (((@Zlength Z) (sorted)) = n)) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : (1 <= mx_3)) (PreH72 : (mx_3 <= 1000000000)) (PreH73 : (all_2 = mx_3)) (PreH74 : (1 <= q)) (PreH75 : (q <= 31624)) (PreH76 : (0 <= ans)) (PreH77 : (ans <= n)) (PreH78 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH79 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH80 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH81 : (CopyMaxState original copied n mx_3 )) (PreH82 : (LcmPrefixState copied n mx_3 all_2 )) (PreH83 : (Permutation copied sorted )) (PreH84 : (DivisorBestState original mx_3 q 0 ans )) (PreH85 : (a_2 <> 0)) (PreH86 : (n = ((@Zlength Z) (original)))) (PreH87 : (((@Zlength Z) (copied)) = n)) (PreH88 : (((@Zlength Z) (sorted)) = n)) (PreH89 : (1 <= n)) (PreH90 : (n <= 2000)) (PreH91 : (1 <= all)) (PreH92 : (all <= 1000000000)) (PreH93 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH94 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH95 : (CopyMaxState original copied n all )) (PreH96 : (LcmPrefixState copied n all all )) (PreH97 : (Permutation copied sorted )) (PreH98 : (Permutation copied sorted )) (PreH99 : (((@Zlength Z) (sorted)) = n)) (PreH100 : (all = mx_2)) (PreH101 : (i >= n)) (PreH102 : (a_2 <> 0)) (PreH103 : (n = ((@Zlength Z) (original)))) (PreH104 : (((@Zlength Z) (copied)) = n)) (PreH105 : (1 <= n)) (PreH106 : (n <= 2000)) (PreH107 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH108 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH109 : (1 <= mx_2)) (PreH110 : (mx_2 <= 1000000000)) (PreH111 : (0 <= i)) (PreH112 : (i <= n)) (PreH113 : (1 <= all)) (PreH114 : (all <= (mx_2 + 1 ))) (PreH115 : (CopyMaxState original copied n mx_2 )) (PreH116 : (LcmPrefixState copied i mx_2 all )) (PreH117 : (finished_i >= n)) (PreH118 : (a <> 0)) (PreH119 : (n = ((@Zlength Z) (original)))) (PreH120 : (1 <= n)) (PreH121 : (n <= 2000)) (PreH122 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH123 : (0 <= finished_i)) (PreH124 : (finished_i <= n)) (PreH125 : (0 <= mx)) (PreH126 : (mx <= 1000000000)) (PreH127 : (CopyMaxState original copied finished_i mx )) (PreH128 : (retval <> 0)) (PreH129 : (original = input_values)) (PreH130 : (n = ((@Zlength Z) (original)))) (PreH131 : (1 <= n)) (PreH132 : (n <= 2000)) (PreH133 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  TT && emp 
&&
(FnPtrSpec.cmp_int.default))
|--
(  “ (DivisorBestState input_values mx_5 q_3 (z_2 + 1 ) ans_3 ) ”
  &&  emp
&&
(FnPtrSpec.cmp_int.default))
).

Definition solver_entail_wit_12_2_split_goal_1 :=
forall (input_values: (@list Z)) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z) (a_5: Z) (mx_5: Z) (all_4: Z) (q_3: Z) (z_2: Z) (d: Z) (ans_3: Z) (i_2: Z) (present: Z) (count: Z) (l: Z)  (PreH1 : (l <> d)) (PreH2 : (present = 0)) (PreH3 : (i_2 >= n)) (PreH4 : (a_5 <> 0)) (PreH5 : (n = ((@Zlength Z) (original)))) (PreH6 : (((@Zlength Z) (copied)) = n)) (PreH7 : (((@Zlength Z) (sorted)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : (1 <= mx_5)) (PreH11 : (mx_5 <= 1000000000)) (PreH12 : (all_4 = mx_5)) (PreH13 : (1 <= q_3)) (PreH14 : (q_3 <= 31623)) (PreH15 : ((q_3 * q_3 ) <= mx_5)) (PreH16 : ((mx_5 % ( q_3 ) ) = 0)) (PreH17 : (0 <= z_2)) (PreH18 : (z_2 < 2)) (PreH19 : (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0))) (PreH20 : (1 <= d)) (PreH21 : (d <= mx_5)) (PreH22 : (0 <= ans_3)) (PreH23 : (ans_3 <= n)) (PreH24 : (0 <= i_2)) (PreH25 : (i_2 <= n)) (PreH26 : (0 <= present)) (PreH27 : (present <= 1)) (PreH28 : (0 <= count)) (PreH29 : (count <= i_2)) (PreH30 : (1 <= l)) (PreH31 : (l <= (d + 1 ))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH33 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH34 : (CopyMaxState original copied n mx_5 )) (PreH35 : (LcmPrefixState copied n mx_5 all_4 )) (PreH36 : (Permutation copied sorted )) (PreH37 : (DivisorBestState original mx_5 q_3 z_2 ans_3 )) (PreH38 : (DivisorScanState sorted d i_2 present count l )) (PreH39 : (z < 2)) (PreH40 : (a_4 <> 0)) (PreH41 : (n = ((@Zlength Z) (original)))) (PreH42 : (((@Zlength Z) (copied)) = n)) (PreH43 : (((@Zlength Z) (sorted)) = n)) (PreH44 : (1 <= n)) (PreH45 : (n <= 2000)) (PreH46 : (1 <= mx_4)) (PreH47 : (mx_4 <= 1000000000)) (PreH48 : (all_3 = mx_4)) (PreH49 : (1 <= q_2)) (PreH50 : (q_2 <= 31623)) (PreH51 : ((q_2 * q_2 ) <= mx_4)) (PreH52 : ((mx_4 % ( q_2 ) ) = 0)) (PreH53 : (0 <= z)) (PreH54 : (z <= 2)) (PreH55 : (0 <= ans_2)) (PreH56 : (ans_2 <= n)) (PreH57 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH58 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH59 : (CopyMaxState original copied n mx_4 )) (PreH60 : (LcmPrefixState copied n mx_4 all_3 )) (PreH61 : (Permutation copied sorted )) (PreH62 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH63 : ((mx_3 % ( q ) ) = 0)) (PreH64 : ((q * q ) <= mx_3)) (PreH65 : (a_3 <> 0)) (PreH66 : (n = ((@Zlength Z) (original)))) (PreH67 : (((@Zlength Z) (copied)) = n)) (PreH68 : (((@Zlength Z) (sorted)) = n)) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : (1 <= mx_3)) (PreH72 : (mx_3 <= 1000000000)) (PreH73 : (all_2 = mx_3)) (PreH74 : (1 <= q)) (PreH75 : (q <= 31624)) (PreH76 : (0 <= ans)) (PreH77 : (ans <= n)) (PreH78 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH79 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH80 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH81 : (CopyMaxState original copied n mx_3 )) (PreH82 : (LcmPrefixState copied n mx_3 all_2 )) (PreH83 : (Permutation copied sorted )) (PreH84 : (DivisorBestState original mx_3 q 0 ans )) (PreH85 : (a_2 <> 0)) (PreH86 : (n = ((@Zlength Z) (original)))) (PreH87 : (((@Zlength Z) (copied)) = n)) (PreH88 : (((@Zlength Z) (sorted)) = n)) (PreH89 : (1 <= n)) (PreH90 : (n <= 2000)) (PreH91 : (1 <= all)) (PreH92 : (all <= 1000000000)) (PreH93 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH94 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH95 : (CopyMaxState original copied n all )) (PreH96 : (LcmPrefixState copied n all all )) (PreH97 : (Permutation copied sorted )) (PreH98 : (Permutation copied sorted )) (PreH99 : (((@Zlength Z) (sorted)) = n)) (PreH100 : (all = mx_2)) (PreH101 : (i >= n)) (PreH102 : (a_2 <> 0)) (PreH103 : (n = ((@Zlength Z) (original)))) (PreH104 : (((@Zlength Z) (copied)) = n)) (PreH105 : (1 <= n)) (PreH106 : (n <= 2000)) (PreH107 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH108 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH109 : (1 <= mx_2)) (PreH110 : (mx_2 <= 1000000000)) (PreH111 : (0 <= i)) (PreH112 : (i <= n)) (PreH113 : (1 <= all)) (PreH114 : (all <= (mx_2 + 1 ))) (PreH115 : (CopyMaxState original copied n mx_2 )) (PreH116 : (LcmPrefixState copied i mx_2 all )) (PreH117 : (finished_i >= n)) (PreH118 : (a <> 0)) (PreH119 : (n = ((@Zlength Z) (original)))) (PreH120 : (1 <= n)) (PreH121 : (n <= 2000)) (PreH122 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH123 : (0 <= finished_i)) (PreH124 : (finished_i <= n)) (PreH125 : (0 <= mx)) (PreH126 : (mx <= 1000000000)) (PreH127 : (CopyMaxState original copied finished_i mx )) (PreH128 : (retval <> 0)) (PreH129 : (original = input_values)) (PreH130 : (n = ((@Zlength Z) (original)))) (PreH131 : (1 <= n)) (PreH132 : (n <= 2000)) (PreH133 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  (DivisorBestState input_values mx_5 q_3 (z_2 + 1 ) ans_3 )
.

Definition solver_entail_wit_12_3 :=
(
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z) (a_5: Z) (mx_5: Z) (all_4: Z) (q_3: Z) (z_2: Z) (d: Z) (ans_3: Z) (i_2: Z) (present: Z) (count: Z) (l: Z)  (PreH1 : (present <> 0)) (PreH2 : (i_2 >= n)) (PreH3 : (a_5 <> 0)) (PreH4 : (n = ((@Zlength Z) (original)))) (PreH5 : (((@Zlength Z) (copied)) = n)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 2000)) (PreH9 : (1 <= mx_5)) (PreH10 : (mx_5 <= 1000000000)) (PreH11 : (all_4 = mx_5)) (PreH12 : (1 <= q_3)) (PreH13 : (q_3 <= 31623)) (PreH14 : ((q_3 * q_3 ) <= mx_5)) (PreH15 : ((mx_5 % ( q_3 ) ) = 0)) (PreH16 : (0 <= z_2)) (PreH17 : (z_2 < 2)) (PreH18 : (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0))) (PreH19 : (1 <= d)) (PreH20 : (d <= mx_5)) (PreH21 : (0 <= ans_3)) (PreH22 : (ans_3 <= n)) (PreH23 : (0 <= i_2)) (PreH24 : (i_2 <= n)) (PreH25 : (0 <= present)) (PreH26 : (present <= 1)) (PreH27 : (0 <= count)) (PreH28 : (count <= i_2)) (PreH29 : (1 <= l)) (PreH30 : (l <= (d + 1 ))) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH33 : (CopyMaxState original copied n mx_5 )) (PreH34 : (LcmPrefixState copied n mx_5 all_4 )) (PreH35 : (Permutation copied sorted )) (PreH36 : (DivisorBestState original mx_5 q_3 z_2 ans_3 )) (PreH37 : (DivisorScanState sorted d i_2 present count l )) (PreH38 : (z < 2)) (PreH39 : (a_4 <> 0)) (PreH40 : (n = ((@Zlength Z) (original)))) (PreH41 : (((@Zlength Z) (copied)) = n)) (PreH42 : (((@Zlength Z) (sorted)) = n)) (PreH43 : (1 <= n)) (PreH44 : (n <= 2000)) (PreH45 : (1 <= mx_4)) (PreH46 : (mx_4 <= 1000000000)) (PreH47 : (all_3 = mx_4)) (PreH48 : (1 <= q_2)) (PreH49 : (q_2 <= 31623)) (PreH50 : ((q_2 * q_2 ) <= mx_4)) (PreH51 : ((mx_4 % ( q_2 ) ) = 0)) (PreH52 : (0 <= z)) (PreH53 : (z <= 2)) (PreH54 : (0 <= ans_2)) (PreH55 : (ans_2 <= n)) (PreH56 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH57 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH58 : (CopyMaxState original copied n mx_4 )) (PreH59 : (LcmPrefixState copied n mx_4 all_3 )) (PreH60 : (Permutation copied sorted )) (PreH61 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH62 : ((mx_3 % ( q ) ) = 0)) (PreH63 : ((q * q ) <= mx_3)) (PreH64 : (a_3 <> 0)) (PreH65 : (n = ((@Zlength Z) (original)))) (PreH66 : (((@Zlength Z) (copied)) = n)) (PreH67 : (((@Zlength Z) (sorted)) = n)) (PreH68 : (1 <= n)) (PreH69 : (n <= 2000)) (PreH70 : (1 <= mx_3)) (PreH71 : (mx_3 <= 1000000000)) (PreH72 : (all_2 = mx_3)) (PreH73 : (1 <= q)) (PreH74 : (q <= 31624)) (PreH75 : (0 <= ans)) (PreH76 : (ans <= n)) (PreH77 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH78 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH79 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH80 : (CopyMaxState original copied n mx_3 )) (PreH81 : (LcmPrefixState copied n mx_3 all_2 )) (PreH82 : (Permutation copied sorted )) (PreH83 : (DivisorBestState original mx_3 q 0 ans )) (PreH84 : (a_2 <> 0)) (PreH85 : (n = ((@Zlength Z) (original)))) (PreH86 : (((@Zlength Z) (copied)) = n)) (PreH87 : (((@Zlength Z) (sorted)) = n)) (PreH88 : (1 <= n)) (PreH89 : (n <= 2000)) (PreH90 : (1 <= all)) (PreH91 : (all <= 1000000000)) (PreH92 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH93 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH94 : (CopyMaxState original copied n all )) (PreH95 : (LcmPrefixState copied n all all )) (PreH96 : (Permutation copied sorted )) (PreH97 : (Permutation copied sorted )) (PreH98 : (((@Zlength Z) (sorted)) = n)) (PreH99 : (all = mx_2)) (PreH100 : (i >= n)) (PreH101 : (a_2 <> 0)) (PreH102 : (n = ((@Zlength Z) (original)))) (PreH103 : (((@Zlength Z) (copied)) = n)) (PreH104 : (1 <= n)) (PreH105 : (n <= 2000)) (PreH106 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH107 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH108 : (1 <= mx_2)) (PreH109 : (mx_2 <= 1000000000)) (PreH110 : (0 <= i)) (PreH111 : (i <= n)) (PreH112 : (1 <= all)) (PreH113 : (all <= (mx_2 + 1 ))) (PreH114 : (CopyMaxState original copied n mx_2 )) (PreH115 : (LcmPrefixState copied i mx_2 all )) (PreH116 : (finished_i >= n)) (PreH117 : (a <> 0)) (PreH118 : (n = ((@Zlength Z) (original)))) (PreH119 : (1 <= n)) (PreH120 : (n <= 2000)) (PreH121 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH122 : (0 <= finished_i)) (PreH123 : (finished_i <= n)) (PreH124 : (0 <= mx)) (PreH125 : (mx <= 1000000000)) (PreH126 : (CopyMaxState original copied finished_i mx )) (PreH127 : (retval <> 0)) (PreH128 : (original = input_values)) (PreH129 : (n = ((@Zlength Z) (original)))) (PreH130 : (1 <= n)) (PreH131 : (n <= 2000)) (PreH132 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  (IntArray.full input n original )
  **  (IntArray.full a_5 n sorted )
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) )
&&
(FnPtrSpec.cmp_int.default))
|--
(  “ (a_5 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= mx_5) ”
  &&  “ (mx_5 <= 1000000000) ”
  &&  “ (all_4 = mx_5) ”
  &&  “ (1 <= q_3) ”
  &&  “ (q_3 <= 31623) ”
  &&  “ ((q_3 * q_3 ) <= mx_5) ”
  &&  “ ((mx_5 % ( q_3 ) ) = 0) ”
  &&  “ (0 <= (z_2 + 1 )) ”
  &&  “ ((z_2 + 1 ) <= 2) ”
  &&  “ (0 <= ans_3) ”
  &&  “ (ans_3 <= n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n mx_5 ) ”
  &&  “ (LcmPrefixState copied n mx_5 all_4 ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (DivisorBestState original mx_5 q_3 (z_2 + 1 ) ans_3 ) ”
  &&  “ ((mx_3 % ( q ) ) = 0) ”
  &&  “ ((q * q ) <= mx_3) ”
  &&  “ (a_3 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= mx_3) ”
  &&  “ (mx_3 <= 1000000000) ”
  &&  “ (all_2 = mx_3) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 31624) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= n) ”
  &&  “ (((q - 1 ) * (q - 1 ) ) <= mx_3) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n mx_3 ) ”
  &&  “ (LcmPrefixState copied n mx_3 all_2 ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (DivisorBestState original mx_3 q 0 ans ) ”
  &&  “ (a_2 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= all) ”
  &&  “ (all <= 1000000000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n all ) ”
  &&  “ (LcmPrefixState copied n all all ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (all = mx_2) ”
  &&  “ (i >= n) ”
  &&  “ (a_2 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000))) ”
  &&  “ (1 <= mx_2) ”
  &&  “ (mx_2 <= 1000000000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= all) ”
  &&  “ (all <= (mx_2 + 1 )) ”
  &&  “ (CopyMaxState original copied n mx_2 ) ”
  &&  “ (LcmPrefixState copied i mx_2 all ) ”
  &&  “ (finished_i >= n) ”
  &&  “ (a <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ (0 <= finished_i) ”
  &&  “ (finished_i <= n) ”
  &&  “ (0 <= mx) ”
  &&  “ (mx <= 1000000000) ”
  &&  “ (CopyMaxState original copied finished_i mx ) ”
  &&  “ (retval <> 0) ”
  &&  “ (original = input_values) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  (IntArray.full input n original )
  **  (IntArray.full a_5 n sorted )
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) )
&&
(FnPtrSpec.cmp_int.default))
) \/
(
forall (input_values: (@list Z)) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z) (a_5: Z) (mx_5: Z) (all_4: Z) (q_3: Z) (z_2: Z) (d: Z) (ans_3: Z) (i_2: Z) (present: Z) (count: Z) (l: Z)  (PreH1 : (present <> 0)) (PreH2 : (i_2 >= n)) (PreH3 : (a_5 <> 0)) (PreH4 : (n = ((@Zlength Z) (original)))) (PreH5 : (((@Zlength Z) (copied)) = n)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 2000)) (PreH9 : (1 <= mx_5)) (PreH10 : (mx_5 <= 1000000000)) (PreH11 : (all_4 = mx_5)) (PreH12 : (1 <= q_3)) (PreH13 : (q_3 <= 31623)) (PreH14 : ((q_3 * q_3 ) <= mx_5)) (PreH15 : ((mx_5 % ( q_3 ) ) = 0)) (PreH16 : (0 <= z_2)) (PreH17 : (z_2 < 2)) (PreH18 : (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0))) (PreH19 : (1 <= d)) (PreH20 : (d <= mx_5)) (PreH21 : (0 <= ans_3)) (PreH22 : (ans_3 <= n)) (PreH23 : (0 <= i_2)) (PreH24 : (i_2 <= n)) (PreH25 : (0 <= present)) (PreH26 : (present <= 1)) (PreH27 : (0 <= count)) (PreH28 : (count <= i_2)) (PreH29 : (1 <= l)) (PreH30 : (l <= (d + 1 ))) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH33 : (CopyMaxState original copied n mx_5 )) (PreH34 : (LcmPrefixState copied n mx_5 all_4 )) (PreH35 : (Permutation copied sorted )) (PreH36 : (DivisorBestState original mx_5 q_3 z_2 ans_3 )) (PreH37 : (DivisorScanState sorted d i_2 present count l )) (PreH38 : (z < 2)) (PreH39 : (a_4 <> 0)) (PreH40 : (n = ((@Zlength Z) (original)))) (PreH41 : (((@Zlength Z) (copied)) = n)) (PreH42 : (((@Zlength Z) (sorted)) = n)) (PreH43 : (1 <= n)) (PreH44 : (n <= 2000)) (PreH45 : (1 <= mx_4)) (PreH46 : (mx_4 <= 1000000000)) (PreH47 : (all_3 = mx_4)) (PreH48 : (1 <= q_2)) (PreH49 : (q_2 <= 31623)) (PreH50 : ((q_2 * q_2 ) <= mx_4)) (PreH51 : ((mx_4 % ( q_2 ) ) = 0)) (PreH52 : (0 <= z)) (PreH53 : (z <= 2)) (PreH54 : (0 <= ans_2)) (PreH55 : (ans_2 <= n)) (PreH56 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH57 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH58 : (CopyMaxState original copied n mx_4 )) (PreH59 : (LcmPrefixState copied n mx_4 all_3 )) (PreH60 : (Permutation copied sorted )) (PreH61 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH62 : ((mx_3 % ( q ) ) = 0)) (PreH63 : ((q * q ) <= mx_3)) (PreH64 : (a_3 <> 0)) (PreH65 : (n = ((@Zlength Z) (original)))) (PreH66 : (((@Zlength Z) (copied)) = n)) (PreH67 : (((@Zlength Z) (sorted)) = n)) (PreH68 : (1 <= n)) (PreH69 : (n <= 2000)) (PreH70 : (1 <= mx_3)) (PreH71 : (mx_3 <= 1000000000)) (PreH72 : (all_2 = mx_3)) (PreH73 : (1 <= q)) (PreH74 : (q <= 31624)) (PreH75 : (0 <= ans)) (PreH76 : (ans <= n)) (PreH77 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH78 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH79 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH80 : (CopyMaxState original copied n mx_3 )) (PreH81 : (LcmPrefixState copied n mx_3 all_2 )) (PreH82 : (Permutation copied sorted )) (PreH83 : (DivisorBestState original mx_3 q 0 ans )) (PreH84 : (a_2 <> 0)) (PreH85 : (n = ((@Zlength Z) (original)))) (PreH86 : (((@Zlength Z) (copied)) = n)) (PreH87 : (((@Zlength Z) (sorted)) = n)) (PreH88 : (1 <= n)) (PreH89 : (n <= 2000)) (PreH90 : (1 <= all)) (PreH91 : (all <= 1000000000)) (PreH92 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH93 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH94 : (CopyMaxState original copied n all )) (PreH95 : (LcmPrefixState copied n all all )) (PreH96 : (Permutation copied sorted )) (PreH97 : (Permutation copied sorted )) (PreH98 : (((@Zlength Z) (sorted)) = n)) (PreH99 : (all = mx_2)) (PreH100 : (i >= n)) (PreH101 : (a_2 <> 0)) (PreH102 : (n = ((@Zlength Z) (original)))) (PreH103 : (((@Zlength Z) (copied)) = n)) (PreH104 : (1 <= n)) (PreH105 : (n <= 2000)) (PreH106 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH107 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH108 : (1 <= mx_2)) (PreH109 : (mx_2 <= 1000000000)) (PreH110 : (0 <= i)) (PreH111 : (i <= n)) (PreH112 : (1 <= all)) (PreH113 : (all <= (mx_2 + 1 ))) (PreH114 : (CopyMaxState original copied n mx_2 )) (PreH115 : (LcmPrefixState copied i mx_2 all )) (PreH116 : (finished_i >= n)) (PreH117 : (a <> 0)) (PreH118 : (n = ((@Zlength Z) (original)))) (PreH119 : (1 <= n)) (PreH120 : (n <= 2000)) (PreH121 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH122 : (0 <= finished_i)) (PreH123 : (finished_i <= n)) (PreH124 : (0 <= mx)) (PreH125 : (mx <= 1000000000)) (PreH126 : (CopyMaxState original copied finished_i mx )) (PreH127 : (retval <> 0)) (PreH128 : (original = input_values)) (PreH129 : (n = ((@Zlength Z) (original)))) (PreH130 : (1 <= n)) (PreH131 : (n <= 2000)) (PreH132 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  TT && emp 
&&
(FnPtrSpec.cmp_int.default))
|--
(  “ (DivisorBestState input_values mx_5 q_3 (z_2 + 1 ) ans_3 ) ”
  &&  emp
&&
(FnPtrSpec.cmp_int.default))
).

Definition solver_entail_wit_12_3_split_goal_1 :=
forall (input_values: (@list Z)) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z) (a_5: Z) (mx_5: Z) (all_4: Z) (q_3: Z) (z_2: Z) (d: Z) (ans_3: Z) (i_2: Z) (present: Z) (count: Z) (l: Z)  (PreH1 : (present <> 0)) (PreH2 : (i_2 >= n)) (PreH3 : (a_5 <> 0)) (PreH4 : (n = ((@Zlength Z) (original)))) (PreH5 : (((@Zlength Z) (copied)) = n)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 2000)) (PreH9 : (1 <= mx_5)) (PreH10 : (mx_5 <= 1000000000)) (PreH11 : (all_4 = mx_5)) (PreH12 : (1 <= q_3)) (PreH13 : (q_3 <= 31623)) (PreH14 : ((q_3 * q_3 ) <= mx_5)) (PreH15 : ((mx_5 % ( q_3 ) ) = 0)) (PreH16 : (0 <= z_2)) (PreH17 : (z_2 < 2)) (PreH18 : (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0))) (PreH19 : (1 <= d)) (PreH20 : (d <= mx_5)) (PreH21 : (0 <= ans_3)) (PreH22 : (ans_3 <= n)) (PreH23 : (0 <= i_2)) (PreH24 : (i_2 <= n)) (PreH25 : (0 <= present)) (PreH26 : (present <= 1)) (PreH27 : (0 <= count)) (PreH28 : (count <= i_2)) (PreH29 : (1 <= l)) (PreH30 : (l <= (d + 1 ))) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH33 : (CopyMaxState original copied n mx_5 )) (PreH34 : (LcmPrefixState copied n mx_5 all_4 )) (PreH35 : (Permutation copied sorted )) (PreH36 : (DivisorBestState original mx_5 q_3 z_2 ans_3 )) (PreH37 : (DivisorScanState sorted d i_2 present count l )) (PreH38 : (z < 2)) (PreH39 : (a_4 <> 0)) (PreH40 : (n = ((@Zlength Z) (original)))) (PreH41 : (((@Zlength Z) (copied)) = n)) (PreH42 : (((@Zlength Z) (sorted)) = n)) (PreH43 : (1 <= n)) (PreH44 : (n <= 2000)) (PreH45 : (1 <= mx_4)) (PreH46 : (mx_4 <= 1000000000)) (PreH47 : (all_3 = mx_4)) (PreH48 : (1 <= q_2)) (PreH49 : (q_2 <= 31623)) (PreH50 : ((q_2 * q_2 ) <= mx_4)) (PreH51 : ((mx_4 % ( q_2 ) ) = 0)) (PreH52 : (0 <= z)) (PreH53 : (z <= 2)) (PreH54 : (0 <= ans_2)) (PreH55 : (ans_2 <= n)) (PreH56 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH57 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH58 : (CopyMaxState original copied n mx_4 )) (PreH59 : (LcmPrefixState copied n mx_4 all_3 )) (PreH60 : (Permutation copied sorted )) (PreH61 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH62 : ((mx_3 % ( q ) ) = 0)) (PreH63 : ((q * q ) <= mx_3)) (PreH64 : (a_3 <> 0)) (PreH65 : (n = ((@Zlength Z) (original)))) (PreH66 : (((@Zlength Z) (copied)) = n)) (PreH67 : (((@Zlength Z) (sorted)) = n)) (PreH68 : (1 <= n)) (PreH69 : (n <= 2000)) (PreH70 : (1 <= mx_3)) (PreH71 : (mx_3 <= 1000000000)) (PreH72 : (all_2 = mx_3)) (PreH73 : (1 <= q)) (PreH74 : (q <= 31624)) (PreH75 : (0 <= ans)) (PreH76 : (ans <= n)) (PreH77 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH78 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH79 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH80 : (CopyMaxState original copied n mx_3 )) (PreH81 : (LcmPrefixState copied n mx_3 all_2 )) (PreH82 : (Permutation copied sorted )) (PreH83 : (DivisorBestState original mx_3 q 0 ans )) (PreH84 : (a_2 <> 0)) (PreH85 : (n = ((@Zlength Z) (original)))) (PreH86 : (((@Zlength Z) (copied)) = n)) (PreH87 : (((@Zlength Z) (sorted)) = n)) (PreH88 : (1 <= n)) (PreH89 : (n <= 2000)) (PreH90 : (1 <= all)) (PreH91 : (all <= 1000000000)) (PreH92 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH93 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH94 : (CopyMaxState original copied n all )) (PreH95 : (LcmPrefixState copied n all all )) (PreH96 : (Permutation copied sorted )) (PreH97 : (Permutation copied sorted )) (PreH98 : (((@Zlength Z) (sorted)) = n)) (PreH99 : (all = mx_2)) (PreH100 : (i >= n)) (PreH101 : (a_2 <> 0)) (PreH102 : (n = ((@Zlength Z) (original)))) (PreH103 : (((@Zlength Z) (copied)) = n)) (PreH104 : (1 <= n)) (PreH105 : (n <= 2000)) (PreH106 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH107 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH108 : (1 <= mx_2)) (PreH109 : (mx_2 <= 1000000000)) (PreH110 : (0 <= i)) (PreH111 : (i <= n)) (PreH112 : (1 <= all)) (PreH113 : (all <= (mx_2 + 1 ))) (PreH114 : (CopyMaxState original copied n mx_2 )) (PreH115 : (LcmPrefixState copied i mx_2 all )) (PreH116 : (finished_i >= n)) (PreH117 : (a <> 0)) (PreH118 : (n = ((@Zlength Z) (original)))) (PreH119 : (1 <= n)) (PreH120 : (n <= 2000)) (PreH121 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH122 : (0 <= finished_i)) (PreH123 : (finished_i <= n)) (PreH124 : (0 <= mx)) (PreH125 : (mx <= 1000000000)) (PreH126 : (CopyMaxState original copied finished_i mx )) (PreH127 : (retval <> 0)) (PreH128 : (original = input_values)) (PreH129 : (n = ((@Zlength Z) (original)))) (PreH130 : (1 <= n)) (PreH131 : (n <= 2000)) (PreH132 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  (DivisorBestState input_values mx_5 q_3 (z_2 + 1 ) ans_3 )
.

Definition solver_entail_wit_12_4 :=
(
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z) (a_5: Z) (mx_5: Z) (all_4: Z) (q_3: Z) (z_2: Z) (d: Z) (ans_3: Z) (i_2: Z) (present: Z) (count: Z) (l: Z)  (PreH1 : (count <= ans_3)) (PreH2 : (l = d)) (PreH3 : (present = 0)) (PreH4 : (i_2 >= n)) (PreH5 : (a_5 <> 0)) (PreH6 : (n = ((@Zlength Z) (original)))) (PreH7 : (((@Zlength Z) (copied)) = n)) (PreH8 : (((@Zlength Z) (sorted)) = n)) (PreH9 : (1 <= n)) (PreH10 : (n <= 2000)) (PreH11 : (1 <= mx_5)) (PreH12 : (mx_5 <= 1000000000)) (PreH13 : (all_4 = mx_5)) (PreH14 : (1 <= q_3)) (PreH15 : (q_3 <= 31623)) (PreH16 : ((q_3 * q_3 ) <= mx_5)) (PreH17 : ((mx_5 % ( q_3 ) ) = 0)) (PreH18 : (0 <= z_2)) (PreH19 : (z_2 < 2)) (PreH20 : (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0))) (PreH21 : (1 <= d)) (PreH22 : (d <= mx_5)) (PreH23 : (0 <= ans_3)) (PreH24 : (ans_3 <= n)) (PreH25 : (0 <= i_2)) (PreH26 : (i_2 <= n)) (PreH27 : (0 <= present)) (PreH28 : (present <= 1)) (PreH29 : (0 <= count)) (PreH30 : (count <= i_2)) (PreH31 : (1 <= l)) (PreH32 : (l <= (d + 1 ))) (PreH33 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH34 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH35 : (CopyMaxState original copied n mx_5 )) (PreH36 : (LcmPrefixState copied n mx_5 all_4 )) (PreH37 : (Permutation copied sorted )) (PreH38 : (DivisorBestState original mx_5 q_3 z_2 ans_3 )) (PreH39 : (DivisorScanState sorted d i_2 present count l )) (PreH40 : (z < 2)) (PreH41 : (a_4 <> 0)) (PreH42 : (n = ((@Zlength Z) (original)))) (PreH43 : (((@Zlength Z) (copied)) = n)) (PreH44 : (((@Zlength Z) (sorted)) = n)) (PreH45 : (1 <= n)) (PreH46 : (n <= 2000)) (PreH47 : (1 <= mx_4)) (PreH48 : (mx_4 <= 1000000000)) (PreH49 : (all_3 = mx_4)) (PreH50 : (1 <= q_2)) (PreH51 : (q_2 <= 31623)) (PreH52 : ((q_2 * q_2 ) <= mx_4)) (PreH53 : ((mx_4 % ( q_2 ) ) = 0)) (PreH54 : (0 <= z)) (PreH55 : (z <= 2)) (PreH56 : (0 <= ans_2)) (PreH57 : (ans_2 <= n)) (PreH58 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH59 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH60 : (CopyMaxState original copied n mx_4 )) (PreH61 : (LcmPrefixState copied n mx_4 all_3 )) (PreH62 : (Permutation copied sorted )) (PreH63 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH64 : ((mx_3 % ( q ) ) = 0)) (PreH65 : ((q * q ) <= mx_3)) (PreH66 : (a_3 <> 0)) (PreH67 : (n = ((@Zlength Z) (original)))) (PreH68 : (((@Zlength Z) (copied)) = n)) (PreH69 : (((@Zlength Z) (sorted)) = n)) (PreH70 : (1 <= n)) (PreH71 : (n <= 2000)) (PreH72 : (1 <= mx_3)) (PreH73 : (mx_3 <= 1000000000)) (PreH74 : (all_2 = mx_3)) (PreH75 : (1 <= q)) (PreH76 : (q <= 31624)) (PreH77 : (0 <= ans)) (PreH78 : (ans <= n)) (PreH79 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH80 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH81 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH82 : (CopyMaxState original copied n mx_3 )) (PreH83 : (LcmPrefixState copied n mx_3 all_2 )) (PreH84 : (Permutation copied sorted )) (PreH85 : (DivisorBestState original mx_3 q 0 ans )) (PreH86 : (a_2 <> 0)) (PreH87 : (n = ((@Zlength Z) (original)))) (PreH88 : (((@Zlength Z) (copied)) = n)) (PreH89 : (((@Zlength Z) (sorted)) = n)) (PreH90 : (1 <= n)) (PreH91 : (n <= 2000)) (PreH92 : (1 <= all)) (PreH93 : (all <= 1000000000)) (PreH94 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH95 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH96 : (CopyMaxState original copied n all )) (PreH97 : (LcmPrefixState copied n all all )) (PreH98 : (Permutation copied sorted )) (PreH99 : (Permutation copied sorted )) (PreH100 : (((@Zlength Z) (sorted)) = n)) (PreH101 : (all = mx_2)) (PreH102 : (i >= n)) (PreH103 : (a_2 <> 0)) (PreH104 : (n = ((@Zlength Z) (original)))) (PreH105 : (((@Zlength Z) (copied)) = n)) (PreH106 : (1 <= n)) (PreH107 : (n <= 2000)) (PreH108 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH109 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH110 : (1 <= mx_2)) (PreH111 : (mx_2 <= 1000000000)) (PreH112 : (0 <= i)) (PreH113 : (i <= n)) (PreH114 : (1 <= all)) (PreH115 : (all <= (mx_2 + 1 ))) (PreH116 : (CopyMaxState original copied n mx_2 )) (PreH117 : (LcmPrefixState copied i mx_2 all )) (PreH118 : (finished_i >= n)) (PreH119 : (a <> 0)) (PreH120 : (n = ((@Zlength Z) (original)))) (PreH121 : (1 <= n)) (PreH122 : (n <= 2000)) (PreH123 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH124 : (0 <= finished_i)) (PreH125 : (finished_i <= n)) (PreH126 : (0 <= mx)) (PreH127 : (mx <= 1000000000)) (PreH128 : (CopyMaxState original copied finished_i mx )) (PreH129 : (retval <> 0)) (PreH130 : (original = input_values)) (PreH131 : (n = ((@Zlength Z) (original)))) (PreH132 : (1 <= n)) (PreH133 : (n <= 2000)) (PreH134 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  (IntArray.full input n original )
  **  (IntArray.full a_5 n sorted )
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) )
&&
(FnPtrSpec.cmp_int.default))
|--
(  “ (a_5 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= mx_5) ”
  &&  “ (mx_5 <= 1000000000) ”
  &&  “ (all_4 = mx_5) ”
  &&  “ (1 <= q_3) ”
  &&  “ (q_3 <= 31623) ”
  &&  “ ((q_3 * q_3 ) <= mx_5) ”
  &&  “ ((mx_5 % ( q_3 ) ) = 0) ”
  &&  “ (0 <= (z_2 + 1 )) ”
  &&  “ ((z_2 + 1 ) <= 2) ”
  &&  “ (0 <= ans_3) ”
  &&  “ (ans_3 <= n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n mx_5 ) ”
  &&  “ (LcmPrefixState copied n mx_5 all_4 ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (DivisorBestState original mx_5 q_3 (z_2 + 1 ) ans_3 ) ”
  &&  “ ((mx_3 % ( q ) ) = 0) ”
  &&  “ ((q * q ) <= mx_3) ”
  &&  “ (a_3 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= mx_3) ”
  &&  “ (mx_3 <= 1000000000) ”
  &&  “ (all_2 = mx_3) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 31624) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= n) ”
  &&  “ (((q - 1 ) * (q - 1 ) ) <= mx_3) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n mx_3 ) ”
  &&  “ (LcmPrefixState copied n mx_3 all_2 ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (DivisorBestState original mx_3 q 0 ans ) ”
  &&  “ (a_2 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= all) ”
  &&  “ (all <= 1000000000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n all ) ”
  &&  “ (LcmPrefixState copied n all all ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (all = mx_2) ”
  &&  “ (i >= n) ”
  &&  “ (a_2 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000))) ”
  &&  “ (1 <= mx_2) ”
  &&  “ (mx_2 <= 1000000000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= all) ”
  &&  “ (all <= (mx_2 + 1 )) ”
  &&  “ (CopyMaxState original copied n mx_2 ) ”
  &&  “ (LcmPrefixState copied i mx_2 all ) ”
  &&  “ (finished_i >= n) ”
  &&  “ (a <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ (0 <= finished_i) ”
  &&  “ (finished_i <= n) ”
  &&  “ (0 <= mx) ”
  &&  “ (mx <= 1000000000) ”
  &&  “ (CopyMaxState original copied finished_i mx ) ”
  &&  “ (retval <> 0) ”
  &&  “ (original = input_values) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  (IntArray.full input n original )
  **  (IntArray.full a_5 n sorted )
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) )
&&
(FnPtrSpec.cmp_int.default))
) \/
(
forall (input_values: (@list Z)) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z) (a_5: Z) (mx_5: Z) (all_4: Z) (q_3: Z) (z_2: Z) (d: Z) (ans_3: Z) (i_2: Z) (present: Z) (count: Z) (l: Z)  (PreH1 : (count <= ans_3)) (PreH2 : (l = d)) (PreH3 : (present = 0)) (PreH4 : (i_2 >= n)) (PreH5 : (a_5 <> 0)) (PreH6 : (n = ((@Zlength Z) (original)))) (PreH7 : (((@Zlength Z) (copied)) = n)) (PreH8 : (((@Zlength Z) (sorted)) = n)) (PreH9 : (1 <= n)) (PreH10 : (n <= 2000)) (PreH11 : (1 <= mx_5)) (PreH12 : (mx_5 <= 1000000000)) (PreH13 : (all_4 = mx_5)) (PreH14 : (1 <= q_3)) (PreH15 : (q_3 <= 31623)) (PreH16 : ((q_3 * q_3 ) <= mx_5)) (PreH17 : ((mx_5 % ( q_3 ) ) = 0)) (PreH18 : (0 <= z_2)) (PreH19 : (z_2 < 2)) (PreH20 : (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0))) (PreH21 : (1 <= d)) (PreH22 : (d <= mx_5)) (PreH23 : (0 <= ans_3)) (PreH24 : (ans_3 <= n)) (PreH25 : (0 <= i_2)) (PreH26 : (i_2 <= n)) (PreH27 : (0 <= present)) (PreH28 : (present <= 1)) (PreH29 : (0 <= count)) (PreH30 : (count <= i_2)) (PreH31 : (1 <= l)) (PreH32 : (l <= (d + 1 ))) (PreH33 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH34 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH35 : (CopyMaxState original copied n mx_5 )) (PreH36 : (LcmPrefixState copied n mx_5 all_4 )) (PreH37 : (Permutation copied sorted )) (PreH38 : (DivisorBestState original mx_5 q_3 z_2 ans_3 )) (PreH39 : (DivisorScanState sorted d i_2 present count l )) (PreH40 : (z < 2)) (PreH41 : (a_4 <> 0)) (PreH42 : (n = ((@Zlength Z) (original)))) (PreH43 : (((@Zlength Z) (copied)) = n)) (PreH44 : (((@Zlength Z) (sorted)) = n)) (PreH45 : (1 <= n)) (PreH46 : (n <= 2000)) (PreH47 : (1 <= mx_4)) (PreH48 : (mx_4 <= 1000000000)) (PreH49 : (all_3 = mx_4)) (PreH50 : (1 <= q_2)) (PreH51 : (q_2 <= 31623)) (PreH52 : ((q_2 * q_2 ) <= mx_4)) (PreH53 : ((mx_4 % ( q_2 ) ) = 0)) (PreH54 : (0 <= z)) (PreH55 : (z <= 2)) (PreH56 : (0 <= ans_2)) (PreH57 : (ans_2 <= n)) (PreH58 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH59 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH60 : (CopyMaxState original copied n mx_4 )) (PreH61 : (LcmPrefixState copied n mx_4 all_3 )) (PreH62 : (Permutation copied sorted )) (PreH63 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH64 : ((mx_3 % ( q ) ) = 0)) (PreH65 : ((q * q ) <= mx_3)) (PreH66 : (a_3 <> 0)) (PreH67 : (n = ((@Zlength Z) (original)))) (PreH68 : (((@Zlength Z) (copied)) = n)) (PreH69 : (((@Zlength Z) (sorted)) = n)) (PreH70 : (1 <= n)) (PreH71 : (n <= 2000)) (PreH72 : (1 <= mx_3)) (PreH73 : (mx_3 <= 1000000000)) (PreH74 : (all_2 = mx_3)) (PreH75 : (1 <= q)) (PreH76 : (q <= 31624)) (PreH77 : (0 <= ans)) (PreH78 : (ans <= n)) (PreH79 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH80 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH81 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH82 : (CopyMaxState original copied n mx_3 )) (PreH83 : (LcmPrefixState copied n mx_3 all_2 )) (PreH84 : (Permutation copied sorted )) (PreH85 : (DivisorBestState original mx_3 q 0 ans )) (PreH86 : (a_2 <> 0)) (PreH87 : (n = ((@Zlength Z) (original)))) (PreH88 : (((@Zlength Z) (copied)) = n)) (PreH89 : (((@Zlength Z) (sorted)) = n)) (PreH90 : (1 <= n)) (PreH91 : (n <= 2000)) (PreH92 : (1 <= all)) (PreH93 : (all <= 1000000000)) (PreH94 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH95 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH96 : (CopyMaxState original copied n all )) (PreH97 : (LcmPrefixState copied n all all )) (PreH98 : (Permutation copied sorted )) (PreH99 : (Permutation copied sorted )) (PreH100 : (((@Zlength Z) (sorted)) = n)) (PreH101 : (all = mx_2)) (PreH102 : (i >= n)) (PreH103 : (a_2 <> 0)) (PreH104 : (n = ((@Zlength Z) (original)))) (PreH105 : (((@Zlength Z) (copied)) = n)) (PreH106 : (1 <= n)) (PreH107 : (n <= 2000)) (PreH108 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH109 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH110 : (1 <= mx_2)) (PreH111 : (mx_2 <= 1000000000)) (PreH112 : (0 <= i)) (PreH113 : (i <= n)) (PreH114 : (1 <= all)) (PreH115 : (all <= (mx_2 + 1 ))) (PreH116 : (CopyMaxState original copied n mx_2 )) (PreH117 : (LcmPrefixState copied i mx_2 all )) (PreH118 : (finished_i >= n)) (PreH119 : (a <> 0)) (PreH120 : (n = ((@Zlength Z) (original)))) (PreH121 : (1 <= n)) (PreH122 : (n <= 2000)) (PreH123 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH124 : (0 <= finished_i)) (PreH125 : (finished_i <= n)) (PreH126 : (0 <= mx)) (PreH127 : (mx <= 1000000000)) (PreH128 : (CopyMaxState original copied finished_i mx )) (PreH129 : (retval <> 0)) (PreH130 : (original = input_values)) (PreH131 : (n = ((@Zlength Z) (original)))) (PreH132 : (1 <= n)) (PreH133 : (n <= 2000)) (PreH134 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  TT && emp 
&&
(FnPtrSpec.cmp_int.default))
|--
(  “ (DivisorBestState input_values mx_5 q_3 (z_2 + 1 ) ans_3 ) ”
  &&  emp
&&
(FnPtrSpec.cmp_int.default))
).

Definition solver_entail_wit_12_4_split_goal_1 :=
forall (input_values: (@list Z)) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z) (a_5: Z) (mx_5: Z) (all_4: Z) (q_3: Z) (z_2: Z) (d: Z) (ans_3: Z) (i_2: Z) (present: Z) (count: Z) (l: Z)  (PreH1 : (count <= ans_3)) (PreH2 : (l = d)) (PreH3 : (present = 0)) (PreH4 : (i_2 >= n)) (PreH5 : (a_5 <> 0)) (PreH6 : (n = ((@Zlength Z) (original)))) (PreH7 : (((@Zlength Z) (copied)) = n)) (PreH8 : (((@Zlength Z) (sorted)) = n)) (PreH9 : (1 <= n)) (PreH10 : (n <= 2000)) (PreH11 : (1 <= mx_5)) (PreH12 : (mx_5 <= 1000000000)) (PreH13 : (all_4 = mx_5)) (PreH14 : (1 <= q_3)) (PreH15 : (q_3 <= 31623)) (PreH16 : ((q_3 * q_3 ) <= mx_5)) (PreH17 : ((mx_5 % ( q_3 ) ) = 0)) (PreH18 : (0 <= z_2)) (PreH19 : (z_2 < 2)) (PreH20 : (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0))) (PreH21 : (1 <= d)) (PreH22 : (d <= mx_5)) (PreH23 : (0 <= ans_3)) (PreH24 : (ans_3 <= n)) (PreH25 : (0 <= i_2)) (PreH26 : (i_2 <= n)) (PreH27 : (0 <= present)) (PreH28 : (present <= 1)) (PreH29 : (0 <= count)) (PreH30 : (count <= i_2)) (PreH31 : (1 <= l)) (PreH32 : (l <= (d + 1 ))) (PreH33 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH34 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH35 : (CopyMaxState original copied n mx_5 )) (PreH36 : (LcmPrefixState copied n mx_5 all_4 )) (PreH37 : (Permutation copied sorted )) (PreH38 : (DivisorBestState original mx_5 q_3 z_2 ans_3 )) (PreH39 : (DivisorScanState sorted d i_2 present count l )) (PreH40 : (z < 2)) (PreH41 : (a_4 <> 0)) (PreH42 : (n = ((@Zlength Z) (original)))) (PreH43 : (((@Zlength Z) (copied)) = n)) (PreH44 : (((@Zlength Z) (sorted)) = n)) (PreH45 : (1 <= n)) (PreH46 : (n <= 2000)) (PreH47 : (1 <= mx_4)) (PreH48 : (mx_4 <= 1000000000)) (PreH49 : (all_3 = mx_4)) (PreH50 : (1 <= q_2)) (PreH51 : (q_2 <= 31623)) (PreH52 : ((q_2 * q_2 ) <= mx_4)) (PreH53 : ((mx_4 % ( q_2 ) ) = 0)) (PreH54 : (0 <= z)) (PreH55 : (z <= 2)) (PreH56 : (0 <= ans_2)) (PreH57 : (ans_2 <= n)) (PreH58 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH59 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH60 : (CopyMaxState original copied n mx_4 )) (PreH61 : (LcmPrefixState copied n mx_4 all_3 )) (PreH62 : (Permutation copied sorted )) (PreH63 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH64 : ((mx_3 % ( q ) ) = 0)) (PreH65 : ((q * q ) <= mx_3)) (PreH66 : (a_3 <> 0)) (PreH67 : (n = ((@Zlength Z) (original)))) (PreH68 : (((@Zlength Z) (copied)) = n)) (PreH69 : (((@Zlength Z) (sorted)) = n)) (PreH70 : (1 <= n)) (PreH71 : (n <= 2000)) (PreH72 : (1 <= mx_3)) (PreH73 : (mx_3 <= 1000000000)) (PreH74 : (all_2 = mx_3)) (PreH75 : (1 <= q)) (PreH76 : (q <= 31624)) (PreH77 : (0 <= ans)) (PreH78 : (ans <= n)) (PreH79 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH80 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH81 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH82 : (CopyMaxState original copied n mx_3 )) (PreH83 : (LcmPrefixState copied n mx_3 all_2 )) (PreH84 : (Permutation copied sorted )) (PreH85 : (DivisorBestState original mx_3 q 0 ans )) (PreH86 : (a_2 <> 0)) (PreH87 : (n = ((@Zlength Z) (original)))) (PreH88 : (((@Zlength Z) (copied)) = n)) (PreH89 : (((@Zlength Z) (sorted)) = n)) (PreH90 : (1 <= n)) (PreH91 : (n <= 2000)) (PreH92 : (1 <= all)) (PreH93 : (all <= 1000000000)) (PreH94 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH95 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH96 : (CopyMaxState original copied n all )) (PreH97 : (LcmPrefixState copied n all all )) (PreH98 : (Permutation copied sorted )) (PreH99 : (Permutation copied sorted )) (PreH100 : (((@Zlength Z) (sorted)) = n)) (PreH101 : (all = mx_2)) (PreH102 : (i >= n)) (PreH103 : (a_2 <> 0)) (PreH104 : (n = ((@Zlength Z) (original)))) (PreH105 : (((@Zlength Z) (copied)) = n)) (PreH106 : (1 <= n)) (PreH107 : (n <= 2000)) (PreH108 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH109 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH110 : (1 <= mx_2)) (PreH111 : (mx_2 <= 1000000000)) (PreH112 : (0 <= i)) (PreH113 : (i <= n)) (PreH114 : (1 <= all)) (PreH115 : (all <= (mx_2 + 1 ))) (PreH116 : (CopyMaxState original copied n mx_2 )) (PreH117 : (LcmPrefixState copied i mx_2 all )) (PreH118 : (finished_i >= n)) (PreH119 : (a <> 0)) (PreH120 : (n = ((@Zlength Z) (original)))) (PreH121 : (1 <= n)) (PreH122 : (n <= 2000)) (PreH123 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH124 : (0 <= finished_i)) (PreH125 : (finished_i <= n)) (PreH126 : (0 <= mx)) (PreH127 : (mx <= 1000000000)) (PreH128 : (CopyMaxState original copied finished_i mx )) (PreH129 : (retval <> 0)) (PreH130 : (original = input_values)) (PreH131 : (n = ((@Zlength Z) (original)))) (PreH132 : (1 <= n)) (PreH133 : (n <= 2000)) (PreH134 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  (DivisorBestState input_values mx_5 q_3 (z_2 + 1 ) ans_3 )
.

Definition solver_entail_wit_13 :=
(
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z)  (PreH1 : ((q * q ) > mx_3)) (PreH2 : (a_3 <> 0)) (PreH3 : (n = ((@Zlength Z) (original)))) (PreH4 : (((@Zlength Z) (copied)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (1 <= mx_3)) (PreH9 : (mx_3 <= 1000000000)) (PreH10 : (all_2 = mx_3)) (PreH11 : (1 <= q)) (PreH12 : (q <= 31624)) (PreH13 : (0 <= ans)) (PreH14 : (ans <= n)) (PreH15 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH18 : (CopyMaxState original copied n mx_3 )) (PreH19 : (LcmPrefixState copied n mx_3 all_2 )) (PreH20 : (Permutation copied sorted )) (PreH21 : (DivisorBestState original mx_3 q 0 ans )) (PreH22 : (a_2 <> 0)) (PreH23 : (n = ((@Zlength Z) (original)))) (PreH24 : (((@Zlength Z) (copied)) = n)) (PreH25 : (((@Zlength Z) (sorted)) = n)) (PreH26 : (1 <= n)) (PreH27 : (n <= 2000)) (PreH28 : (1 <= all)) (PreH29 : (all <= 1000000000)) (PreH30 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH32 : (CopyMaxState original copied n all )) (PreH33 : (LcmPrefixState copied n all all )) (PreH34 : (Permutation copied sorted )) (PreH35 : (Permutation copied sorted )) (PreH36 : (((@Zlength Z) (sorted)) = n)) (PreH37 : (all = mx_2)) (PreH38 : (i >= n)) (PreH39 : (a_2 <> 0)) (PreH40 : (n = ((@Zlength Z) (original)))) (PreH41 : (((@Zlength Z) (copied)) = n)) (PreH42 : (1 <= n)) (PreH43 : (n <= 2000)) (PreH44 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH45 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH46 : (1 <= mx_2)) (PreH47 : (mx_2 <= 1000000000)) (PreH48 : (0 <= i)) (PreH49 : (i <= n)) (PreH50 : (1 <= all)) (PreH51 : (all <= (mx_2 + 1 ))) (PreH52 : (CopyMaxState original copied n mx_2 )) (PreH53 : (LcmPrefixState copied i mx_2 all )) (PreH54 : (finished_i >= n)) (PreH55 : (a <> 0)) (PreH56 : (n = ((@Zlength Z) (original)))) (PreH57 : (1 <= n)) (PreH58 : (n <= 2000)) (PreH59 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH60 : (0 <= finished_i)) (PreH61 : (finished_i <= n)) (PreH62 : (0 <= mx)) (PreH63 : (mx <= 1000000000)) (PreH64 : (CopyMaxState original copied finished_i mx )) (PreH65 : (retval <> 0)) (PreH66 : (original = input_values)) (PreH67 : (n = ((@Zlength Z) (original)))) (PreH68 : (1 <= n)) (PreH69 : (n <= 2000)) (PreH70 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  (IntArray.full input n original )
  **  (IntArray.full a_3 n sorted )
&&
(FnPtrSpec.cmp_int.default))
|--
(  “ (a_3 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= mx_3) ”
  &&  “ (mx_3 <= 1000000000) ”
  &&  “ (mx_3 = mx_3) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= n) ”
  &&  “ (Spec original ans ) ”
  &&  “ ((q * q ) > mx_3) ”
  &&  “ (a_3 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= mx_3) ”
  &&  “ (mx_3 <= 1000000000) ”
  &&  “ (mx_3 = mx_3) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 31624) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= n) ”
  &&  “ (((q - 1 ) * (q - 1 ) ) <= mx_3) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n mx_3 ) ”
  &&  “ (LcmPrefixState copied n mx_3 mx_3 ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (DivisorBestState original mx_3 q 0 ans ) ”
  &&  “ (a_2 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= all) ”
  &&  “ (all <= 1000000000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n all ) ”
  &&  “ (LcmPrefixState copied n all all ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (all = mx_2) ”
  &&  “ (i >= n) ”
  &&  “ (a_2 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000))) ”
  &&  “ (1 <= mx_2) ”
  &&  “ (mx_2 <= 1000000000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= all) ”
  &&  “ (all <= (mx_2 + 1 )) ”
  &&  “ (CopyMaxState original copied n mx_2 ) ”
  &&  “ (LcmPrefixState copied i mx_2 all ) ”
  &&  “ (finished_i >= n) ”
  &&  “ (a <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ (0 <= finished_i) ”
  &&  “ (finished_i <= n) ”
  &&  “ (0 <= mx) ”
  &&  “ (mx <= 1000000000) ”
  &&  “ (CopyMaxState original copied finished_i mx ) ”
  &&  “ (retval <> 0) ”
  &&  “ (original = input_values) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  (IntArray.full input n original )
  **  (IntArray.full a_3 n sorted )
&&
(FnPtrSpec.cmp_int.default))
) \/
(
forall (input_values: (@list Z)) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z)  (PreH1 : ((q * q ) > mx_3)) (PreH2 : (a_3 <> 0)) (PreH3 : (n = ((@Zlength Z) (original)))) (PreH4 : (((@Zlength Z) (copied)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (1 <= mx_3)) (PreH9 : (mx_3 <= 1000000000)) (PreH10 : (all_2 = mx_3)) (PreH11 : (1 <= q)) (PreH12 : (q <= 31624)) (PreH13 : (0 <= ans)) (PreH14 : (ans <= n)) (PreH15 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH18 : (CopyMaxState original copied n mx_3 )) (PreH19 : (LcmPrefixState copied n mx_3 all_2 )) (PreH20 : (Permutation copied sorted )) (PreH21 : (DivisorBestState original mx_3 q 0 ans )) (PreH22 : (a_2 <> 0)) (PreH23 : (n = ((@Zlength Z) (original)))) (PreH24 : (((@Zlength Z) (copied)) = n)) (PreH25 : (((@Zlength Z) (sorted)) = n)) (PreH26 : (1 <= n)) (PreH27 : (n <= 2000)) (PreH28 : (1 <= all)) (PreH29 : (all <= 1000000000)) (PreH30 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH32 : (CopyMaxState original copied n all )) (PreH33 : (LcmPrefixState copied n all all )) (PreH34 : (Permutation copied sorted )) (PreH35 : (Permutation copied sorted )) (PreH36 : (((@Zlength Z) (sorted)) = n)) (PreH37 : (all = mx_2)) (PreH38 : (i >= n)) (PreH39 : (a_2 <> 0)) (PreH40 : (n = ((@Zlength Z) (original)))) (PreH41 : (((@Zlength Z) (copied)) = n)) (PreH42 : (1 <= n)) (PreH43 : (n <= 2000)) (PreH44 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH45 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH46 : (1 <= mx_2)) (PreH47 : (mx_2 <= 1000000000)) (PreH48 : (0 <= i)) (PreH49 : (i <= n)) (PreH50 : (1 <= all)) (PreH51 : (all <= (mx_2 + 1 ))) (PreH52 : (CopyMaxState original copied n mx_2 )) (PreH53 : (LcmPrefixState copied i mx_2 all )) (PreH54 : (finished_i >= n)) (PreH55 : (a <> 0)) (PreH56 : (n = ((@Zlength Z) (original)))) (PreH57 : (1 <= n)) (PreH58 : (n <= 2000)) (PreH59 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH60 : (0 <= finished_i)) (PreH61 : (finished_i <= n)) (PreH62 : (0 <= mx)) (PreH63 : (mx <= 1000000000)) (PreH64 : (CopyMaxState original copied finished_i mx )) (PreH65 : (retval <> 0)) (PreH66 : (original = input_values)) (PreH67 : (n = ((@Zlength Z) (original)))) (PreH68 : (1 <= n)) (PreH69 : (n <= 2000)) (PreH70 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  TT && emp 
&&
(FnPtrSpec.cmp_int.default))
|--
(  “ (Spec input_values ans ) ”
  &&  emp
&&
(FnPtrSpec.cmp_int.default))
).

Definition solver_entail_wit_13_split_goal_1 :=
forall (input_values: (@list Z)) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z)  (PreH1 : ((q * q ) > mx_3)) (PreH2 : (a_3 <> 0)) (PreH3 : (n = ((@Zlength Z) (original)))) (PreH4 : (((@Zlength Z) (copied)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (1 <= mx_3)) (PreH9 : (mx_3 <= 1000000000)) (PreH10 : (all_2 = mx_3)) (PreH11 : (1 <= q)) (PreH12 : (q <= 31624)) (PreH13 : (0 <= ans)) (PreH14 : (ans <= n)) (PreH15 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH18 : (CopyMaxState original copied n mx_3 )) (PreH19 : (LcmPrefixState copied n mx_3 all_2 )) (PreH20 : (Permutation copied sorted )) (PreH21 : (DivisorBestState original mx_3 q 0 ans )) (PreH22 : (a_2 <> 0)) (PreH23 : (n = ((@Zlength Z) (original)))) (PreH24 : (((@Zlength Z) (copied)) = n)) (PreH25 : (((@Zlength Z) (sorted)) = n)) (PreH26 : (1 <= n)) (PreH27 : (n <= 2000)) (PreH28 : (1 <= all)) (PreH29 : (all <= 1000000000)) (PreH30 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH32 : (CopyMaxState original copied n all )) (PreH33 : (LcmPrefixState copied n all all )) (PreH34 : (Permutation copied sorted )) (PreH35 : (Permutation copied sorted )) (PreH36 : (((@Zlength Z) (sorted)) = n)) (PreH37 : (all = mx_2)) (PreH38 : (i >= n)) (PreH39 : (a_2 <> 0)) (PreH40 : (n = ((@Zlength Z) (original)))) (PreH41 : (((@Zlength Z) (copied)) = n)) (PreH42 : (1 <= n)) (PreH43 : (n <= 2000)) (PreH44 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH45 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH46 : (1 <= mx_2)) (PreH47 : (mx_2 <= 1000000000)) (PreH48 : (0 <= i)) (PreH49 : (i <= n)) (PreH50 : (1 <= all)) (PreH51 : (all <= (mx_2 + 1 ))) (PreH52 : (CopyMaxState original copied n mx_2 )) (PreH53 : (LcmPrefixState copied i mx_2 all )) (PreH54 : (finished_i >= n)) (PreH55 : (a <> 0)) (PreH56 : (n = ((@Zlength Z) (original)))) (PreH57 : (1 <= n)) (PreH58 : (n <= 2000)) (PreH59 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH60 : (0 <= finished_i)) (PreH61 : (finished_i <= n)) (PreH62 : (0 <= mx)) (PreH63 : (mx <= 1000000000)) (PreH64 : (CopyMaxState original copied finished_i mx )) (PreH65 : (retval <> 0)) (PreH66 : (original = input_values)) (PreH67 : (n = ((@Zlength Z) (original)))) (PreH68 : (1 <= n)) (PreH69 : (n <= 2000)) (PreH70 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  (Spec input_values ans )
.

Definition solver_entail_wit_14_1 :=
(
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z)  (PreH1 : (z >= 2)) (PreH2 : (a_4 <> 0)) (PreH3 : (n = ((@Zlength Z) (original)))) (PreH4 : (((@Zlength Z) (copied)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (1 <= mx_4)) (PreH9 : (mx_4 <= 1000000000)) (PreH10 : (all_3 = mx_4)) (PreH11 : (1 <= q_2)) (PreH12 : (q_2 <= 31623)) (PreH13 : ((q_2 * q_2 ) <= mx_4)) (PreH14 : ((mx_4 % ( q_2 ) ) = 0)) (PreH15 : (0 <= z)) (PreH16 : (z <= 2)) (PreH17 : (0 <= ans_2)) (PreH18 : (ans_2 <= n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH21 : (CopyMaxState original copied n mx_4 )) (PreH22 : (LcmPrefixState copied n mx_4 all_3 )) (PreH23 : (Permutation copied sorted )) (PreH24 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH25 : ((mx_3 % ( q ) ) = 0)) (PreH26 : ((q * q ) <= mx_3)) (PreH27 : (a_3 <> 0)) (PreH28 : (n = ((@Zlength Z) (original)))) (PreH29 : (((@Zlength Z) (copied)) = n)) (PreH30 : (((@Zlength Z) (sorted)) = n)) (PreH31 : (1 <= n)) (PreH32 : (n <= 2000)) (PreH33 : (1 <= mx_3)) (PreH34 : (mx_3 <= 1000000000)) (PreH35 : (all_2 = mx_3)) (PreH36 : (1 <= q)) (PreH37 : (q <= 31624)) (PreH38 : (0 <= ans)) (PreH39 : (ans <= n)) (PreH40 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH41 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH42 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH43 : (CopyMaxState original copied n mx_3 )) (PreH44 : (LcmPrefixState copied n mx_3 all_2 )) (PreH45 : (Permutation copied sorted )) (PreH46 : (DivisorBestState original mx_3 q 0 ans )) (PreH47 : (a_2 <> 0)) (PreH48 : (n = ((@Zlength Z) (original)))) (PreH49 : (((@Zlength Z) (copied)) = n)) (PreH50 : (((@Zlength Z) (sorted)) = n)) (PreH51 : (1 <= n)) (PreH52 : (n <= 2000)) (PreH53 : (1 <= all)) (PreH54 : (all <= 1000000000)) (PreH55 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH56 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH57 : (CopyMaxState original copied n all )) (PreH58 : (LcmPrefixState copied n all all )) (PreH59 : (Permutation copied sorted )) (PreH60 : (Permutation copied sorted )) (PreH61 : (((@Zlength Z) (sorted)) = n)) (PreH62 : (all = mx_2)) (PreH63 : (i >= n)) (PreH64 : (a_2 <> 0)) (PreH65 : (n = ((@Zlength Z) (original)))) (PreH66 : (((@Zlength Z) (copied)) = n)) (PreH67 : (1 <= n)) (PreH68 : (n <= 2000)) (PreH69 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH70 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH71 : (1 <= mx_2)) (PreH72 : (mx_2 <= 1000000000)) (PreH73 : (0 <= i)) (PreH74 : (i <= n)) (PreH75 : (1 <= all)) (PreH76 : (all <= (mx_2 + 1 ))) (PreH77 : (CopyMaxState original copied n mx_2 )) (PreH78 : (LcmPrefixState copied i mx_2 all )) (PreH79 : (finished_i >= n)) (PreH80 : (a <> 0)) (PreH81 : (n = ((@Zlength Z) (original)))) (PreH82 : (1 <= n)) (PreH83 : (n <= 2000)) (PreH84 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH85 : (0 <= finished_i)) (PreH86 : (finished_i <= n)) (PreH87 : (0 <= mx)) (PreH88 : (mx <= 1000000000)) (PreH89 : (CopyMaxState original copied finished_i mx )) (PreH90 : (retval <> 0)) (PreH91 : (original = input_values)) (PreH92 : (n = ((@Zlength Z) (original)))) (PreH93 : (1 <= n)) (PreH94 : (n <= 2000)) (PreH95 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  (IntArray.full input n original )
  **  (IntArray.full a_4 n sorted )
&&
(FnPtrSpec.cmp_int.default))
|--
(  “ (a_4 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= mx_4) ”
  &&  “ (mx_4 <= 1000000000) ”
  &&  “ (all_3 = mx_4) ”
  &&  “ (1 <= (q_2 + 1 )) ”
  &&  “ ((q_2 + 1 ) <= 31624) ”
  &&  “ (0 <= ans_2) ”
  &&  “ (ans_2 <= n) ”
  &&  “ ((((q_2 + 1 ) - 1 ) * ((q_2 + 1 ) - 1 ) ) <= mx_4) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n mx_4 ) ”
  &&  “ (LcmPrefixState copied n mx_4 all_3 ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (DivisorBestState original mx_4 (q_2 + 1 ) 0 ans_2 ) ”
  &&  “ (a_2 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= all) ”
  &&  “ (all <= 1000000000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n all ) ”
  &&  “ (LcmPrefixState copied n all all ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (all = mx_2) ”
  &&  “ (i >= n) ”
  &&  “ (a_2 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000))) ”
  &&  “ (1 <= mx_2) ”
  &&  “ (mx_2 <= 1000000000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= all) ”
  &&  “ (all <= (mx_2 + 1 )) ”
  &&  “ (CopyMaxState original copied n mx_2 ) ”
  &&  “ (LcmPrefixState copied i mx_2 all ) ”
  &&  “ (finished_i >= n) ”
  &&  “ (a <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ (0 <= finished_i) ”
  &&  “ (finished_i <= n) ”
  &&  “ (0 <= mx) ”
  &&  “ (mx <= 1000000000) ”
  &&  “ (CopyMaxState original copied finished_i mx ) ”
  &&  “ (retval <> 0) ”
  &&  “ (original = input_values) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  (IntArray.full input n original )
  **  (IntArray.full a_4 n sorted )
&&
(FnPtrSpec.cmp_int.default))
) \/
(
forall (input_values: (@list Z)) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z)  (PreH1 : (z >= 2)) (PreH2 : (a_4 <> 0)) (PreH3 : (n = ((@Zlength Z) (original)))) (PreH4 : (((@Zlength Z) (copied)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (1 <= mx_4)) (PreH9 : (mx_4 <= 1000000000)) (PreH10 : (all_3 = mx_4)) (PreH11 : (1 <= q_2)) (PreH12 : (q_2 <= 31623)) (PreH13 : ((q_2 * q_2 ) <= mx_4)) (PreH14 : ((mx_4 % ( q_2 ) ) = 0)) (PreH15 : (0 <= z)) (PreH16 : (z <= 2)) (PreH17 : (0 <= ans_2)) (PreH18 : (ans_2 <= n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH21 : (CopyMaxState original copied n mx_4 )) (PreH22 : (LcmPrefixState copied n mx_4 all_3 )) (PreH23 : (Permutation copied sorted )) (PreH24 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH25 : ((mx_3 % ( q ) ) = 0)) (PreH26 : ((q * q ) <= mx_3)) (PreH27 : (a_3 <> 0)) (PreH28 : (n = ((@Zlength Z) (original)))) (PreH29 : (((@Zlength Z) (copied)) = n)) (PreH30 : (((@Zlength Z) (sorted)) = n)) (PreH31 : (1 <= n)) (PreH32 : (n <= 2000)) (PreH33 : (1 <= mx_3)) (PreH34 : (mx_3 <= 1000000000)) (PreH35 : (all_2 = mx_3)) (PreH36 : (1 <= q)) (PreH37 : (q <= 31624)) (PreH38 : (0 <= ans)) (PreH39 : (ans <= n)) (PreH40 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH41 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH42 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH43 : (CopyMaxState original copied n mx_3 )) (PreH44 : (LcmPrefixState copied n mx_3 all_2 )) (PreH45 : (Permutation copied sorted )) (PreH46 : (DivisorBestState original mx_3 q 0 ans )) (PreH47 : (a_2 <> 0)) (PreH48 : (n = ((@Zlength Z) (original)))) (PreH49 : (((@Zlength Z) (copied)) = n)) (PreH50 : (((@Zlength Z) (sorted)) = n)) (PreH51 : (1 <= n)) (PreH52 : (n <= 2000)) (PreH53 : (1 <= all)) (PreH54 : (all <= 1000000000)) (PreH55 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH56 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH57 : (CopyMaxState original copied n all )) (PreH58 : (LcmPrefixState copied n all all )) (PreH59 : (Permutation copied sorted )) (PreH60 : (Permutation copied sorted )) (PreH61 : (((@Zlength Z) (sorted)) = n)) (PreH62 : (all = mx_2)) (PreH63 : (i >= n)) (PreH64 : (a_2 <> 0)) (PreH65 : (n = ((@Zlength Z) (original)))) (PreH66 : (((@Zlength Z) (copied)) = n)) (PreH67 : (1 <= n)) (PreH68 : (n <= 2000)) (PreH69 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH70 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH71 : (1 <= mx_2)) (PreH72 : (mx_2 <= 1000000000)) (PreH73 : (0 <= i)) (PreH74 : (i <= n)) (PreH75 : (1 <= all)) (PreH76 : (all <= (mx_2 + 1 ))) (PreH77 : (CopyMaxState original copied n mx_2 )) (PreH78 : (LcmPrefixState copied i mx_2 all )) (PreH79 : (finished_i >= n)) (PreH80 : (a <> 0)) (PreH81 : (n = ((@Zlength Z) (original)))) (PreH82 : (1 <= n)) (PreH83 : (n <= 2000)) (PreH84 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH85 : (0 <= finished_i)) (PreH86 : (finished_i <= n)) (PreH87 : (0 <= mx)) (PreH88 : (mx <= 1000000000)) (PreH89 : (CopyMaxState original copied finished_i mx )) (PreH90 : (retval <> 0)) (PreH91 : (original = input_values)) (PreH92 : (n = ((@Zlength Z) (original)))) (PreH93 : (1 <= n)) (PreH94 : (n <= 2000)) (PreH95 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  TT && emp 
&&
(FnPtrSpec.cmp_int.default))
|--
(  “ (DivisorBestState input_values mx_4 (q_2 + 1 ) 0 ans_2 ) ”
  &&  “ ((((q_2 + 1 ) - 1 ) * ((q_2 + 1 ) - 1 ) ) <= mx_4) ”
  &&  emp
&&
(FnPtrSpec.cmp_int.default))
).

Definition solver_entail_wit_14_1_split_goal_1 :=
forall (input_values: (@list Z)) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z)  (PreH1 : (z >= 2)) (PreH2 : (a_4 <> 0)) (PreH3 : (n = ((@Zlength Z) (original)))) (PreH4 : (((@Zlength Z) (copied)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (1 <= mx_4)) (PreH9 : (mx_4 <= 1000000000)) (PreH10 : (all_3 = mx_4)) (PreH11 : (1 <= q_2)) (PreH12 : (q_2 <= 31623)) (PreH13 : ((q_2 * q_2 ) <= mx_4)) (PreH14 : ((mx_4 % ( q_2 ) ) = 0)) (PreH15 : (0 <= z)) (PreH16 : (z <= 2)) (PreH17 : (0 <= ans_2)) (PreH18 : (ans_2 <= n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH21 : (CopyMaxState original copied n mx_4 )) (PreH22 : (LcmPrefixState copied n mx_4 all_3 )) (PreH23 : (Permutation copied sorted )) (PreH24 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH25 : ((mx_3 % ( q ) ) = 0)) (PreH26 : ((q * q ) <= mx_3)) (PreH27 : (a_3 <> 0)) (PreH28 : (n = ((@Zlength Z) (original)))) (PreH29 : (((@Zlength Z) (copied)) = n)) (PreH30 : (((@Zlength Z) (sorted)) = n)) (PreH31 : (1 <= n)) (PreH32 : (n <= 2000)) (PreH33 : (1 <= mx_3)) (PreH34 : (mx_3 <= 1000000000)) (PreH35 : (all_2 = mx_3)) (PreH36 : (1 <= q)) (PreH37 : (q <= 31624)) (PreH38 : (0 <= ans)) (PreH39 : (ans <= n)) (PreH40 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH41 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH42 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH43 : (CopyMaxState original copied n mx_3 )) (PreH44 : (LcmPrefixState copied n mx_3 all_2 )) (PreH45 : (Permutation copied sorted )) (PreH46 : (DivisorBestState original mx_3 q 0 ans )) (PreH47 : (a_2 <> 0)) (PreH48 : (n = ((@Zlength Z) (original)))) (PreH49 : (((@Zlength Z) (copied)) = n)) (PreH50 : (((@Zlength Z) (sorted)) = n)) (PreH51 : (1 <= n)) (PreH52 : (n <= 2000)) (PreH53 : (1 <= all)) (PreH54 : (all <= 1000000000)) (PreH55 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH56 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH57 : (CopyMaxState original copied n all )) (PreH58 : (LcmPrefixState copied n all all )) (PreH59 : (Permutation copied sorted )) (PreH60 : (Permutation copied sorted )) (PreH61 : (((@Zlength Z) (sorted)) = n)) (PreH62 : (all = mx_2)) (PreH63 : (i >= n)) (PreH64 : (a_2 <> 0)) (PreH65 : (n = ((@Zlength Z) (original)))) (PreH66 : (((@Zlength Z) (copied)) = n)) (PreH67 : (1 <= n)) (PreH68 : (n <= 2000)) (PreH69 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH70 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH71 : (1 <= mx_2)) (PreH72 : (mx_2 <= 1000000000)) (PreH73 : (0 <= i)) (PreH74 : (i <= n)) (PreH75 : (1 <= all)) (PreH76 : (all <= (mx_2 + 1 ))) (PreH77 : (CopyMaxState original copied n mx_2 )) (PreH78 : (LcmPrefixState copied i mx_2 all )) (PreH79 : (finished_i >= n)) (PreH80 : (a <> 0)) (PreH81 : (n = ((@Zlength Z) (original)))) (PreH82 : (1 <= n)) (PreH83 : (n <= 2000)) (PreH84 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH85 : (0 <= finished_i)) (PreH86 : (finished_i <= n)) (PreH87 : (0 <= mx)) (PreH88 : (mx <= 1000000000)) (PreH89 : (CopyMaxState original copied finished_i mx )) (PreH90 : (retval <> 0)) (PreH91 : (original = input_values)) (PreH92 : (n = ((@Zlength Z) (original)))) (PreH93 : (1 <= n)) (PreH94 : (n <= 2000)) (PreH95 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  (DivisorBestState input_values mx_4 (q_2 + 1 ) 0 ans_2 )
.

Definition solver_entail_wit_14_1_split_goal_2 :=
forall (input_values: (@list Z)) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z)  (PreH1 : (z >= 2)) (PreH2 : (a_4 <> 0)) (PreH3 : (n = ((@Zlength Z) (original)))) (PreH4 : (((@Zlength Z) (copied)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (1 <= mx_4)) (PreH9 : (mx_4 <= 1000000000)) (PreH10 : (all_3 = mx_4)) (PreH11 : (1 <= q_2)) (PreH12 : (q_2 <= 31623)) (PreH13 : ((q_2 * q_2 ) <= mx_4)) (PreH14 : ((mx_4 % ( q_2 ) ) = 0)) (PreH15 : (0 <= z)) (PreH16 : (z <= 2)) (PreH17 : (0 <= ans_2)) (PreH18 : (ans_2 <= n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH21 : (CopyMaxState original copied n mx_4 )) (PreH22 : (LcmPrefixState copied n mx_4 all_3 )) (PreH23 : (Permutation copied sorted )) (PreH24 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH25 : ((mx_3 % ( q ) ) = 0)) (PreH26 : ((q * q ) <= mx_3)) (PreH27 : (a_3 <> 0)) (PreH28 : (n = ((@Zlength Z) (original)))) (PreH29 : (((@Zlength Z) (copied)) = n)) (PreH30 : (((@Zlength Z) (sorted)) = n)) (PreH31 : (1 <= n)) (PreH32 : (n <= 2000)) (PreH33 : (1 <= mx_3)) (PreH34 : (mx_3 <= 1000000000)) (PreH35 : (all_2 = mx_3)) (PreH36 : (1 <= q)) (PreH37 : (q <= 31624)) (PreH38 : (0 <= ans)) (PreH39 : (ans <= n)) (PreH40 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH41 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH42 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH43 : (CopyMaxState original copied n mx_3 )) (PreH44 : (LcmPrefixState copied n mx_3 all_2 )) (PreH45 : (Permutation copied sorted )) (PreH46 : (DivisorBestState original mx_3 q 0 ans )) (PreH47 : (a_2 <> 0)) (PreH48 : (n = ((@Zlength Z) (original)))) (PreH49 : (((@Zlength Z) (copied)) = n)) (PreH50 : (((@Zlength Z) (sorted)) = n)) (PreH51 : (1 <= n)) (PreH52 : (n <= 2000)) (PreH53 : (1 <= all)) (PreH54 : (all <= 1000000000)) (PreH55 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH56 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH57 : (CopyMaxState original copied n all )) (PreH58 : (LcmPrefixState copied n all all )) (PreH59 : (Permutation copied sorted )) (PreH60 : (Permutation copied sorted )) (PreH61 : (((@Zlength Z) (sorted)) = n)) (PreH62 : (all = mx_2)) (PreH63 : (i >= n)) (PreH64 : (a_2 <> 0)) (PreH65 : (n = ((@Zlength Z) (original)))) (PreH66 : (((@Zlength Z) (copied)) = n)) (PreH67 : (1 <= n)) (PreH68 : (n <= 2000)) (PreH69 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH70 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH71 : (1 <= mx_2)) (PreH72 : (mx_2 <= 1000000000)) (PreH73 : (0 <= i)) (PreH74 : (i <= n)) (PreH75 : (1 <= all)) (PreH76 : (all <= (mx_2 + 1 ))) (PreH77 : (CopyMaxState original copied n mx_2 )) (PreH78 : (LcmPrefixState copied i mx_2 all )) (PreH79 : (finished_i >= n)) (PreH80 : (a <> 0)) (PreH81 : (n = ((@Zlength Z) (original)))) (PreH82 : (1 <= n)) (PreH83 : (n <= 2000)) (PreH84 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH85 : (0 <= finished_i)) (PreH86 : (finished_i <= n)) (PreH87 : (0 <= mx)) (PreH88 : (mx <= 1000000000)) (PreH89 : (CopyMaxState original copied finished_i mx )) (PreH90 : (retval <> 0)) (PreH91 : (original = input_values)) (PreH92 : (n = ((@Zlength Z) (original)))) (PreH93 : (1 <= n)) (PreH94 : (n <= 2000)) (PreH95 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  ((((q_2 + 1 ) - 1 ) * ((q_2 + 1 ) - 1 ) ) <= mx_4)
.

Definition solver_entail_wit_14_2 :=
(
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z)  (PreH1 : ((mx_3 % ( q ) ) <> 0)) (PreH2 : ((q * q ) <= mx_3)) (PreH3 : (a_3 <> 0)) (PreH4 : (n = ((@Zlength Z) (original)))) (PreH5 : (((@Zlength Z) (copied)) = n)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 2000)) (PreH9 : (1 <= mx_3)) (PreH10 : (mx_3 <= 1000000000)) (PreH11 : (all_2 = mx_3)) (PreH12 : (1 <= q)) (PreH13 : (q <= 31624)) (PreH14 : (0 <= ans)) (PreH15 : (ans <= n)) (PreH16 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH19 : (CopyMaxState original copied n mx_3 )) (PreH20 : (LcmPrefixState copied n mx_3 all_2 )) (PreH21 : (Permutation copied sorted )) (PreH22 : (DivisorBestState original mx_3 q 0 ans )) (PreH23 : (a_2 <> 0)) (PreH24 : (n = ((@Zlength Z) (original)))) (PreH25 : (((@Zlength Z) (copied)) = n)) (PreH26 : (((@Zlength Z) (sorted)) = n)) (PreH27 : (1 <= n)) (PreH28 : (n <= 2000)) (PreH29 : (1 <= all)) (PreH30 : (all <= 1000000000)) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH33 : (CopyMaxState original copied n all )) (PreH34 : (LcmPrefixState copied n all all )) (PreH35 : (Permutation copied sorted )) (PreH36 : (Permutation copied sorted )) (PreH37 : (((@Zlength Z) (sorted)) = n)) (PreH38 : (all = mx_2)) (PreH39 : (i >= n)) (PreH40 : (a_2 <> 0)) (PreH41 : (n = ((@Zlength Z) (original)))) (PreH42 : (((@Zlength Z) (copied)) = n)) (PreH43 : (1 <= n)) (PreH44 : (n <= 2000)) (PreH45 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH46 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH47 : (1 <= mx_2)) (PreH48 : (mx_2 <= 1000000000)) (PreH49 : (0 <= i)) (PreH50 : (i <= n)) (PreH51 : (1 <= all)) (PreH52 : (all <= (mx_2 + 1 ))) (PreH53 : (CopyMaxState original copied n mx_2 )) (PreH54 : (LcmPrefixState copied i mx_2 all )) (PreH55 : (finished_i >= n)) (PreH56 : (a <> 0)) (PreH57 : (n = ((@Zlength Z) (original)))) (PreH58 : (1 <= n)) (PreH59 : (n <= 2000)) (PreH60 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH61 : (0 <= finished_i)) (PreH62 : (finished_i <= n)) (PreH63 : (0 <= mx)) (PreH64 : (mx <= 1000000000)) (PreH65 : (CopyMaxState original copied finished_i mx )) (PreH66 : (retval <> 0)) (PreH67 : (original = input_values)) (PreH68 : (n = ((@Zlength Z) (original)))) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  (IntArray.full input n original )
  **  (IntArray.full a_3 n sorted )
&&
(FnPtrSpec.cmp_int.default))
|--
(  “ (a_3 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= mx_3) ”
  &&  “ (mx_3 <= 1000000000) ”
  &&  “ (all_2 = mx_3) ”
  &&  “ (1 <= (q + 1 )) ”
  &&  “ ((q + 1 ) <= 31624) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= n) ”
  &&  “ ((((q + 1 ) - 1 ) * ((q + 1 ) - 1 ) ) <= mx_3) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n mx_3 ) ”
  &&  “ (LcmPrefixState copied n mx_3 all_2 ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (DivisorBestState original mx_3 (q + 1 ) 0 ans ) ”
  &&  “ (a_2 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= all) ”
  &&  “ (all <= 1000000000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n all ) ”
  &&  “ (LcmPrefixState copied n all all ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (all = mx_2) ”
  &&  “ (i >= n) ”
  &&  “ (a_2 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000))) ”
  &&  “ (1 <= mx_2) ”
  &&  “ (mx_2 <= 1000000000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= all) ”
  &&  “ (all <= (mx_2 + 1 )) ”
  &&  “ (CopyMaxState original copied n mx_2 ) ”
  &&  “ (LcmPrefixState copied i mx_2 all ) ”
  &&  “ (finished_i >= n) ”
  &&  “ (a <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ (0 <= finished_i) ”
  &&  “ (finished_i <= n) ”
  &&  “ (0 <= mx) ”
  &&  “ (mx <= 1000000000) ”
  &&  “ (CopyMaxState original copied finished_i mx ) ”
  &&  “ (retval <> 0) ”
  &&  “ (original = input_values) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  (IntArray.full input n original )
  **  (IntArray.full a_3 n sorted )
&&
(FnPtrSpec.cmp_int.default))
) \/
(
forall (input_values: (@list Z)) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z)  (PreH1 : ((mx_3 % ( q ) ) <> 0)) (PreH2 : ((q * q ) <= mx_3)) (PreH3 : (a_3 <> 0)) (PreH4 : (n = ((@Zlength Z) (original)))) (PreH5 : (((@Zlength Z) (copied)) = n)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 2000)) (PreH9 : (1 <= mx_3)) (PreH10 : (mx_3 <= 1000000000)) (PreH11 : (all_2 = mx_3)) (PreH12 : (1 <= q)) (PreH13 : (q <= 31624)) (PreH14 : (0 <= ans)) (PreH15 : (ans <= n)) (PreH16 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH19 : (CopyMaxState original copied n mx_3 )) (PreH20 : (LcmPrefixState copied n mx_3 all_2 )) (PreH21 : (Permutation copied sorted )) (PreH22 : (DivisorBestState original mx_3 q 0 ans )) (PreH23 : (a_2 <> 0)) (PreH24 : (n = ((@Zlength Z) (original)))) (PreH25 : (((@Zlength Z) (copied)) = n)) (PreH26 : (((@Zlength Z) (sorted)) = n)) (PreH27 : (1 <= n)) (PreH28 : (n <= 2000)) (PreH29 : (1 <= all)) (PreH30 : (all <= 1000000000)) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH33 : (CopyMaxState original copied n all )) (PreH34 : (LcmPrefixState copied n all all )) (PreH35 : (Permutation copied sorted )) (PreH36 : (Permutation copied sorted )) (PreH37 : (((@Zlength Z) (sorted)) = n)) (PreH38 : (all = mx_2)) (PreH39 : (i >= n)) (PreH40 : (a_2 <> 0)) (PreH41 : (n = ((@Zlength Z) (original)))) (PreH42 : (((@Zlength Z) (copied)) = n)) (PreH43 : (1 <= n)) (PreH44 : (n <= 2000)) (PreH45 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH46 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH47 : (1 <= mx_2)) (PreH48 : (mx_2 <= 1000000000)) (PreH49 : (0 <= i)) (PreH50 : (i <= n)) (PreH51 : (1 <= all)) (PreH52 : (all <= (mx_2 + 1 ))) (PreH53 : (CopyMaxState original copied n mx_2 )) (PreH54 : (LcmPrefixState copied i mx_2 all )) (PreH55 : (finished_i >= n)) (PreH56 : (a <> 0)) (PreH57 : (n = ((@Zlength Z) (original)))) (PreH58 : (1 <= n)) (PreH59 : (n <= 2000)) (PreH60 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH61 : (0 <= finished_i)) (PreH62 : (finished_i <= n)) (PreH63 : (0 <= mx)) (PreH64 : (mx <= 1000000000)) (PreH65 : (CopyMaxState original copied finished_i mx )) (PreH66 : (retval <> 0)) (PreH67 : (original = input_values)) (PreH68 : (n = ((@Zlength Z) (original)))) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  TT && emp 
&&
(FnPtrSpec.cmp_int.default))
|--
(  “ (DivisorBestState input_values mx_3 (q + 1 ) 0 ans ) ”
  &&  “ ((((q + 1 ) - 1 ) * ((q + 1 ) - 1 ) ) <= mx_3) ”
  &&  emp
&&
(FnPtrSpec.cmp_int.default))
).

Definition solver_entail_wit_14_2_split_goal_1 :=
forall (input_values: (@list Z)) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z)  (PreH1 : ((mx_3 % ( q ) ) <> 0)) (PreH2 : ((q * q ) <= mx_3)) (PreH3 : (a_3 <> 0)) (PreH4 : (n = ((@Zlength Z) (original)))) (PreH5 : (((@Zlength Z) (copied)) = n)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 2000)) (PreH9 : (1 <= mx_3)) (PreH10 : (mx_3 <= 1000000000)) (PreH11 : (all_2 = mx_3)) (PreH12 : (1 <= q)) (PreH13 : (q <= 31624)) (PreH14 : (0 <= ans)) (PreH15 : (ans <= n)) (PreH16 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH19 : (CopyMaxState original copied n mx_3 )) (PreH20 : (LcmPrefixState copied n mx_3 all_2 )) (PreH21 : (Permutation copied sorted )) (PreH22 : (DivisorBestState original mx_3 q 0 ans )) (PreH23 : (a_2 <> 0)) (PreH24 : (n = ((@Zlength Z) (original)))) (PreH25 : (((@Zlength Z) (copied)) = n)) (PreH26 : (((@Zlength Z) (sorted)) = n)) (PreH27 : (1 <= n)) (PreH28 : (n <= 2000)) (PreH29 : (1 <= all)) (PreH30 : (all <= 1000000000)) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH33 : (CopyMaxState original copied n all )) (PreH34 : (LcmPrefixState copied n all all )) (PreH35 : (Permutation copied sorted )) (PreH36 : (Permutation copied sorted )) (PreH37 : (((@Zlength Z) (sorted)) = n)) (PreH38 : (all = mx_2)) (PreH39 : (i >= n)) (PreH40 : (a_2 <> 0)) (PreH41 : (n = ((@Zlength Z) (original)))) (PreH42 : (((@Zlength Z) (copied)) = n)) (PreH43 : (1 <= n)) (PreH44 : (n <= 2000)) (PreH45 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH46 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH47 : (1 <= mx_2)) (PreH48 : (mx_2 <= 1000000000)) (PreH49 : (0 <= i)) (PreH50 : (i <= n)) (PreH51 : (1 <= all)) (PreH52 : (all <= (mx_2 + 1 ))) (PreH53 : (CopyMaxState original copied n mx_2 )) (PreH54 : (LcmPrefixState copied i mx_2 all )) (PreH55 : (finished_i >= n)) (PreH56 : (a <> 0)) (PreH57 : (n = ((@Zlength Z) (original)))) (PreH58 : (1 <= n)) (PreH59 : (n <= 2000)) (PreH60 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH61 : (0 <= finished_i)) (PreH62 : (finished_i <= n)) (PreH63 : (0 <= mx)) (PreH64 : (mx <= 1000000000)) (PreH65 : (CopyMaxState original copied finished_i mx )) (PreH66 : (retval <> 0)) (PreH67 : (original = input_values)) (PreH68 : (n = ((@Zlength Z) (original)))) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  (DivisorBestState input_values mx_3 (q + 1 ) 0 ans )
.

Definition solver_entail_wit_14_2_split_goal_2 :=
forall (input_values: (@list Z)) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z)  (PreH1 : ((mx_3 % ( q ) ) <> 0)) (PreH2 : ((q * q ) <= mx_3)) (PreH3 : (a_3 <> 0)) (PreH4 : (n = ((@Zlength Z) (original)))) (PreH5 : (((@Zlength Z) (copied)) = n)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 2000)) (PreH9 : (1 <= mx_3)) (PreH10 : (mx_3 <= 1000000000)) (PreH11 : (all_2 = mx_3)) (PreH12 : (1 <= q)) (PreH13 : (q <= 31624)) (PreH14 : (0 <= ans)) (PreH15 : (ans <= n)) (PreH16 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH19 : (CopyMaxState original copied n mx_3 )) (PreH20 : (LcmPrefixState copied n mx_3 all_2 )) (PreH21 : (Permutation copied sorted )) (PreH22 : (DivisorBestState original mx_3 q 0 ans )) (PreH23 : (a_2 <> 0)) (PreH24 : (n = ((@Zlength Z) (original)))) (PreH25 : (((@Zlength Z) (copied)) = n)) (PreH26 : (((@Zlength Z) (sorted)) = n)) (PreH27 : (1 <= n)) (PreH28 : (n <= 2000)) (PreH29 : (1 <= all)) (PreH30 : (all <= 1000000000)) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH33 : (CopyMaxState original copied n all )) (PreH34 : (LcmPrefixState copied n all all )) (PreH35 : (Permutation copied sorted )) (PreH36 : (Permutation copied sorted )) (PreH37 : (((@Zlength Z) (sorted)) = n)) (PreH38 : (all = mx_2)) (PreH39 : (i >= n)) (PreH40 : (a_2 <> 0)) (PreH41 : (n = ((@Zlength Z) (original)))) (PreH42 : (((@Zlength Z) (copied)) = n)) (PreH43 : (1 <= n)) (PreH44 : (n <= 2000)) (PreH45 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH46 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH47 : (1 <= mx_2)) (PreH48 : (mx_2 <= 1000000000)) (PreH49 : (0 <= i)) (PreH50 : (i <= n)) (PreH51 : (1 <= all)) (PreH52 : (all <= (mx_2 + 1 ))) (PreH53 : (CopyMaxState original copied n mx_2 )) (PreH54 : (LcmPrefixState copied i mx_2 all )) (PreH55 : (finished_i >= n)) (PreH56 : (a <> 0)) (PreH57 : (n = ((@Zlength Z) (original)))) (PreH58 : (1 <= n)) (PreH59 : (n <= 2000)) (PreH60 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH61 : (0 <= finished_i)) (PreH62 : (finished_i <= n)) (PreH63 : (0 <= mx)) (PreH64 : (mx <= 1000000000)) (PreH65 : (CopyMaxState original copied finished_i mx )) (PreH66 : (retval <> 0)) (PreH67 : (original = input_values)) (PreH68 : (n = ((@Zlength Z) (original)))) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  ((((q + 1 ) - 1 ) * ((q + 1 ) - 1 ) ) <= mx_3)
.

Definition solver_return_wit_1 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z)  (PreH1 : (a_3 <> 0)) (PreH2 : (n = ((@Zlength Z) (original)))) (PreH3 : (((@Zlength Z) (sorted)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= all_2)) (PreH7 : (all_2 <= 1000000000)) (PreH8 : (0 <= ans)) (PreH9 : (ans <= n)) (PreH10 : (Spec original ans )) (PreH11 : ((q * q ) > mx_3)) (PreH12 : (a_3 <> 0)) (PreH13 : (n = ((@Zlength Z) (original)))) (PreH14 : (((@Zlength Z) (copied)) = n)) (PreH15 : (((@Zlength Z) (sorted)) = n)) (PreH16 : (1 <= n)) (PreH17 : (n <= 2000)) (PreH18 : (1 <= mx_3)) (PreH19 : (mx_3 <= 1000000000)) (PreH20 : (all_2 = mx_3)) (PreH21 : (1 <= q)) (PreH22 : (q <= 31624)) (PreH23 : (0 <= ans)) (PreH24 : (ans <= n)) (PreH25 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH26 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH27 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH28 : (CopyMaxState original copied n mx_3 )) (PreH29 : (LcmPrefixState copied n mx_3 all_2 )) (PreH30 : (Permutation copied sorted )) (PreH31 : (DivisorBestState original mx_3 q 0 ans )) (PreH32 : (a_2 <> 0)) (PreH33 : (n = ((@Zlength Z) (original)))) (PreH34 : (((@Zlength Z) (copied)) = n)) (PreH35 : (((@Zlength Z) (sorted)) = n)) (PreH36 : (1 <= n)) (PreH37 : (n <= 2000)) (PreH38 : (1 <= all)) (PreH39 : (all <= 1000000000)) (PreH40 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH41 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH42 : (CopyMaxState original copied n all )) (PreH43 : (LcmPrefixState copied n all all )) (PreH44 : (Permutation copied sorted )) (PreH45 : (Permutation copied sorted )) (PreH46 : (((@Zlength Z) (sorted)) = n)) (PreH47 : (all = mx_2)) (PreH48 : (i >= n)) (PreH49 : (a_2 <> 0)) (PreH50 : (n = ((@Zlength Z) (original)))) (PreH51 : (((@Zlength Z) (copied)) = n)) (PreH52 : (1 <= n)) (PreH53 : (n <= 2000)) (PreH54 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH55 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH56 : (1 <= mx_2)) (PreH57 : (mx_2 <= 1000000000)) (PreH58 : (0 <= i)) (PreH59 : (i <= n)) (PreH60 : (1 <= all)) (PreH61 : (all <= (mx_2 + 1 ))) (PreH62 : (CopyMaxState original copied n mx_2 )) (PreH63 : (LcmPrefixState copied i mx_2 all )) (PreH64 : (finished_i >= n)) (PreH65 : (a <> 0)) (PreH66 : (n = ((@Zlength Z) (original)))) (PreH67 : (1 <= n)) (PreH68 : (n <= 2000)) (PreH69 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH70 : (0 <= finished_i)) (PreH71 : (finished_i <= n)) (PreH72 : (0 <= mx)) (PreH73 : (mx <= 1000000000)) (PreH74 : (CopyMaxState original copied finished_i mx )) (PreH75 : (retval <> 0)) (PreH76 : (original = input_values)) (PreH77 : (n = ((@Zlength Z) (original)))) (PreH78 : (1 <= n)) (PreH79 : (n <= 2000)) (PreH80 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  (IntArray.full input n original )
&&
(FnPtrSpec.cmp_int.default))
|--
  “ (Spec input_values ans ) ”
  &&  (IntArray.full input n input_values )
.

Definition solver_return_wit_2 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z)  (PreH1 : (a_2 <> 0)) (PreH2 : (n = ((@Zlength Z) (original)))) (PreH3 : (((@Zlength Z) (copied)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= mx_2)) (PreH7 : (mx_2 <= 1000000000)) (PreH8 : (all <> mx_2)) (PreH9 : (CopyMaxState original copied n mx_2 )) (PreH10 : (LcmPrefixState copied n mx_2 all )) (PreH11 : (Spec original n )) (PreH12 : (all <> mx_2)) (PreH13 : (i >= n)) (PreH14 : (a_2 <> 0)) (PreH15 : (n = ((@Zlength Z) (original)))) (PreH16 : (((@Zlength Z) (copied)) = n)) (PreH17 : (1 <= n)) (PreH18 : (n <= 2000)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH21 : (1 <= mx_2)) (PreH22 : (mx_2 <= 1000000000)) (PreH23 : (0 <= i)) (PreH24 : (i <= n)) (PreH25 : (1 <= all)) (PreH26 : (all <= (mx_2 + 1 ))) (PreH27 : (CopyMaxState original copied n mx_2 )) (PreH28 : (LcmPrefixState copied i mx_2 all )) (PreH29 : (finished_i >= n)) (PreH30 : (a <> 0)) (PreH31 : (n = ((@Zlength Z) (original)))) (PreH32 : (1 <= n)) (PreH33 : (n <= 2000)) (PreH34 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH35 : (0 <= finished_i)) (PreH36 : (finished_i <= n)) (PreH37 : (0 <= mx)) (PreH38 : (mx <= 1000000000)) (PreH39 : (CopyMaxState original copied finished_i mx )) (PreH40 : (retval <> 0)) (PreH41 : (original = input_values)) (PreH42 : (n = ((@Zlength Z) (original)))) (PreH43 : (1 <= n)) (PreH44 : (n <= 2000)) (PreH45 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  (IntArray.full input n original )
|--
  “ (Spec input_values n ) ”
  &&  (IntArray.full input n input_values )
.

Definition solver_partial_solve_wit_1 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z))  (PreH1 : (original = input_values)) (PreH2 : (n = ((@Zlength Z) (original)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  (IntArray.full input n original )
|--
  “ (0 <= n) ”
  &&  “ ((n * sizeof(INT) ) = (n * sizeof(INT) )) ”
  &&  “ (original = input_values) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  (IntArray.full input n original )
.

Definition solver_partial_solve_wit_2 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (retval: Z) (copied: (@list Z)) (a: Z) (i: Z) (mx: Z)  (PreH1 : (i < n)) (PreH2 : (a <> 0)) (PreH3 : (n = ((@Zlength Z) (original)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= mx)) (PreH10 : (mx <= 1000000000)) (PreH11 : (CopyMaxState original copied i mx )) (PreH12 : (retval <> 0)) (PreH13 : (original = input_values)) (PreH14 : (n = ((@Zlength Z) (original)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 2000)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  (IntArray.full input n original )
  **  (IntArray.seg a 0 i copied )
  **  (IntArray.undef_seg a i n )
|--
  “ (i < n) ”
  &&  “ (a <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= mx) ”
  &&  “ (mx <= 1000000000) ”
  &&  “ (CopyMaxState original copied i mx ) ”
  &&  “ (retval <> 0) ”
  &&  “ (original = input_values) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  (((input + (i * sizeof(INT)))) # Int  |-> (Znth i original 0))
  **  (IntArray.missing_i input i 0 n original )
  **  (IntArray.seg a 0 i copied )
  **  (IntArray.undef_seg a i n )
.

Definition solver_partial_solve_wit_3 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (retval: Z) (copied: (@list Z)) (a: Z) (i: Z) (mx: Z)  (PreH1 : (i < n)) (PreH2 : (a <> 0)) (PreH3 : (n = ((@Zlength Z) (original)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= mx)) (PreH10 : (mx <= 1000000000)) (PreH11 : (CopyMaxState original copied i mx )) (PreH12 : (retval <> 0)) (PreH13 : (original = input_values)) (PreH14 : (n = ((@Zlength Z) (original)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 2000)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  (IntArray.full input n original )
  **  (IntArray.seg a 0 i copied )
  **  (IntArray.undef_seg a i n )
|--
  “ (i < n) ”
  &&  “ (a <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= mx) ”
  &&  “ (mx <= 1000000000) ”
  &&  “ (CopyMaxState original copied i mx ) ”
  &&  “ (retval <> 0) ”
  &&  “ (original = input_values) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg a (i + 1 ) n )
  **  (IntArray.full input n original )
  **  (IntArray.seg a 0 i copied )
.

Definition solver_partial_solve_wit_4 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (retval: Z) (copied: (@list Z)) (a: Z) (i: Z) (mx: Z)  (PreH1 : (i < n)) (PreH2 : (a <> 0)) (PreH3 : (n = ((@Zlength Z) (original)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= mx)) (PreH10 : (mx <= 1000000000)) (PreH11 : (CopyMaxState original copied i mx )) (PreH12 : (retval <> 0)) (PreH13 : (original = input_values)) (PreH14 : (n = ((@Zlength Z) (original)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 2000)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  (IntArray.seg a 0 (i + 1 ) ((@app Z) (copied) (((@cons Z) ((Znth i original 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg a (i + 1 ) n )
  **  (IntArray.full input n original )
|--
  “ (i < n) ”
  &&  “ (a <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= mx) ”
  &&  “ (mx <= 1000000000) ”
  &&  “ (CopyMaxState original copied i mx ) ”
  &&  “ (retval <> 0) ”
  &&  “ (original = input_values) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth (i - 0 ) ((@app Z) (copied) (((@cons Z) ((Znth i original 0)) ((@nil Z))))) 0))
  **  (IntArray.missing_i a i 0 (i + 1 ) ((@app Z) (copied) (((@cons Z) ((Znth i original 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg a (i + 1 ) n )
  **  (IntArray.full input n original )
.

Definition solver_partial_solve_wit_5 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (retval: Z) (copied: (@list Z)) (a: Z) (i: Z) (mx: Z)  (PreH1 : ((Znth (i - 0 ) ((@app Z) (copied) (((@cons Z) ((Znth i original 0)) ((@nil Z))))) 0) > mx)) (PreH2 : (i < n)) (PreH3 : (a <> 0)) (PreH4 : (n = ((@Zlength Z) (original)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= mx)) (PreH11 : (mx <= 1000000000)) (PreH12 : (CopyMaxState original copied i mx )) (PreH13 : (retval <> 0)) (PreH14 : (original = input_values)) (PreH15 : (n = ((@Zlength Z) (original)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 2000)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  (IntArray.seg a 0 (i + 1 ) ((@app Z) (copied) (((@cons Z) ((Znth i original 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg a (i + 1 ) n )
  **  (IntArray.full input n original )
|--
  “ ((Znth (i - 0 ) ((@app Z) (copied) (((@cons Z) ((Znth i original 0)) ((@nil Z))))) 0) > mx) ”
  &&  “ (i < n) ”
  &&  “ (a <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= mx) ”
  &&  “ (mx <= 1000000000) ”
  &&  “ (CopyMaxState original copied i mx ) ”
  &&  “ (retval <> 0) ”
  &&  “ (original = input_values) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth (i - 0 ) ((@app Z) (copied) (((@cons Z) ((Znth i original 0)) ((@nil Z))))) 0))
  **  (IntArray.missing_i a i 0 (i + 1 ) ((@app Z) (copied) (((@cons Z) ((Znth i original 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg a (i + 1 ) n )
  **  (IntArray.full input n original )
.

Definition solver_partial_solve_wit_6_pure :=
(
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (retval: Z) (a: Z) (mx: Z)  (PreH1 : (finished_i >= n)) (PreH2 : (a <> 0)) (PreH3 : (n = ((@Zlength Z) (original)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH7 : (0 <= finished_i)) (PreH8 : (finished_i <= n)) (PreH9 : (0 <= mx)) (PreH10 : (mx <= 1000000000)) (PreH11 : (CopyMaxState original copied finished_i mx )) (PreH12 : (retval <> 0)) (PreH13 : (original = input_values)) (PreH14 : (n = ((@Zlength Z) (original)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 2000)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "mx" ) )) # Int  |-> mx)
  **  (IntArray.full input n original )
  **  (IntArray.seg a 0 finished_i copied )
  **  (IntArray.undef_seg a finished_i n )
  **  ((( &( "all" ) )) # Int64  |-> 1)
|--
  “ (((@Zlength Z) (copied)) = finished_i) ”
) \/
(
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (retval: Z) (a: Z) (mx: Z)  (PreH1 : (1 <= INT64_MAX)) (PreH2 : (1 >= INT64_MIN)) (PreH3 : (mx <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (mx >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (finished_i >= n)) (PreH8 : (a <> 0)) (PreH9 : (n = ((@Zlength Z) (original)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 2000)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH13 : (0 <= finished_i)) (PreH14 : (finished_i <= n)) (PreH15 : (0 <= mx)) (PreH16 : (mx <= 1000000000)) (PreH17 : (CopyMaxState original copied finished_i mx )) (PreH18 : (retval <> 0)) (PreH19 : (original = input_values)) (PreH20 : (n = ((@Zlength Z) (original)))) (PreH21 : (1 <= n)) (PreH22 : (n <= 2000)) (PreH23 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "mx" ) )) # Int  |-> mx)
  **  (IntArray.full input n original )
  **  (IntArray.seg a 0 finished_i copied )
  **  ((( &( "all" ) )) # Int64  |-> 1)
|--
  “ (((@Zlength Z) (copied)) = finished_i) ”
).

Definition solver_partial_solve_wit_6_pure_split_goal_1 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (retval: Z) (a: Z) (mx: Z)  (PreH1 : (1 <= INT64_MAX)) (PreH2 : (1 >= INT64_MIN)) (PreH3 : (mx <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (mx >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (finished_i >= n)) (PreH8 : (a <> 0)) (PreH9 : (n = ((@Zlength Z) (original)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 2000)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH13 : (0 <= finished_i)) (PreH14 : (finished_i <= n)) (PreH15 : (0 <= mx)) (PreH16 : (mx <= 1000000000)) (PreH17 : (CopyMaxState original copied finished_i mx )) (PreH18 : (retval <> 0)) (PreH19 : (original = input_values)) (PreH20 : (n = ((@Zlength Z) (original)))) (PreH21 : (1 <= n)) (PreH22 : (n <= 2000)) (PreH23 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "mx" ) )) # Int  |-> mx)
  **  (IntArray.full input n original )
  **  (IntArray.seg a 0 finished_i copied )
  **  ((( &( "all" ) )) # Int64  |-> 1)
|--
  “ (((@Zlength Z) (copied)) = finished_i) ”
.

Definition solver_partial_solve_wit_6_aux :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (retval: Z) (a: Z) (mx: Z)  (PreH1 : (finished_i >= n)) (PreH2 : (a <> 0)) (PreH3 : (n = ((@Zlength Z) (original)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH7 : (0 <= finished_i)) (PreH8 : (finished_i <= n)) (PreH9 : (0 <= mx)) (PreH10 : (mx <= 1000000000)) (PreH11 : (CopyMaxState original copied finished_i mx )) (PreH12 : (retval <> 0)) (PreH13 : (original = input_values)) (PreH14 : (n = ((@Zlength Z) (original)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 2000)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  (IntArray.full input n original )
  **  (IntArray.seg a 0 finished_i copied )
  **  (IntArray.undef_seg a finished_i n )
|--
  “ (finished_i = n) ”
  &&  “ (((@Zlength Z) (copied)) = finished_i) ”
  &&  “ (finished_i >= n) ”
  &&  “ (a <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ (0 <= finished_i) ”
  &&  “ (finished_i <= n) ”
  &&  “ (0 <= mx) ”
  &&  “ (mx <= 1000000000) ”
  &&  “ (CopyMaxState original copied finished_i mx ) ”
  &&  “ (retval <> 0) ”
  &&  “ (original = input_values) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  (IntArray.seg a 0 finished_i copied )
  **  (IntArray.full input n original )
.

Definition solver_partial_solve_wit_6 := solver_partial_solve_wit_6_pure -> solver_partial_solve_wit_6_aux.

Definition solver_partial_solve_wit_7 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z)  (PreH1 : (i < n)) (PreH2 : (a_2 <> 0)) (PreH3 : (n = ((@Zlength Z) (original)))) (PreH4 : (((@Zlength Z) (copied)) = n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH9 : (1 <= mx_2)) (PreH10 : (mx_2 <= 1000000000)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (1 <= all)) (PreH14 : (all <= (mx_2 + 1 ))) (PreH15 : (CopyMaxState original copied n mx_2 )) (PreH16 : (LcmPrefixState copied i mx_2 all )) (PreH17 : (finished_i >= n)) (PreH18 : (a <> 0)) (PreH19 : (n = ((@Zlength Z) (original)))) (PreH20 : (1 <= n)) (PreH21 : (n <= 2000)) (PreH22 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH23 : (0 <= finished_i)) (PreH24 : (finished_i <= n)) (PreH25 : (0 <= mx)) (PreH26 : (mx <= 1000000000)) (PreH27 : (CopyMaxState original copied finished_i mx )) (PreH28 : (retval <> 0)) (PreH29 : (original = input_values)) (PreH30 : (n = ((@Zlength Z) (original)))) (PreH31 : (1 <= n)) (PreH32 : (n <= 2000)) (PreH33 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  (IntArray.full input n original )
  **  (IntArray.full a_2 n copied )
|--
  “ (i < n) ”
  &&  “ (a_2 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000))) ”
  &&  “ (1 <= mx_2) ”
  &&  “ (mx_2 <= 1000000000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= all) ”
  &&  “ (all <= (mx_2 + 1 )) ”
  &&  “ (CopyMaxState original copied n mx_2 ) ”
  &&  “ (LcmPrefixState copied i mx_2 all ) ”
  &&  “ (finished_i >= n) ”
  &&  “ (a <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ (0 <= finished_i) ”
  &&  “ (finished_i <= n) ”
  &&  “ (0 <= mx) ”
  &&  “ (mx <= 1000000000) ”
  &&  “ (CopyMaxState original copied finished_i mx ) ”
  &&  “ (retval <> 0) ”
  &&  “ (original = input_values) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  (((a_2 + (i * sizeof(INT)))) # Int  |-> (Znth i copied 0))
  **  (IntArray.missing_i a_2 i 0 n copied )
  **  (IntArray.full input n original )
.

Definition solver_partial_solve_wit_8_pure :=
(
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z)  (PreH1 : (i < n)) (PreH2 : (a_2 <> 0)) (PreH3 : (n = ((@Zlength Z) (original)))) (PreH4 : (((@Zlength Z) (copied)) = n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH9 : (1 <= mx_2)) (PreH10 : (mx_2 <= 1000000000)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (1 <= all)) (PreH14 : (all <= (mx_2 + 1 ))) (PreH15 : (CopyMaxState original copied n mx_2 )) (PreH16 : (LcmPrefixState copied i mx_2 all )) (PreH17 : (finished_i >= n)) (PreH18 : (a <> 0)) (PreH19 : (n = ((@Zlength Z) (original)))) (PreH20 : (1 <= n)) (PreH21 : (n <= 2000)) (PreH22 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH23 : (0 <= finished_i)) (PreH24 : (finished_i <= n)) (PreH25 : (0 <= mx)) (PreH26 : (mx <= 1000000000)) (PreH27 : (CopyMaxState original copied finished_i mx )) (PreH28 : (retval <> 0)) (PreH29 : (original = input_values)) (PreH30 : (n = ((@Zlength Z) (original)))) (PreH31 : (1 <= n)) (PreH32 : (n <= 2000)) (PreH33 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  (IntArray.full a_2 n copied )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a_2)
  **  ((( &( "mx" ) )) # Int  |-> mx_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "all" ) )) # Int64  |-> all)
  **  (IntArray.full input n original )
|--
  “ ((Znth i copied 0) <= mx_2) ”
) \/
(
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z)  (PreH1 : (all <= INT64_MAX)) (PreH2 : (all >= INT64_MIN)) (PreH3 : (i <= INT_MAX)) (PreH4 : (mx_2 <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (i >= INT_MIN)) (PreH7 : (mx_2 >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < n)) (PreH10 : (a_2 <> 0)) (PreH11 : (n = ((@Zlength Z) (original)))) (PreH12 : (((@Zlength Z) (copied)) = n)) (PreH13 : (1 <= n)) (PreH14 : (n <= 2000)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH17 : (1 <= mx_2)) (PreH18 : (mx_2 <= 1000000000)) (PreH19 : (0 <= i)) (PreH20 : (i <= n)) (PreH21 : (1 <= all)) (PreH22 : (all <= (mx_2 + 1 ))) (PreH23 : (CopyMaxState original copied n mx_2 )) (PreH24 : (LcmPrefixState copied i mx_2 all )) (PreH25 : (finished_i >= n)) (PreH26 : (a <> 0)) (PreH27 : (n = ((@Zlength Z) (original)))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH31 : (0 <= finished_i)) (PreH32 : (finished_i <= n)) (PreH33 : (0 <= mx)) (PreH34 : (mx <= 1000000000)) (PreH35 : (CopyMaxState original copied finished_i mx )) (PreH36 : (retval <> 0)) (PreH37 : (original = input_values)) (PreH38 : (n = ((@Zlength Z) (original)))) (PreH39 : (1 <= n)) (PreH40 : (n <= 2000)) (PreH41 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  (IntArray.full a_2 n copied )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a_2)
  **  ((( &( "mx" ) )) # Int  |-> mx_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "all" ) )) # Int64  |-> all)
  **  (IntArray.full input n original )
|--
  “ ((Znth i copied 0) <= mx_2) ”
).

Definition solver_partial_solve_wit_8_pure_split_goal_1 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z)  (PreH1 : (all <= INT64_MAX)) (PreH2 : (all >= INT64_MIN)) (PreH3 : (i <= INT_MAX)) (PreH4 : (mx_2 <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (i >= INT_MIN)) (PreH7 : (mx_2 >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < n)) (PreH10 : (a_2 <> 0)) (PreH11 : (n = ((@Zlength Z) (original)))) (PreH12 : (((@Zlength Z) (copied)) = n)) (PreH13 : (1 <= n)) (PreH14 : (n <= 2000)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH17 : (1 <= mx_2)) (PreH18 : (mx_2 <= 1000000000)) (PreH19 : (0 <= i)) (PreH20 : (i <= n)) (PreH21 : (1 <= all)) (PreH22 : (all <= (mx_2 + 1 ))) (PreH23 : (CopyMaxState original copied n mx_2 )) (PreH24 : (LcmPrefixState copied i mx_2 all )) (PreH25 : (finished_i >= n)) (PreH26 : (a <> 0)) (PreH27 : (n = ((@Zlength Z) (original)))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH31 : (0 <= finished_i)) (PreH32 : (finished_i <= n)) (PreH33 : (0 <= mx)) (PreH34 : (mx <= 1000000000)) (PreH35 : (CopyMaxState original copied finished_i mx )) (PreH36 : (retval <> 0)) (PreH37 : (original = input_values)) (PreH38 : (n = ((@Zlength Z) (original)))) (PreH39 : (1 <= n)) (PreH40 : (n <= 2000)) (PreH41 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  (IntArray.full a_2 n copied )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a_2)
  **  ((( &( "mx" ) )) # Int  |-> mx_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "all" ) )) # Int64  |-> all)
  **  (IntArray.full input n original )
|--
  “ ((Znth i copied 0) <= mx_2) ”
.

Definition solver_partial_solve_wit_8_aux :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z)  (PreH1 : (i < n)) (PreH2 : (a_2 <> 0)) (PreH3 : (n = ((@Zlength Z) (original)))) (PreH4 : (((@Zlength Z) (copied)) = n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH9 : (1 <= mx_2)) (PreH10 : (mx_2 <= 1000000000)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (1 <= all)) (PreH14 : (all <= (mx_2 + 1 ))) (PreH15 : (CopyMaxState original copied n mx_2 )) (PreH16 : (LcmPrefixState copied i mx_2 all )) (PreH17 : (finished_i >= n)) (PreH18 : (a <> 0)) (PreH19 : (n = ((@Zlength Z) (original)))) (PreH20 : (1 <= n)) (PreH21 : (n <= 2000)) (PreH22 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH23 : (0 <= finished_i)) (PreH24 : (finished_i <= n)) (PreH25 : (0 <= mx)) (PreH26 : (mx <= 1000000000)) (PreH27 : (CopyMaxState original copied finished_i mx )) (PreH28 : (retval <> 0)) (PreH29 : (original = input_values)) (PreH30 : (n = ((@Zlength Z) (original)))) (PreH31 : (1 <= n)) (PreH32 : (n <= 2000)) (PreH33 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  (IntArray.full a_2 n copied )
  **  (IntArray.full input n original )
|--
  “ (1 <= mx_2) ”
  &&  “ (mx_2 <= 1000000000) ”
  &&  “ (1 <= all) ”
  &&  “ (all <= (mx_2 + 1 )) ”
  &&  “ (1 <= (Znth i copied 0)) ”
  &&  “ ((Znth i copied 0) <= mx_2) ”
  &&  “ (i < n) ”
  &&  “ (a_2 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000))) ”
  &&  “ (1 <= mx_2) ”
  &&  “ (mx_2 <= 1000000000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= all) ”
  &&  “ (all <= (mx_2 + 1 )) ”
  &&  “ (CopyMaxState original copied n mx_2 ) ”
  &&  “ (LcmPrefixState copied i mx_2 all ) ”
  &&  “ (finished_i >= n) ”
  &&  “ (a <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ (0 <= finished_i) ”
  &&  “ (finished_i <= n) ”
  &&  “ (0 <= mx) ”
  &&  “ (mx <= 1000000000) ”
  &&  “ (CopyMaxState original copied finished_i mx ) ”
  &&  “ (retval <> 0) ”
  &&  “ (original = input_values) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  (IntArray.full a_2 n copied )
  **  (IntArray.full input n original )
.

Definition solver_partial_solve_wit_8 := solver_partial_solve_wit_8_pure -> solver_partial_solve_wit_8_aux.

Definition solver_partial_solve_wit_9 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z)  (PreH1 : (a_2 <> 0)) (PreH2 : (n = ((@Zlength Z) (original)))) (PreH3 : (((@Zlength Z) (copied)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= mx_2)) (PreH7 : (mx_2 <= 1000000000)) (PreH8 : (all <> mx_2)) (PreH9 : (CopyMaxState original copied n mx_2 )) (PreH10 : (LcmPrefixState copied n mx_2 all )) (PreH11 : (Spec original n )) (PreH12 : (all <> mx_2)) (PreH13 : (i >= n)) (PreH14 : (a_2 <> 0)) (PreH15 : (n = ((@Zlength Z) (original)))) (PreH16 : (((@Zlength Z) (copied)) = n)) (PreH17 : (1 <= n)) (PreH18 : (n <= 2000)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH21 : (1 <= mx_2)) (PreH22 : (mx_2 <= 1000000000)) (PreH23 : (0 <= i)) (PreH24 : (i <= n)) (PreH25 : (1 <= all)) (PreH26 : (all <= (mx_2 + 1 ))) (PreH27 : (CopyMaxState original copied n mx_2 )) (PreH28 : (LcmPrefixState copied i mx_2 all )) (PreH29 : (finished_i >= n)) (PreH30 : (a <> 0)) (PreH31 : (n = ((@Zlength Z) (original)))) (PreH32 : (1 <= n)) (PreH33 : (n <= 2000)) (PreH34 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH35 : (0 <= finished_i)) (PreH36 : (finished_i <= n)) (PreH37 : (0 <= mx)) (PreH38 : (mx <= 1000000000)) (PreH39 : (CopyMaxState original copied finished_i mx )) (PreH40 : (retval <> 0)) (PreH41 : (original = input_values)) (PreH42 : (n = ((@Zlength Z) (original)))) (PreH43 : (1 <= n)) (PreH44 : (n <= 2000)) (PreH45 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
  (IntArray.full input n original )
  **  (IntArray.full a_2 n copied )
|--
  “ (a_2 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= mx_2) ”
  &&  “ (mx_2 <= 1000000000) ”
  &&  “ (all <> mx_2) ”
  &&  “ (CopyMaxState original copied n mx_2 ) ”
  &&  “ (LcmPrefixState copied n mx_2 all ) ”
  &&  “ (Spec original n ) ”
  &&  “ (all <> mx_2) ”
  &&  “ (i >= n) ”
  &&  “ (a_2 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000))) ”
  &&  “ (1 <= mx_2) ”
  &&  “ (mx_2 <= 1000000000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= all) ”
  &&  “ (all <= (mx_2 + 1 )) ”
  &&  “ (CopyMaxState original copied n mx_2 ) ”
  &&  “ (LcmPrefixState copied i mx_2 all ) ”
  &&  “ (finished_i >= n) ”
  &&  “ (a <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ (0 <= finished_i) ”
  &&  “ (finished_i <= n) ”
  &&  “ (0 <= mx) ”
  &&  “ (mx <= 1000000000) ”
  &&  “ (CopyMaxState original copied finished_i mx ) ”
  &&  “ (retval <> 0) ”
  &&  “ (original = input_values) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  (IntArray.full a_2 ((@Zlength Z) (input_values)) copied )
  **  (IntArray.full input n original )
.

Definition solver_partial_solve_wit_10 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z)  (PreH1 : (all = mx_2)) (PreH2 : (i >= n)) (PreH3 : (a_2 <> 0)) (PreH4 : (n = ((@Zlength Z) (original)))) (PreH5 : (((@Zlength Z) (copied)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH10 : (1 <= mx_2)) (PreH11 : (mx_2 <= 1000000000)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (1 <= all)) (PreH15 : (all <= (mx_2 + 1 ))) (PreH16 : (CopyMaxState original copied n mx_2 )) (PreH17 : (LcmPrefixState copied i mx_2 all )) (PreH18 : (finished_i >= n)) (PreH19 : (a <> 0)) (PreH20 : (n = ((@Zlength Z) (original)))) (PreH21 : (1 <= n)) (PreH22 : (n <= 2000)) (PreH23 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH24 : (0 <= finished_i)) (PreH25 : (finished_i <= n)) (PreH26 : (0 <= mx)) (PreH27 : (mx <= 1000000000)) (PreH28 : (CopyMaxState original copied finished_i mx )) (PreH29 : (retval <> 0)) (PreH30 : (original = input_values)) (PreH31 : (n = ((@Zlength Z) (original)))) (PreH32 : (1 <= n)) (PreH33 : (n <= 2000)) (PreH34 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  (IntArray.full input n original )
  **  (IntArray.full a_2 n copied )
&&
(FnPtrSpec.cmp_int.default))
|--
(  “ (n = ((@Zlength Z) (copied))) ”
  &&  “ (sizeof(INT) = sizeof(INT)) ”
  &&  “ (all = mx_2) ”
  &&  “ (i >= n) ”
  &&  “ (a_2 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000))) ”
  &&  “ (1 <= mx_2) ”
  &&  “ (mx_2 <= 1000000000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= all) ”
  &&  “ (all <= (mx_2 + 1 )) ”
  &&  “ (CopyMaxState original copied n mx_2 ) ”
  &&  “ (LcmPrefixState copied i mx_2 all ) ”
  &&  “ (finished_i >= n) ”
  &&  “ (a <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ (0 <= finished_i) ”
  &&  “ (finished_i <= n) ”
  &&  “ (0 <= mx) ”
  &&  “ (mx <= 1000000000) ”
  &&  “ (CopyMaxState original copied finished_i mx ) ”
  &&  “ (retval <> 0) ”
  &&  “ (original = input_values) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  (IntArray.full a_2 n copied )
  **  (IntArray.full input n original )
&&
(FnPtrSpec.cmp_int.default))
.

Definition solver_partial_solve_wit_11 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z)  (PreH1 : (z < 2)) (PreH2 : (a_4 <> 0)) (PreH3 : (n = ((@Zlength Z) (original)))) (PreH4 : (((@Zlength Z) (copied)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (1 <= mx_4)) (PreH9 : (mx_4 <= 1000000000)) (PreH10 : (all_3 = mx_4)) (PreH11 : (1 <= q_2)) (PreH12 : (q_2 <= 31623)) (PreH13 : ((q_2 * q_2 ) <= mx_4)) (PreH14 : ((mx_4 % ( q_2 ) ) = 0)) (PreH15 : (0 <= z)) (PreH16 : (z <= 2)) (PreH17 : (0 <= ans_2)) (PreH18 : (ans_2 <= n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH21 : (CopyMaxState original copied n mx_4 )) (PreH22 : (LcmPrefixState copied n mx_4 all_3 )) (PreH23 : (Permutation copied sorted )) (PreH24 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH25 : ((mx_3 % ( q ) ) = 0)) (PreH26 : ((q * q ) <= mx_3)) (PreH27 : (a_3 <> 0)) (PreH28 : (n = ((@Zlength Z) (original)))) (PreH29 : (((@Zlength Z) (copied)) = n)) (PreH30 : (((@Zlength Z) (sorted)) = n)) (PreH31 : (1 <= n)) (PreH32 : (n <= 2000)) (PreH33 : (1 <= mx_3)) (PreH34 : (mx_3 <= 1000000000)) (PreH35 : (all_2 = mx_3)) (PreH36 : (1 <= q)) (PreH37 : (q <= 31624)) (PreH38 : (0 <= ans)) (PreH39 : (ans <= n)) (PreH40 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH41 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH42 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH43 : (CopyMaxState original copied n mx_3 )) (PreH44 : (LcmPrefixState copied n mx_3 all_2 )) (PreH45 : (Permutation copied sorted )) (PreH46 : (DivisorBestState original mx_3 q 0 ans )) (PreH47 : (a_2 <> 0)) (PreH48 : (n = ((@Zlength Z) (original)))) (PreH49 : (((@Zlength Z) (copied)) = n)) (PreH50 : (((@Zlength Z) (sorted)) = n)) (PreH51 : (1 <= n)) (PreH52 : (n <= 2000)) (PreH53 : (1 <= all)) (PreH54 : (all <= 1000000000)) (PreH55 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH56 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH57 : (CopyMaxState original copied n all )) (PreH58 : (LcmPrefixState copied n all all )) (PreH59 : (Permutation copied sorted )) (PreH60 : (Permutation copied sorted )) (PreH61 : (((@Zlength Z) (sorted)) = n)) (PreH62 : (all = mx_2)) (PreH63 : (i >= n)) (PreH64 : (a_2 <> 0)) (PreH65 : (n = ((@Zlength Z) (original)))) (PreH66 : (((@Zlength Z) (copied)) = n)) (PreH67 : (1 <= n)) (PreH68 : (n <= 2000)) (PreH69 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH70 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH71 : (1 <= mx_2)) (PreH72 : (mx_2 <= 1000000000)) (PreH73 : (0 <= i)) (PreH74 : (i <= n)) (PreH75 : (1 <= all)) (PreH76 : (all <= (mx_2 + 1 ))) (PreH77 : (CopyMaxState original copied n mx_2 )) (PreH78 : (LcmPrefixState copied i mx_2 all )) (PreH79 : (finished_i >= n)) (PreH80 : (a <> 0)) (PreH81 : (n = ((@Zlength Z) (original)))) (PreH82 : (1 <= n)) (PreH83 : (n <= 2000)) (PreH84 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH85 : (0 <= finished_i)) (PreH86 : (finished_i <= n)) (PreH87 : (0 <= mx)) (PreH88 : (mx <= 1000000000)) (PreH89 : (CopyMaxState original copied finished_i mx )) (PreH90 : (retval <> 0)) (PreH91 : (original = input_values)) (PreH92 : (n = ((@Zlength Z) (original)))) (PreH93 : (1 <= n)) (PreH94 : (n <= 2000)) (PreH95 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  (IntArray.full input n original )
  **  (IntArray.full a_4 n sorted )
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q_2) (((@cons Z) ((mx_4 ÷ q_2 )) ((@nil Z))))) )
&&
(FnPtrSpec.cmp_int.default))
|--
(  “ (z < 2) ”
  &&  “ (a_4 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= mx_4) ”
  &&  “ (mx_4 <= 1000000000) ”
  &&  “ (all_3 = mx_4) ”
  &&  “ (1 <= q_2) ”
  &&  “ (q_2 <= 31623) ”
  &&  “ ((q_2 * q_2 ) <= mx_4) ”
  &&  “ ((mx_4 % ( q_2 ) ) = 0) ”
  &&  “ (0 <= z) ”
  &&  “ (z <= 2) ”
  &&  “ (0 <= ans_2) ”
  &&  “ (ans_2 <= n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n mx_4 ) ”
  &&  “ (LcmPrefixState copied n mx_4 all_3 ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (DivisorBestState original mx_4 q_2 z ans_2 ) ”
  &&  “ ((mx_3 % ( q ) ) = 0) ”
  &&  “ ((q * q ) <= mx_3) ”
  &&  “ (a_3 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= mx_3) ”
  &&  “ (mx_3 <= 1000000000) ”
  &&  “ (all_2 = mx_3) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 31624) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= n) ”
  &&  “ (((q - 1 ) * (q - 1 ) ) <= mx_3) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n mx_3 ) ”
  &&  “ (LcmPrefixState copied n mx_3 all_2 ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (DivisorBestState original mx_3 q 0 ans ) ”
  &&  “ (a_2 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= all) ”
  &&  “ (all <= 1000000000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n all ) ”
  &&  “ (LcmPrefixState copied n all all ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (all = mx_2) ”
  &&  “ (i >= n) ”
  &&  “ (a_2 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000))) ”
  &&  “ (1 <= mx_2) ”
  &&  “ (mx_2 <= 1000000000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= all) ”
  &&  “ (all <= (mx_2 + 1 )) ”
  &&  “ (CopyMaxState original copied n mx_2 ) ”
  &&  “ (LcmPrefixState copied i mx_2 all ) ”
  &&  “ (finished_i >= n) ”
  &&  “ (a <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ (0 <= finished_i) ”
  &&  “ (finished_i <= n) ”
  &&  “ (0 <= mx) ”
  &&  “ (mx <= 1000000000) ”
  &&  “ (CopyMaxState original copied finished_i mx ) ”
  &&  “ (retval <> 0) ”
  &&  “ (original = input_values) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  (((( &( "ds" ) ) + (z * sizeof(INT)))) # Int  |-> (Znth z ((@cons Z) (q_2) (((@cons Z) ((mx_4 ÷ q_2 )) ((@nil Z))))) 0))
  **  (IntArray.missing_i ( &( "ds" ) ) z 0 2 ((@cons Z) (q_2) (((@cons Z) ((mx_4 ÷ q_2 )) ((@nil Z))))) )
  **  (IntArray.full input n original )
  **  (IntArray.full a_4 n sorted )
&&
(FnPtrSpec.cmp_int.default))
.

Definition solver_partial_solve_wit_12 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z) (a_5: Z) (mx_5: Z) (all_4: Z) (q_3: Z) (z_2: Z) (d: Z) (ans_3: Z) (i_2: Z) (present: Z) (count: Z) (l: Z)  (PreH1 : (i_2 < n)) (PreH2 : (a_5 <> 0)) (PreH3 : (n = ((@Zlength Z) (original)))) (PreH4 : (((@Zlength Z) (copied)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (1 <= mx_5)) (PreH9 : (mx_5 <= 1000000000)) (PreH10 : (all_4 = mx_5)) (PreH11 : (1 <= q_3)) (PreH12 : (q_3 <= 31623)) (PreH13 : ((q_3 * q_3 ) <= mx_5)) (PreH14 : ((mx_5 % ( q_3 ) ) = 0)) (PreH15 : (0 <= z_2)) (PreH16 : (z_2 < 2)) (PreH17 : (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0))) (PreH18 : (1 <= d)) (PreH19 : (d <= mx_5)) (PreH20 : (0 <= ans_3)) (PreH21 : (ans_3 <= n)) (PreH22 : (0 <= i_2)) (PreH23 : (i_2 <= n)) (PreH24 : (0 <= present)) (PreH25 : (present <= 1)) (PreH26 : (0 <= count)) (PreH27 : (count <= i_2)) (PreH28 : (1 <= l)) (PreH29 : (l <= (d + 1 ))) (PreH30 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH32 : (CopyMaxState original copied n mx_5 )) (PreH33 : (LcmPrefixState copied n mx_5 all_4 )) (PreH34 : (Permutation copied sorted )) (PreH35 : (DivisorBestState original mx_5 q_3 z_2 ans_3 )) (PreH36 : (DivisorScanState sorted d i_2 present count l )) (PreH37 : (z < 2)) (PreH38 : (a_4 <> 0)) (PreH39 : (n = ((@Zlength Z) (original)))) (PreH40 : (((@Zlength Z) (copied)) = n)) (PreH41 : (((@Zlength Z) (sorted)) = n)) (PreH42 : (1 <= n)) (PreH43 : (n <= 2000)) (PreH44 : (1 <= mx_4)) (PreH45 : (mx_4 <= 1000000000)) (PreH46 : (all_3 = mx_4)) (PreH47 : (1 <= q_2)) (PreH48 : (q_2 <= 31623)) (PreH49 : ((q_2 * q_2 ) <= mx_4)) (PreH50 : ((mx_4 % ( q_2 ) ) = 0)) (PreH51 : (0 <= z)) (PreH52 : (z <= 2)) (PreH53 : (0 <= ans_2)) (PreH54 : (ans_2 <= n)) (PreH55 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH56 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH57 : (CopyMaxState original copied n mx_4 )) (PreH58 : (LcmPrefixState copied n mx_4 all_3 )) (PreH59 : (Permutation copied sorted )) (PreH60 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH61 : ((mx_3 % ( q ) ) = 0)) (PreH62 : ((q * q ) <= mx_3)) (PreH63 : (a_3 <> 0)) (PreH64 : (n = ((@Zlength Z) (original)))) (PreH65 : (((@Zlength Z) (copied)) = n)) (PreH66 : (((@Zlength Z) (sorted)) = n)) (PreH67 : (1 <= n)) (PreH68 : (n <= 2000)) (PreH69 : (1 <= mx_3)) (PreH70 : (mx_3 <= 1000000000)) (PreH71 : (all_2 = mx_3)) (PreH72 : (1 <= q)) (PreH73 : (q <= 31624)) (PreH74 : (0 <= ans)) (PreH75 : (ans <= n)) (PreH76 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH77 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH78 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH79 : (CopyMaxState original copied n mx_3 )) (PreH80 : (LcmPrefixState copied n mx_3 all_2 )) (PreH81 : (Permutation copied sorted )) (PreH82 : (DivisorBestState original mx_3 q 0 ans )) (PreH83 : (a_2 <> 0)) (PreH84 : (n = ((@Zlength Z) (original)))) (PreH85 : (((@Zlength Z) (copied)) = n)) (PreH86 : (((@Zlength Z) (sorted)) = n)) (PreH87 : (1 <= n)) (PreH88 : (n <= 2000)) (PreH89 : (1 <= all)) (PreH90 : (all <= 1000000000)) (PreH91 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH92 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH93 : (CopyMaxState original copied n all )) (PreH94 : (LcmPrefixState copied n all all )) (PreH95 : (Permutation copied sorted )) (PreH96 : (Permutation copied sorted )) (PreH97 : (((@Zlength Z) (sorted)) = n)) (PreH98 : (all = mx_2)) (PreH99 : (i >= n)) (PreH100 : (a_2 <> 0)) (PreH101 : (n = ((@Zlength Z) (original)))) (PreH102 : (((@Zlength Z) (copied)) = n)) (PreH103 : (1 <= n)) (PreH104 : (n <= 2000)) (PreH105 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH106 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH107 : (1 <= mx_2)) (PreH108 : (mx_2 <= 1000000000)) (PreH109 : (0 <= i)) (PreH110 : (i <= n)) (PreH111 : (1 <= all)) (PreH112 : (all <= (mx_2 + 1 ))) (PreH113 : (CopyMaxState original copied n mx_2 )) (PreH114 : (LcmPrefixState copied i mx_2 all )) (PreH115 : (finished_i >= n)) (PreH116 : (a <> 0)) (PreH117 : (n = ((@Zlength Z) (original)))) (PreH118 : (1 <= n)) (PreH119 : (n <= 2000)) (PreH120 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH121 : (0 <= finished_i)) (PreH122 : (finished_i <= n)) (PreH123 : (0 <= mx)) (PreH124 : (mx <= 1000000000)) (PreH125 : (CopyMaxState original copied finished_i mx )) (PreH126 : (retval <> 0)) (PreH127 : (original = input_values)) (PreH128 : (n = ((@Zlength Z) (original)))) (PreH129 : (1 <= n)) (PreH130 : (n <= 2000)) (PreH131 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  (IntArray.full input n original )
  **  (IntArray.full a_5 n sorted )
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) )
&&
(FnPtrSpec.cmp_int.default))
|--
(  “ (i_2 < n) ”
  &&  “ (a_5 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= mx_5) ”
  &&  “ (mx_5 <= 1000000000) ”
  &&  “ (all_4 = mx_5) ”
  &&  “ (1 <= q_3) ”
  &&  “ (q_3 <= 31623) ”
  &&  “ ((q_3 * q_3 ) <= mx_5) ”
  &&  “ ((mx_5 % ( q_3 ) ) = 0) ”
  &&  “ (0 <= z_2) ”
  &&  “ (z_2 < 2) ”
  &&  “ (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0)) ”
  &&  “ (1 <= d) ”
  &&  “ (d <= mx_5) ”
  &&  “ (0 <= ans_3) ”
  &&  “ (ans_3 <= n) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 <= n) ”
  &&  “ (0 <= present) ”
  &&  “ (present <= 1) ”
  &&  “ (0 <= count) ”
  &&  “ (count <= i_2) ”
  &&  “ (1 <= l) ”
  &&  “ (l <= (d + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n mx_5 ) ”
  &&  “ (LcmPrefixState copied n mx_5 all_4 ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (DivisorBestState original mx_5 q_3 z_2 ans_3 ) ”
  &&  “ (DivisorScanState sorted d i_2 present count l ) ”
  &&  “ (z < 2) ”
  &&  “ (a_4 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= mx_4) ”
  &&  “ (mx_4 <= 1000000000) ”
  &&  “ (all_3 = mx_4) ”
  &&  “ (1 <= q_2) ”
  &&  “ (q_2 <= 31623) ”
  &&  “ ((q_2 * q_2 ) <= mx_4) ”
  &&  “ ((mx_4 % ( q_2 ) ) = 0) ”
  &&  “ (0 <= z) ”
  &&  “ (z <= 2) ”
  &&  “ (0 <= ans_2) ”
  &&  “ (ans_2 <= n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n mx_4 ) ”
  &&  “ (LcmPrefixState copied n mx_4 all_3 ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (DivisorBestState original mx_4 q_2 z ans_2 ) ”
  &&  “ ((mx_3 % ( q ) ) = 0) ”
  &&  “ ((q * q ) <= mx_3) ”
  &&  “ (a_3 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= mx_3) ”
  &&  “ (mx_3 <= 1000000000) ”
  &&  “ (all_2 = mx_3) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 31624) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= n) ”
  &&  “ (((q - 1 ) * (q - 1 ) ) <= mx_3) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n mx_3 ) ”
  &&  “ (LcmPrefixState copied n mx_3 all_2 ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (DivisorBestState original mx_3 q 0 ans ) ”
  &&  “ (a_2 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= all) ”
  &&  “ (all <= 1000000000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n all ) ”
  &&  “ (LcmPrefixState copied n all all ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (all = mx_2) ”
  &&  “ (i >= n) ”
  &&  “ (a_2 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000))) ”
  &&  “ (1 <= mx_2) ”
  &&  “ (mx_2 <= 1000000000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= all) ”
  &&  “ (all <= (mx_2 + 1 )) ”
  &&  “ (CopyMaxState original copied n mx_2 ) ”
  &&  “ (LcmPrefixState copied i mx_2 all ) ”
  &&  “ (finished_i >= n) ”
  &&  “ (a <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ (0 <= finished_i) ”
  &&  “ (finished_i <= n) ”
  &&  “ (0 <= mx) ”
  &&  “ (mx <= 1000000000) ”
  &&  “ (CopyMaxState original copied finished_i mx ) ”
  &&  “ (retval <> 0) ”
  &&  “ (original = input_values) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  (((a_5 + (i_2 * sizeof(INT)))) # Int  |-> (Znth i_2 sorted 0))
  **  (IntArray.missing_i a_5 i_2 0 n sorted )
  **  (IntArray.full input n original )
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) )
&&
(FnPtrSpec.cmp_int.default))
.

Definition solver_partial_solve_wit_13 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z) (a_5: Z) (mx_5: Z) (all_4: Z) (q_3: Z) (z_2: Z) (d: Z) (ans_3: Z) (i_2: Z) (present: Z) (count: Z) (l: Z)  (PreH1 : ((Znth i_2 sorted 0) = d)) (PreH2 : (i_2 < n)) (PreH3 : (a_5 <> 0)) (PreH4 : (n = ((@Zlength Z) (original)))) (PreH5 : (((@Zlength Z) (copied)) = n)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 2000)) (PreH9 : (1 <= mx_5)) (PreH10 : (mx_5 <= 1000000000)) (PreH11 : (all_4 = mx_5)) (PreH12 : (1 <= q_3)) (PreH13 : (q_3 <= 31623)) (PreH14 : ((q_3 * q_3 ) <= mx_5)) (PreH15 : ((mx_5 % ( q_3 ) ) = 0)) (PreH16 : (0 <= z_2)) (PreH17 : (z_2 < 2)) (PreH18 : (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0))) (PreH19 : (1 <= d)) (PreH20 : (d <= mx_5)) (PreH21 : (0 <= ans_3)) (PreH22 : (ans_3 <= n)) (PreH23 : (0 <= i_2)) (PreH24 : (i_2 <= n)) (PreH25 : (0 <= present)) (PreH26 : (present <= 1)) (PreH27 : (0 <= count)) (PreH28 : (count <= i_2)) (PreH29 : (1 <= l)) (PreH30 : (l <= (d + 1 ))) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH33 : (CopyMaxState original copied n mx_5 )) (PreH34 : (LcmPrefixState copied n mx_5 all_4 )) (PreH35 : (Permutation copied sorted )) (PreH36 : (DivisorBestState original mx_5 q_3 z_2 ans_3 )) (PreH37 : (DivisorScanState sorted d i_2 present count l )) (PreH38 : (z < 2)) (PreH39 : (a_4 <> 0)) (PreH40 : (n = ((@Zlength Z) (original)))) (PreH41 : (((@Zlength Z) (copied)) = n)) (PreH42 : (((@Zlength Z) (sorted)) = n)) (PreH43 : (1 <= n)) (PreH44 : (n <= 2000)) (PreH45 : (1 <= mx_4)) (PreH46 : (mx_4 <= 1000000000)) (PreH47 : (all_3 = mx_4)) (PreH48 : (1 <= q_2)) (PreH49 : (q_2 <= 31623)) (PreH50 : ((q_2 * q_2 ) <= mx_4)) (PreH51 : ((mx_4 % ( q_2 ) ) = 0)) (PreH52 : (0 <= z)) (PreH53 : (z <= 2)) (PreH54 : (0 <= ans_2)) (PreH55 : (ans_2 <= n)) (PreH56 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH57 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH58 : (CopyMaxState original copied n mx_4 )) (PreH59 : (LcmPrefixState copied n mx_4 all_3 )) (PreH60 : (Permutation copied sorted )) (PreH61 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH62 : ((mx_3 % ( q ) ) = 0)) (PreH63 : ((q * q ) <= mx_3)) (PreH64 : (a_3 <> 0)) (PreH65 : (n = ((@Zlength Z) (original)))) (PreH66 : (((@Zlength Z) (copied)) = n)) (PreH67 : (((@Zlength Z) (sorted)) = n)) (PreH68 : (1 <= n)) (PreH69 : (n <= 2000)) (PreH70 : (1 <= mx_3)) (PreH71 : (mx_3 <= 1000000000)) (PreH72 : (all_2 = mx_3)) (PreH73 : (1 <= q)) (PreH74 : (q <= 31624)) (PreH75 : (0 <= ans)) (PreH76 : (ans <= n)) (PreH77 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH78 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH79 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH80 : (CopyMaxState original copied n mx_3 )) (PreH81 : (LcmPrefixState copied n mx_3 all_2 )) (PreH82 : (Permutation copied sorted )) (PreH83 : (DivisorBestState original mx_3 q 0 ans )) (PreH84 : (a_2 <> 0)) (PreH85 : (n = ((@Zlength Z) (original)))) (PreH86 : (((@Zlength Z) (copied)) = n)) (PreH87 : (((@Zlength Z) (sorted)) = n)) (PreH88 : (1 <= n)) (PreH89 : (n <= 2000)) (PreH90 : (1 <= all)) (PreH91 : (all <= 1000000000)) (PreH92 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH93 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH94 : (CopyMaxState original copied n all )) (PreH95 : (LcmPrefixState copied n all all )) (PreH96 : (Permutation copied sorted )) (PreH97 : (Permutation copied sorted )) (PreH98 : (((@Zlength Z) (sorted)) = n)) (PreH99 : (all = mx_2)) (PreH100 : (i >= n)) (PreH101 : (a_2 <> 0)) (PreH102 : (n = ((@Zlength Z) (original)))) (PreH103 : (((@Zlength Z) (copied)) = n)) (PreH104 : (1 <= n)) (PreH105 : (n <= 2000)) (PreH106 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH107 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH108 : (1 <= mx_2)) (PreH109 : (mx_2 <= 1000000000)) (PreH110 : (0 <= i)) (PreH111 : (i <= n)) (PreH112 : (1 <= all)) (PreH113 : (all <= (mx_2 + 1 ))) (PreH114 : (CopyMaxState original copied n mx_2 )) (PreH115 : (LcmPrefixState copied i mx_2 all )) (PreH116 : (finished_i >= n)) (PreH117 : (a <> 0)) (PreH118 : (n = ((@Zlength Z) (original)))) (PreH119 : (1 <= n)) (PreH120 : (n <= 2000)) (PreH121 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH122 : (0 <= finished_i)) (PreH123 : (finished_i <= n)) (PreH124 : (0 <= mx)) (PreH125 : (mx <= 1000000000)) (PreH126 : (CopyMaxState original copied finished_i mx )) (PreH127 : (retval <> 0)) (PreH128 : (original = input_values)) (PreH129 : (n = ((@Zlength Z) (original)))) (PreH130 : (1 <= n)) (PreH131 : (n <= 2000)) (PreH132 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  (IntArray.full a_5 n sorted )
  **  (IntArray.full input n original )
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) )
&&
(FnPtrSpec.cmp_int.default))
|--
(  “ ((Znth i_2 sorted 0) = d) ”
  &&  “ (i_2 < n) ”
  &&  “ (a_5 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= mx_5) ”
  &&  “ (mx_5 <= 1000000000) ”
  &&  “ (all_4 = mx_5) ”
  &&  “ (1 <= q_3) ”
  &&  “ (q_3 <= 31623) ”
  &&  “ ((q_3 * q_3 ) <= mx_5) ”
  &&  “ ((mx_5 % ( q_3 ) ) = 0) ”
  &&  “ (0 <= z_2) ”
  &&  “ (z_2 < 2) ”
  &&  “ (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0)) ”
  &&  “ (1 <= d) ”
  &&  “ (d <= mx_5) ”
  &&  “ (0 <= ans_3) ”
  &&  “ (ans_3 <= n) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 <= n) ”
  &&  “ (0 <= present) ”
  &&  “ (present <= 1) ”
  &&  “ (0 <= count) ”
  &&  “ (count <= i_2) ”
  &&  “ (1 <= l) ”
  &&  “ (l <= (d + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n mx_5 ) ”
  &&  “ (LcmPrefixState copied n mx_5 all_4 ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (DivisorBestState original mx_5 q_3 z_2 ans_3 ) ”
  &&  “ (DivisorScanState sorted d i_2 present count l ) ”
  &&  “ (z < 2) ”
  &&  “ (a_4 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= mx_4) ”
  &&  “ (mx_4 <= 1000000000) ”
  &&  “ (all_3 = mx_4) ”
  &&  “ (1 <= q_2) ”
  &&  “ (q_2 <= 31623) ”
  &&  “ ((q_2 * q_2 ) <= mx_4) ”
  &&  “ ((mx_4 % ( q_2 ) ) = 0) ”
  &&  “ (0 <= z) ”
  &&  “ (z <= 2) ”
  &&  “ (0 <= ans_2) ”
  &&  “ (ans_2 <= n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n mx_4 ) ”
  &&  “ (LcmPrefixState copied n mx_4 all_3 ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (DivisorBestState original mx_4 q_2 z ans_2 ) ”
  &&  “ ((mx_3 % ( q ) ) = 0) ”
  &&  “ ((q * q ) <= mx_3) ”
  &&  “ (a_3 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= mx_3) ”
  &&  “ (mx_3 <= 1000000000) ”
  &&  “ (all_2 = mx_3) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 31624) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= n) ”
  &&  “ (((q - 1 ) * (q - 1 ) ) <= mx_3) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n mx_3 ) ”
  &&  “ (LcmPrefixState copied n mx_3 all_2 ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (DivisorBestState original mx_3 q 0 ans ) ”
  &&  “ (a_2 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= all) ”
  &&  “ (all <= 1000000000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n all ) ”
  &&  “ (LcmPrefixState copied n all all ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (all = mx_2) ”
  &&  “ (i >= n) ”
  &&  “ (a_2 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000))) ”
  &&  “ (1 <= mx_2) ”
  &&  “ (mx_2 <= 1000000000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= all) ”
  &&  “ (all <= (mx_2 + 1 )) ”
  &&  “ (CopyMaxState original copied n mx_2 ) ”
  &&  “ (LcmPrefixState copied i mx_2 all ) ”
  &&  “ (finished_i >= n) ”
  &&  “ (a <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ (0 <= finished_i) ”
  &&  “ (finished_i <= n) ”
  &&  “ (0 <= mx) ”
  &&  “ (mx <= 1000000000) ”
  &&  “ (CopyMaxState original copied finished_i mx ) ”
  &&  “ (retval <> 0) ”
  &&  “ (original = input_values) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  (((a_5 + (i_2 * sizeof(INT)))) # Int  |-> (Znth i_2 sorted 0))
  **  (IntArray.missing_i a_5 i_2 0 n sorted )
  **  (IntArray.full input n original )
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) )
&&
(FnPtrSpec.cmp_int.default))
.

Definition solver_partial_solve_wit_14 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z) (a_5: Z) (mx_5: Z) (all_4: Z) (q_3: Z) (z_2: Z) (d: Z) (ans_3: Z) (i_2: Z) (present: Z) (count: Z) (l: Z)  (PreH1 : ((Znth i_2 sorted 0) <> d)) (PreH2 : (i_2 < n)) (PreH3 : (a_5 <> 0)) (PreH4 : (n = ((@Zlength Z) (original)))) (PreH5 : (((@Zlength Z) (copied)) = n)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 2000)) (PreH9 : (1 <= mx_5)) (PreH10 : (mx_5 <= 1000000000)) (PreH11 : (all_4 = mx_5)) (PreH12 : (1 <= q_3)) (PreH13 : (q_3 <= 31623)) (PreH14 : ((q_3 * q_3 ) <= mx_5)) (PreH15 : ((mx_5 % ( q_3 ) ) = 0)) (PreH16 : (0 <= z_2)) (PreH17 : (z_2 < 2)) (PreH18 : (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0))) (PreH19 : (1 <= d)) (PreH20 : (d <= mx_5)) (PreH21 : (0 <= ans_3)) (PreH22 : (ans_3 <= n)) (PreH23 : (0 <= i_2)) (PreH24 : (i_2 <= n)) (PreH25 : (0 <= present)) (PreH26 : (present <= 1)) (PreH27 : (0 <= count)) (PreH28 : (count <= i_2)) (PreH29 : (1 <= l)) (PreH30 : (l <= (d + 1 ))) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH33 : (CopyMaxState original copied n mx_5 )) (PreH34 : (LcmPrefixState copied n mx_5 all_4 )) (PreH35 : (Permutation copied sorted )) (PreH36 : (DivisorBestState original mx_5 q_3 z_2 ans_3 )) (PreH37 : (DivisorScanState sorted d i_2 present count l )) (PreH38 : (z < 2)) (PreH39 : (a_4 <> 0)) (PreH40 : (n = ((@Zlength Z) (original)))) (PreH41 : (((@Zlength Z) (copied)) = n)) (PreH42 : (((@Zlength Z) (sorted)) = n)) (PreH43 : (1 <= n)) (PreH44 : (n <= 2000)) (PreH45 : (1 <= mx_4)) (PreH46 : (mx_4 <= 1000000000)) (PreH47 : (all_3 = mx_4)) (PreH48 : (1 <= q_2)) (PreH49 : (q_2 <= 31623)) (PreH50 : ((q_2 * q_2 ) <= mx_4)) (PreH51 : ((mx_4 % ( q_2 ) ) = 0)) (PreH52 : (0 <= z)) (PreH53 : (z <= 2)) (PreH54 : (0 <= ans_2)) (PreH55 : (ans_2 <= n)) (PreH56 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH57 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH58 : (CopyMaxState original copied n mx_4 )) (PreH59 : (LcmPrefixState copied n mx_4 all_3 )) (PreH60 : (Permutation copied sorted )) (PreH61 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH62 : ((mx_3 % ( q ) ) = 0)) (PreH63 : ((q * q ) <= mx_3)) (PreH64 : (a_3 <> 0)) (PreH65 : (n = ((@Zlength Z) (original)))) (PreH66 : (((@Zlength Z) (copied)) = n)) (PreH67 : (((@Zlength Z) (sorted)) = n)) (PreH68 : (1 <= n)) (PreH69 : (n <= 2000)) (PreH70 : (1 <= mx_3)) (PreH71 : (mx_3 <= 1000000000)) (PreH72 : (all_2 = mx_3)) (PreH73 : (1 <= q)) (PreH74 : (q <= 31624)) (PreH75 : (0 <= ans)) (PreH76 : (ans <= n)) (PreH77 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH78 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH79 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH80 : (CopyMaxState original copied n mx_3 )) (PreH81 : (LcmPrefixState copied n mx_3 all_2 )) (PreH82 : (Permutation copied sorted )) (PreH83 : (DivisorBestState original mx_3 q 0 ans )) (PreH84 : (a_2 <> 0)) (PreH85 : (n = ((@Zlength Z) (original)))) (PreH86 : (((@Zlength Z) (copied)) = n)) (PreH87 : (((@Zlength Z) (sorted)) = n)) (PreH88 : (1 <= n)) (PreH89 : (n <= 2000)) (PreH90 : (1 <= all)) (PreH91 : (all <= 1000000000)) (PreH92 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH93 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH94 : (CopyMaxState original copied n all )) (PreH95 : (LcmPrefixState copied n all all )) (PreH96 : (Permutation copied sorted )) (PreH97 : (Permutation copied sorted )) (PreH98 : (((@Zlength Z) (sorted)) = n)) (PreH99 : (all = mx_2)) (PreH100 : (i >= n)) (PreH101 : (a_2 <> 0)) (PreH102 : (n = ((@Zlength Z) (original)))) (PreH103 : (((@Zlength Z) (copied)) = n)) (PreH104 : (1 <= n)) (PreH105 : (n <= 2000)) (PreH106 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH107 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH108 : (1 <= mx_2)) (PreH109 : (mx_2 <= 1000000000)) (PreH110 : (0 <= i)) (PreH111 : (i <= n)) (PreH112 : (1 <= all)) (PreH113 : (all <= (mx_2 + 1 ))) (PreH114 : (CopyMaxState original copied n mx_2 )) (PreH115 : (LcmPrefixState copied i mx_2 all )) (PreH116 : (finished_i >= n)) (PreH117 : (a <> 0)) (PreH118 : (n = ((@Zlength Z) (original)))) (PreH119 : (1 <= n)) (PreH120 : (n <= 2000)) (PreH121 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH122 : (0 <= finished_i)) (PreH123 : (finished_i <= n)) (PreH124 : (0 <= mx)) (PreH125 : (mx <= 1000000000)) (PreH126 : (CopyMaxState original copied finished_i mx )) (PreH127 : (retval <> 0)) (PreH128 : (original = input_values)) (PreH129 : (n = ((@Zlength Z) (original)))) (PreH130 : (1 <= n)) (PreH131 : (n <= 2000)) (PreH132 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  (IntArray.full a_5 n sorted )
  **  (IntArray.full input n original )
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) )
&&
(FnPtrSpec.cmp_int.default))
|--
(  “ ((Znth i_2 sorted 0) <> d) ”
  &&  “ (i_2 < n) ”
  &&  “ (a_5 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= mx_5) ”
  &&  “ (mx_5 <= 1000000000) ”
  &&  “ (all_4 = mx_5) ”
  &&  “ (1 <= q_3) ”
  &&  “ (q_3 <= 31623) ”
  &&  “ ((q_3 * q_3 ) <= mx_5) ”
  &&  “ ((mx_5 % ( q_3 ) ) = 0) ”
  &&  “ (0 <= z_2) ”
  &&  “ (z_2 < 2) ”
  &&  “ (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0)) ”
  &&  “ (1 <= d) ”
  &&  “ (d <= mx_5) ”
  &&  “ (0 <= ans_3) ”
  &&  “ (ans_3 <= n) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 <= n) ”
  &&  “ (0 <= present) ”
  &&  “ (present <= 1) ”
  &&  “ (0 <= count) ”
  &&  “ (count <= i_2) ”
  &&  “ (1 <= l) ”
  &&  “ (l <= (d + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n mx_5 ) ”
  &&  “ (LcmPrefixState copied n mx_5 all_4 ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (DivisorBestState original mx_5 q_3 z_2 ans_3 ) ”
  &&  “ (DivisorScanState sorted d i_2 present count l ) ”
  &&  “ (z < 2) ”
  &&  “ (a_4 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= mx_4) ”
  &&  “ (mx_4 <= 1000000000) ”
  &&  “ (all_3 = mx_4) ”
  &&  “ (1 <= q_2) ”
  &&  “ (q_2 <= 31623) ”
  &&  “ ((q_2 * q_2 ) <= mx_4) ”
  &&  “ ((mx_4 % ( q_2 ) ) = 0) ”
  &&  “ (0 <= z) ”
  &&  “ (z <= 2) ”
  &&  “ (0 <= ans_2) ”
  &&  “ (ans_2 <= n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n mx_4 ) ”
  &&  “ (LcmPrefixState copied n mx_4 all_3 ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (DivisorBestState original mx_4 q_2 z ans_2 ) ”
  &&  “ ((mx_3 % ( q ) ) = 0) ”
  &&  “ ((q * q ) <= mx_3) ”
  &&  “ (a_3 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= mx_3) ”
  &&  “ (mx_3 <= 1000000000) ”
  &&  “ (all_2 = mx_3) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 31624) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= n) ”
  &&  “ (((q - 1 ) * (q - 1 ) ) <= mx_3) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n mx_3 ) ”
  &&  “ (LcmPrefixState copied n mx_3 all_2 ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (DivisorBestState original mx_3 q 0 ans ) ”
  &&  “ (a_2 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= all) ”
  &&  “ (all <= 1000000000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n all ) ”
  &&  “ (LcmPrefixState copied n all all ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (all = mx_2) ”
  &&  “ (i >= n) ”
  &&  “ (a_2 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000))) ”
  &&  “ (1 <= mx_2) ”
  &&  “ (mx_2 <= 1000000000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= all) ”
  &&  “ (all <= (mx_2 + 1 )) ”
  &&  “ (CopyMaxState original copied n mx_2 ) ”
  &&  “ (LcmPrefixState copied i mx_2 all ) ”
  &&  “ (finished_i >= n) ”
  &&  “ (a <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ (0 <= finished_i) ”
  &&  “ (finished_i <= n) ”
  &&  “ (0 <= mx) ”
  &&  “ (mx <= 1000000000) ”
  &&  “ (CopyMaxState original copied finished_i mx ) ”
  &&  “ (retval <> 0) ”
  &&  “ (original = input_values) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  (((a_5 + (i_2 * sizeof(INT)))) # Int  |-> (Znth i_2 sorted 0))
  **  (IntArray.missing_i a_5 i_2 0 n sorted )
  **  (IntArray.full input n original )
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) )
&&
(FnPtrSpec.cmp_int.default))
.

Definition solver_partial_solve_wit_15 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z) (a_5: Z) (mx_5: Z) (all_4: Z) (q_3: Z) (z_2: Z) (d: Z) (ans_3: Z) (i_2: Z) (present: Z) (count: Z) (l: Z)  (PreH1 : ((d % ( (Znth i_2 sorted 0) ) ) = 0)) (PreH2 : ((Znth i_2 sorted 0) = d)) (PreH3 : (i_2 < n)) (PreH4 : (a_5 <> 0)) (PreH5 : (n = ((@Zlength Z) (original)))) (PreH6 : (((@Zlength Z) (copied)) = n)) (PreH7 : (((@Zlength Z) (sorted)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : (1 <= mx_5)) (PreH11 : (mx_5 <= 1000000000)) (PreH12 : (all_4 = mx_5)) (PreH13 : (1 <= q_3)) (PreH14 : (q_3 <= 31623)) (PreH15 : ((q_3 * q_3 ) <= mx_5)) (PreH16 : ((mx_5 % ( q_3 ) ) = 0)) (PreH17 : (0 <= z_2)) (PreH18 : (z_2 < 2)) (PreH19 : (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0))) (PreH20 : (1 <= d)) (PreH21 : (d <= mx_5)) (PreH22 : (0 <= ans_3)) (PreH23 : (ans_3 <= n)) (PreH24 : (0 <= i_2)) (PreH25 : (i_2 <= n)) (PreH26 : (0 <= present)) (PreH27 : (present <= 1)) (PreH28 : (0 <= count)) (PreH29 : (count <= i_2)) (PreH30 : (1 <= l)) (PreH31 : (l <= (d + 1 ))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH33 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH34 : (CopyMaxState original copied n mx_5 )) (PreH35 : (LcmPrefixState copied n mx_5 all_4 )) (PreH36 : (Permutation copied sorted )) (PreH37 : (DivisorBestState original mx_5 q_3 z_2 ans_3 )) (PreH38 : (DivisorScanState sorted d i_2 present count l )) (PreH39 : (z < 2)) (PreH40 : (a_4 <> 0)) (PreH41 : (n = ((@Zlength Z) (original)))) (PreH42 : (((@Zlength Z) (copied)) = n)) (PreH43 : (((@Zlength Z) (sorted)) = n)) (PreH44 : (1 <= n)) (PreH45 : (n <= 2000)) (PreH46 : (1 <= mx_4)) (PreH47 : (mx_4 <= 1000000000)) (PreH48 : (all_3 = mx_4)) (PreH49 : (1 <= q_2)) (PreH50 : (q_2 <= 31623)) (PreH51 : ((q_2 * q_2 ) <= mx_4)) (PreH52 : ((mx_4 % ( q_2 ) ) = 0)) (PreH53 : (0 <= z)) (PreH54 : (z <= 2)) (PreH55 : (0 <= ans_2)) (PreH56 : (ans_2 <= n)) (PreH57 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH58 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH59 : (CopyMaxState original copied n mx_4 )) (PreH60 : (LcmPrefixState copied n mx_4 all_3 )) (PreH61 : (Permutation copied sorted )) (PreH62 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH63 : ((mx_3 % ( q ) ) = 0)) (PreH64 : ((q * q ) <= mx_3)) (PreH65 : (a_3 <> 0)) (PreH66 : (n = ((@Zlength Z) (original)))) (PreH67 : (((@Zlength Z) (copied)) = n)) (PreH68 : (((@Zlength Z) (sorted)) = n)) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : (1 <= mx_3)) (PreH72 : (mx_3 <= 1000000000)) (PreH73 : (all_2 = mx_3)) (PreH74 : (1 <= q)) (PreH75 : (q <= 31624)) (PreH76 : (0 <= ans)) (PreH77 : (ans <= n)) (PreH78 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH79 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH80 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH81 : (CopyMaxState original copied n mx_3 )) (PreH82 : (LcmPrefixState copied n mx_3 all_2 )) (PreH83 : (Permutation copied sorted )) (PreH84 : (DivisorBestState original mx_3 q 0 ans )) (PreH85 : (a_2 <> 0)) (PreH86 : (n = ((@Zlength Z) (original)))) (PreH87 : (((@Zlength Z) (copied)) = n)) (PreH88 : (((@Zlength Z) (sorted)) = n)) (PreH89 : (1 <= n)) (PreH90 : (n <= 2000)) (PreH91 : (1 <= all)) (PreH92 : (all <= 1000000000)) (PreH93 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH94 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH95 : (CopyMaxState original copied n all )) (PreH96 : (LcmPrefixState copied n all all )) (PreH97 : (Permutation copied sorted )) (PreH98 : (Permutation copied sorted )) (PreH99 : (((@Zlength Z) (sorted)) = n)) (PreH100 : (all = mx_2)) (PreH101 : (i >= n)) (PreH102 : (a_2 <> 0)) (PreH103 : (n = ((@Zlength Z) (original)))) (PreH104 : (((@Zlength Z) (copied)) = n)) (PreH105 : (1 <= n)) (PreH106 : (n <= 2000)) (PreH107 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH108 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH109 : (1 <= mx_2)) (PreH110 : (mx_2 <= 1000000000)) (PreH111 : (0 <= i)) (PreH112 : (i <= n)) (PreH113 : (1 <= all)) (PreH114 : (all <= (mx_2 + 1 ))) (PreH115 : (CopyMaxState original copied n mx_2 )) (PreH116 : (LcmPrefixState copied i mx_2 all )) (PreH117 : (finished_i >= n)) (PreH118 : (a <> 0)) (PreH119 : (n = ((@Zlength Z) (original)))) (PreH120 : (1 <= n)) (PreH121 : (n <= 2000)) (PreH122 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH123 : (0 <= finished_i)) (PreH124 : (finished_i <= n)) (PreH125 : (0 <= mx)) (PreH126 : (mx <= 1000000000)) (PreH127 : (CopyMaxState original copied finished_i mx )) (PreH128 : (retval <> 0)) (PreH129 : (original = input_values)) (PreH130 : (n = ((@Zlength Z) (original)))) (PreH131 : (1 <= n)) (PreH132 : (n <= 2000)) (PreH133 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  (IntArray.full a_5 n sorted )
  **  (IntArray.full input n original )
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) )
&&
(FnPtrSpec.cmp_int.default))
|--
(  “ ((d % ( (Znth i_2 sorted 0) ) ) = 0) ”
  &&  “ ((Znth i_2 sorted 0) = d) ”
  &&  “ (i_2 < n) ”
  &&  “ (a_5 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= mx_5) ”
  &&  “ (mx_5 <= 1000000000) ”
  &&  “ (all_4 = mx_5) ”
  &&  “ (1 <= q_3) ”
  &&  “ (q_3 <= 31623) ”
  &&  “ ((q_3 * q_3 ) <= mx_5) ”
  &&  “ ((mx_5 % ( q_3 ) ) = 0) ”
  &&  “ (0 <= z_2) ”
  &&  “ (z_2 < 2) ”
  &&  “ (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0)) ”
  &&  “ (1 <= d) ”
  &&  “ (d <= mx_5) ”
  &&  “ (0 <= ans_3) ”
  &&  “ (ans_3 <= n) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 <= n) ”
  &&  “ (0 <= present) ”
  &&  “ (present <= 1) ”
  &&  “ (0 <= count) ”
  &&  “ (count <= i_2) ”
  &&  “ (1 <= l) ”
  &&  “ (l <= (d + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n mx_5 ) ”
  &&  “ (LcmPrefixState copied n mx_5 all_4 ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (DivisorBestState original mx_5 q_3 z_2 ans_3 ) ”
  &&  “ (DivisorScanState sorted d i_2 present count l ) ”
  &&  “ (z < 2) ”
  &&  “ (a_4 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= mx_4) ”
  &&  “ (mx_4 <= 1000000000) ”
  &&  “ (all_3 = mx_4) ”
  &&  “ (1 <= q_2) ”
  &&  “ (q_2 <= 31623) ”
  &&  “ ((q_2 * q_2 ) <= mx_4) ”
  &&  “ ((mx_4 % ( q_2 ) ) = 0) ”
  &&  “ (0 <= z) ”
  &&  “ (z <= 2) ”
  &&  “ (0 <= ans_2) ”
  &&  “ (ans_2 <= n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n mx_4 ) ”
  &&  “ (LcmPrefixState copied n mx_4 all_3 ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (DivisorBestState original mx_4 q_2 z ans_2 ) ”
  &&  “ ((mx_3 % ( q ) ) = 0) ”
  &&  “ ((q * q ) <= mx_3) ”
  &&  “ (a_3 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= mx_3) ”
  &&  “ (mx_3 <= 1000000000) ”
  &&  “ (all_2 = mx_3) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 31624) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= n) ”
  &&  “ (((q - 1 ) * (q - 1 ) ) <= mx_3) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n mx_3 ) ”
  &&  “ (LcmPrefixState copied n mx_3 all_2 ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (DivisorBestState original mx_3 q 0 ans ) ”
  &&  “ (a_2 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= all) ”
  &&  “ (all <= 1000000000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n all ) ”
  &&  “ (LcmPrefixState copied n all all ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (all = mx_2) ”
  &&  “ (i >= n) ”
  &&  “ (a_2 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000))) ”
  &&  “ (1 <= mx_2) ”
  &&  “ (mx_2 <= 1000000000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= all) ”
  &&  “ (all <= (mx_2 + 1 )) ”
  &&  “ (CopyMaxState original copied n mx_2 ) ”
  &&  “ (LcmPrefixState copied i mx_2 all ) ”
  &&  “ (finished_i >= n) ”
  &&  “ (a <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ (0 <= finished_i) ”
  &&  “ (finished_i <= n) ”
  &&  “ (0 <= mx) ”
  &&  “ (mx <= 1000000000) ”
  &&  “ (CopyMaxState original copied finished_i mx ) ”
  &&  “ (retval <> 0) ”
  &&  “ (original = input_values) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  (((a_5 + (i_2 * sizeof(INT)))) # Int  |-> (Znth i_2 sorted 0))
  **  (IntArray.missing_i a_5 i_2 0 n sorted )
  **  (IntArray.full input n original )
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) )
&&
(FnPtrSpec.cmp_int.default))
.

Definition solver_partial_solve_wit_16 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z) (a_5: Z) (mx_5: Z) (all_4: Z) (q_3: Z) (z_2: Z) (d: Z) (ans_3: Z) (i_2: Z) (present: Z) (count: Z) (l: Z)  (PreH1 : ((d % ( (Znth i_2 sorted 0) ) ) = 0)) (PreH2 : ((Znth i_2 sorted 0) = d)) (PreH3 : (i_2 < n)) (PreH4 : (a_5 <> 0)) (PreH5 : (n = ((@Zlength Z) (original)))) (PreH6 : (((@Zlength Z) (copied)) = n)) (PreH7 : (((@Zlength Z) (sorted)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : (1 <= mx_5)) (PreH11 : (mx_5 <= 1000000000)) (PreH12 : (all_4 = mx_5)) (PreH13 : (1 <= q_3)) (PreH14 : (q_3 <= 31623)) (PreH15 : ((q_3 * q_3 ) <= mx_5)) (PreH16 : ((mx_5 % ( q_3 ) ) = 0)) (PreH17 : (0 <= z_2)) (PreH18 : (z_2 < 2)) (PreH19 : (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0))) (PreH20 : (1 <= d)) (PreH21 : (d <= mx_5)) (PreH22 : (0 <= ans_3)) (PreH23 : (ans_3 <= n)) (PreH24 : (0 <= i_2)) (PreH25 : (i_2 <= n)) (PreH26 : (0 <= present)) (PreH27 : (present <= 1)) (PreH28 : (0 <= count)) (PreH29 : (count <= i_2)) (PreH30 : (1 <= l)) (PreH31 : (l <= (d + 1 ))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH33 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH34 : (CopyMaxState original copied n mx_5 )) (PreH35 : (LcmPrefixState copied n mx_5 all_4 )) (PreH36 : (Permutation copied sorted )) (PreH37 : (DivisorBestState original mx_5 q_3 z_2 ans_3 )) (PreH38 : (DivisorScanState sorted d i_2 present count l )) (PreH39 : (z < 2)) (PreH40 : (a_4 <> 0)) (PreH41 : (n = ((@Zlength Z) (original)))) (PreH42 : (((@Zlength Z) (copied)) = n)) (PreH43 : (((@Zlength Z) (sorted)) = n)) (PreH44 : (1 <= n)) (PreH45 : (n <= 2000)) (PreH46 : (1 <= mx_4)) (PreH47 : (mx_4 <= 1000000000)) (PreH48 : (all_3 = mx_4)) (PreH49 : (1 <= q_2)) (PreH50 : (q_2 <= 31623)) (PreH51 : ((q_2 * q_2 ) <= mx_4)) (PreH52 : ((mx_4 % ( q_2 ) ) = 0)) (PreH53 : (0 <= z)) (PreH54 : (z <= 2)) (PreH55 : (0 <= ans_2)) (PreH56 : (ans_2 <= n)) (PreH57 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH58 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH59 : (CopyMaxState original copied n mx_4 )) (PreH60 : (LcmPrefixState copied n mx_4 all_3 )) (PreH61 : (Permutation copied sorted )) (PreH62 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH63 : ((mx_3 % ( q ) ) = 0)) (PreH64 : ((q * q ) <= mx_3)) (PreH65 : (a_3 <> 0)) (PreH66 : (n = ((@Zlength Z) (original)))) (PreH67 : (((@Zlength Z) (copied)) = n)) (PreH68 : (((@Zlength Z) (sorted)) = n)) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : (1 <= mx_3)) (PreH72 : (mx_3 <= 1000000000)) (PreH73 : (all_2 = mx_3)) (PreH74 : (1 <= q)) (PreH75 : (q <= 31624)) (PreH76 : (0 <= ans)) (PreH77 : (ans <= n)) (PreH78 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH79 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH80 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH81 : (CopyMaxState original copied n mx_3 )) (PreH82 : (LcmPrefixState copied n mx_3 all_2 )) (PreH83 : (Permutation copied sorted )) (PreH84 : (DivisorBestState original mx_3 q 0 ans )) (PreH85 : (a_2 <> 0)) (PreH86 : (n = ((@Zlength Z) (original)))) (PreH87 : (((@Zlength Z) (copied)) = n)) (PreH88 : (((@Zlength Z) (sorted)) = n)) (PreH89 : (1 <= n)) (PreH90 : (n <= 2000)) (PreH91 : (1 <= all)) (PreH92 : (all <= 1000000000)) (PreH93 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH94 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH95 : (CopyMaxState original copied n all )) (PreH96 : (LcmPrefixState copied n all all )) (PreH97 : (Permutation copied sorted )) (PreH98 : (Permutation copied sorted )) (PreH99 : (((@Zlength Z) (sorted)) = n)) (PreH100 : (all = mx_2)) (PreH101 : (i >= n)) (PreH102 : (a_2 <> 0)) (PreH103 : (n = ((@Zlength Z) (original)))) (PreH104 : (((@Zlength Z) (copied)) = n)) (PreH105 : (1 <= n)) (PreH106 : (n <= 2000)) (PreH107 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH108 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH109 : (1 <= mx_2)) (PreH110 : (mx_2 <= 1000000000)) (PreH111 : (0 <= i)) (PreH112 : (i <= n)) (PreH113 : (1 <= all)) (PreH114 : (all <= (mx_2 + 1 ))) (PreH115 : (CopyMaxState original copied n mx_2 )) (PreH116 : (LcmPrefixState copied i mx_2 all )) (PreH117 : (finished_i >= n)) (PreH118 : (a <> 0)) (PreH119 : (n = ((@Zlength Z) (original)))) (PreH120 : (1 <= n)) (PreH121 : (n <= 2000)) (PreH122 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH123 : (0 <= finished_i)) (PreH124 : (finished_i <= n)) (PreH125 : (0 <= mx)) (PreH126 : (mx <= 1000000000)) (PreH127 : (CopyMaxState original copied finished_i mx )) (PreH128 : (retval <> 0)) (PreH129 : (original = input_values)) (PreH130 : (n = ((@Zlength Z) (original)))) (PreH131 : (1 <= n)) (PreH132 : (n <= 2000)) (PreH133 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  (IntArray.full a_5 n sorted )
  **  (IntArray.full input n original )
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) )
&&
(FnPtrSpec.cmp_int.default))
|--
(  “ (1 <= d) ”
  &&  “ (d <= 1000000000) ”
  &&  “ (1 <= l) ”
  &&  “ (l <= (d + 1 )) ”
  &&  “ (1 <= (Znth i_2 sorted 0)) ”
  &&  “ ((Znth i_2 sorted 0) <= d) ”
  &&  “ ((d % ( (Znth i_2 sorted 0) ) ) = 0) ”
  &&  “ ((Znth i_2 sorted 0) = d) ”
  &&  “ (i_2 < n) ”
  &&  “ (a_5 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= mx_5) ”
  &&  “ (mx_5 <= 1000000000) ”
  &&  “ (all_4 = mx_5) ”
  &&  “ (1 <= q_3) ”
  &&  “ (q_3 <= 31623) ”
  &&  “ ((q_3 * q_3 ) <= mx_5) ”
  &&  “ ((mx_5 % ( q_3 ) ) = 0) ”
  &&  “ (0 <= z_2) ”
  &&  “ (z_2 < 2) ”
  &&  “ (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0)) ”
  &&  “ (1 <= d) ”
  &&  “ (d <= mx_5) ”
  &&  “ (0 <= ans_3) ”
  &&  “ (ans_3 <= n) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 <= n) ”
  &&  “ (0 <= present) ”
  &&  “ (present <= 1) ”
  &&  “ (0 <= count) ”
  &&  “ (count <= i_2) ”
  &&  “ (1 <= l) ”
  &&  “ (l <= (d + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n mx_5 ) ”
  &&  “ (LcmPrefixState copied n mx_5 all_4 ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (DivisorBestState original mx_5 q_3 z_2 ans_3 ) ”
  &&  “ (DivisorScanState sorted d i_2 present count l ) ”
  &&  “ (z < 2) ”
  &&  “ (a_4 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= mx_4) ”
  &&  “ (mx_4 <= 1000000000) ”
  &&  “ (all_3 = mx_4) ”
  &&  “ (1 <= q_2) ”
  &&  “ (q_2 <= 31623) ”
  &&  “ ((q_2 * q_2 ) <= mx_4) ”
  &&  “ ((mx_4 % ( q_2 ) ) = 0) ”
  &&  “ (0 <= z) ”
  &&  “ (z <= 2) ”
  &&  “ (0 <= ans_2) ”
  &&  “ (ans_2 <= n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n mx_4 ) ”
  &&  “ (LcmPrefixState copied n mx_4 all_3 ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (DivisorBestState original mx_4 q_2 z ans_2 ) ”
  &&  “ ((mx_3 % ( q ) ) = 0) ”
  &&  “ ((q * q ) <= mx_3) ”
  &&  “ (a_3 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= mx_3) ”
  &&  “ (mx_3 <= 1000000000) ”
  &&  “ (all_2 = mx_3) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 31624) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= n) ”
  &&  “ (((q - 1 ) * (q - 1 ) ) <= mx_3) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n mx_3 ) ”
  &&  “ (LcmPrefixState copied n mx_3 all_2 ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (DivisorBestState original mx_3 q 0 ans ) ”
  &&  “ (a_2 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= all) ”
  &&  “ (all <= 1000000000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n all ) ”
  &&  “ (LcmPrefixState copied n all all ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (all = mx_2) ”
  &&  “ (i >= n) ”
  &&  “ (a_2 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000))) ”
  &&  “ (1 <= mx_2) ”
  &&  “ (mx_2 <= 1000000000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= all) ”
  &&  “ (all <= (mx_2 + 1 )) ”
  &&  “ (CopyMaxState original copied n mx_2 ) ”
  &&  “ (LcmPrefixState copied i mx_2 all ) ”
  &&  “ (finished_i >= n) ”
  &&  “ (a <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ (0 <= finished_i) ”
  &&  “ (finished_i <= n) ”
  &&  “ (0 <= mx) ”
  &&  “ (mx <= 1000000000) ”
  &&  “ (CopyMaxState original copied finished_i mx ) ”
  &&  “ (retval <> 0) ”
  &&  “ (original = input_values) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  (IntArray.full a_5 n sorted )
  **  (IntArray.full input n original )
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) )
&&
(FnPtrSpec.cmp_int.default))
.

Definition solver_partial_solve_wit_17 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z) (a_5: Z) (mx_5: Z) (all_4: Z) (q_3: Z) (z_2: Z) (d: Z) (ans_3: Z) (i_2: Z) (present: Z) (count: Z) (l: Z)  (PreH1 : ((d % ( (Znth i_2 sorted 0) ) ) = 0)) (PreH2 : ((Znth i_2 sorted 0) <> d)) (PreH3 : (i_2 < n)) (PreH4 : (a_5 <> 0)) (PreH5 : (n = ((@Zlength Z) (original)))) (PreH6 : (((@Zlength Z) (copied)) = n)) (PreH7 : (((@Zlength Z) (sorted)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : (1 <= mx_5)) (PreH11 : (mx_5 <= 1000000000)) (PreH12 : (all_4 = mx_5)) (PreH13 : (1 <= q_3)) (PreH14 : (q_3 <= 31623)) (PreH15 : ((q_3 * q_3 ) <= mx_5)) (PreH16 : ((mx_5 % ( q_3 ) ) = 0)) (PreH17 : (0 <= z_2)) (PreH18 : (z_2 < 2)) (PreH19 : (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0))) (PreH20 : (1 <= d)) (PreH21 : (d <= mx_5)) (PreH22 : (0 <= ans_3)) (PreH23 : (ans_3 <= n)) (PreH24 : (0 <= i_2)) (PreH25 : (i_2 <= n)) (PreH26 : (0 <= present)) (PreH27 : (present <= 1)) (PreH28 : (0 <= count)) (PreH29 : (count <= i_2)) (PreH30 : (1 <= l)) (PreH31 : (l <= (d + 1 ))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH33 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH34 : (CopyMaxState original copied n mx_5 )) (PreH35 : (LcmPrefixState copied n mx_5 all_4 )) (PreH36 : (Permutation copied sorted )) (PreH37 : (DivisorBestState original mx_5 q_3 z_2 ans_3 )) (PreH38 : (DivisorScanState sorted d i_2 present count l )) (PreH39 : (z < 2)) (PreH40 : (a_4 <> 0)) (PreH41 : (n = ((@Zlength Z) (original)))) (PreH42 : (((@Zlength Z) (copied)) = n)) (PreH43 : (((@Zlength Z) (sorted)) = n)) (PreH44 : (1 <= n)) (PreH45 : (n <= 2000)) (PreH46 : (1 <= mx_4)) (PreH47 : (mx_4 <= 1000000000)) (PreH48 : (all_3 = mx_4)) (PreH49 : (1 <= q_2)) (PreH50 : (q_2 <= 31623)) (PreH51 : ((q_2 * q_2 ) <= mx_4)) (PreH52 : ((mx_4 % ( q_2 ) ) = 0)) (PreH53 : (0 <= z)) (PreH54 : (z <= 2)) (PreH55 : (0 <= ans_2)) (PreH56 : (ans_2 <= n)) (PreH57 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH58 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH59 : (CopyMaxState original copied n mx_4 )) (PreH60 : (LcmPrefixState copied n mx_4 all_3 )) (PreH61 : (Permutation copied sorted )) (PreH62 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH63 : ((mx_3 % ( q ) ) = 0)) (PreH64 : ((q * q ) <= mx_3)) (PreH65 : (a_3 <> 0)) (PreH66 : (n = ((@Zlength Z) (original)))) (PreH67 : (((@Zlength Z) (copied)) = n)) (PreH68 : (((@Zlength Z) (sorted)) = n)) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : (1 <= mx_3)) (PreH72 : (mx_3 <= 1000000000)) (PreH73 : (all_2 = mx_3)) (PreH74 : (1 <= q)) (PreH75 : (q <= 31624)) (PreH76 : (0 <= ans)) (PreH77 : (ans <= n)) (PreH78 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH79 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH80 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH81 : (CopyMaxState original copied n mx_3 )) (PreH82 : (LcmPrefixState copied n mx_3 all_2 )) (PreH83 : (Permutation copied sorted )) (PreH84 : (DivisorBestState original mx_3 q 0 ans )) (PreH85 : (a_2 <> 0)) (PreH86 : (n = ((@Zlength Z) (original)))) (PreH87 : (((@Zlength Z) (copied)) = n)) (PreH88 : (((@Zlength Z) (sorted)) = n)) (PreH89 : (1 <= n)) (PreH90 : (n <= 2000)) (PreH91 : (1 <= all)) (PreH92 : (all <= 1000000000)) (PreH93 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH94 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH95 : (CopyMaxState original copied n all )) (PreH96 : (LcmPrefixState copied n all all )) (PreH97 : (Permutation copied sorted )) (PreH98 : (Permutation copied sorted )) (PreH99 : (((@Zlength Z) (sorted)) = n)) (PreH100 : (all = mx_2)) (PreH101 : (i >= n)) (PreH102 : (a_2 <> 0)) (PreH103 : (n = ((@Zlength Z) (original)))) (PreH104 : (((@Zlength Z) (copied)) = n)) (PreH105 : (1 <= n)) (PreH106 : (n <= 2000)) (PreH107 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH108 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH109 : (1 <= mx_2)) (PreH110 : (mx_2 <= 1000000000)) (PreH111 : (0 <= i)) (PreH112 : (i <= n)) (PreH113 : (1 <= all)) (PreH114 : (all <= (mx_2 + 1 ))) (PreH115 : (CopyMaxState original copied n mx_2 )) (PreH116 : (LcmPrefixState copied i mx_2 all )) (PreH117 : (finished_i >= n)) (PreH118 : (a <> 0)) (PreH119 : (n = ((@Zlength Z) (original)))) (PreH120 : (1 <= n)) (PreH121 : (n <= 2000)) (PreH122 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH123 : (0 <= finished_i)) (PreH124 : (finished_i <= n)) (PreH125 : (0 <= mx)) (PreH126 : (mx <= 1000000000)) (PreH127 : (CopyMaxState original copied finished_i mx )) (PreH128 : (retval <> 0)) (PreH129 : (original = input_values)) (PreH130 : (n = ((@Zlength Z) (original)))) (PreH131 : (1 <= n)) (PreH132 : (n <= 2000)) (PreH133 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  (IntArray.full a_5 n sorted )
  **  (IntArray.full input n original )
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) )
&&
(FnPtrSpec.cmp_int.default))
|--
(  “ ((d % ( (Znth i_2 sorted 0) ) ) = 0) ”
  &&  “ ((Znth i_2 sorted 0) <> d) ”
  &&  “ (i_2 < n) ”
  &&  “ (a_5 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= mx_5) ”
  &&  “ (mx_5 <= 1000000000) ”
  &&  “ (all_4 = mx_5) ”
  &&  “ (1 <= q_3) ”
  &&  “ (q_3 <= 31623) ”
  &&  “ ((q_3 * q_3 ) <= mx_5) ”
  &&  “ ((mx_5 % ( q_3 ) ) = 0) ”
  &&  “ (0 <= z_2) ”
  &&  “ (z_2 < 2) ”
  &&  “ (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0)) ”
  &&  “ (1 <= d) ”
  &&  “ (d <= mx_5) ”
  &&  “ (0 <= ans_3) ”
  &&  “ (ans_3 <= n) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 <= n) ”
  &&  “ (0 <= present) ”
  &&  “ (present <= 1) ”
  &&  “ (0 <= count) ”
  &&  “ (count <= i_2) ”
  &&  “ (1 <= l) ”
  &&  “ (l <= (d + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n mx_5 ) ”
  &&  “ (LcmPrefixState copied n mx_5 all_4 ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (DivisorBestState original mx_5 q_3 z_2 ans_3 ) ”
  &&  “ (DivisorScanState sorted d i_2 present count l ) ”
  &&  “ (z < 2) ”
  &&  “ (a_4 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= mx_4) ”
  &&  “ (mx_4 <= 1000000000) ”
  &&  “ (all_3 = mx_4) ”
  &&  “ (1 <= q_2) ”
  &&  “ (q_2 <= 31623) ”
  &&  “ ((q_2 * q_2 ) <= mx_4) ”
  &&  “ ((mx_4 % ( q_2 ) ) = 0) ”
  &&  “ (0 <= z) ”
  &&  “ (z <= 2) ”
  &&  “ (0 <= ans_2) ”
  &&  “ (ans_2 <= n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n mx_4 ) ”
  &&  “ (LcmPrefixState copied n mx_4 all_3 ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (DivisorBestState original mx_4 q_2 z ans_2 ) ”
  &&  “ ((mx_3 % ( q ) ) = 0) ”
  &&  “ ((q * q ) <= mx_3) ”
  &&  “ (a_3 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= mx_3) ”
  &&  “ (mx_3 <= 1000000000) ”
  &&  “ (all_2 = mx_3) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 31624) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= n) ”
  &&  “ (((q - 1 ) * (q - 1 ) ) <= mx_3) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n mx_3 ) ”
  &&  “ (LcmPrefixState copied n mx_3 all_2 ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (DivisorBestState original mx_3 q 0 ans ) ”
  &&  “ (a_2 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= all) ”
  &&  “ (all <= 1000000000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n all ) ”
  &&  “ (LcmPrefixState copied n all all ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (all = mx_2) ”
  &&  “ (i >= n) ”
  &&  “ (a_2 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000))) ”
  &&  “ (1 <= mx_2) ”
  &&  “ (mx_2 <= 1000000000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= all) ”
  &&  “ (all <= (mx_2 + 1 )) ”
  &&  “ (CopyMaxState original copied n mx_2 ) ”
  &&  “ (LcmPrefixState copied i mx_2 all ) ”
  &&  “ (finished_i >= n) ”
  &&  “ (a <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ (0 <= finished_i) ”
  &&  “ (finished_i <= n) ”
  &&  “ (0 <= mx) ”
  &&  “ (mx <= 1000000000) ”
  &&  “ (CopyMaxState original copied finished_i mx ) ”
  &&  “ (retval <> 0) ”
  &&  “ (original = input_values) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  (((a_5 + (i_2 * sizeof(INT)))) # Int  |-> (Znth i_2 sorted 0))
  **  (IntArray.missing_i a_5 i_2 0 n sorted )
  **  (IntArray.full input n original )
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) )
&&
(FnPtrSpec.cmp_int.default))
.

Definition solver_partial_solve_wit_18_pure :=
(
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z) (a_5: Z) (mx_5: Z) (all_4: Z) (q_3: Z) (z_2: Z) (d: Z) (ans_3: Z) (i_2: Z) (present: Z) (count: Z) (l: Z)  (PreH1 : ((d % ( (Znth i_2 sorted 0) ) ) = 0)) (PreH2 : ((Znth i_2 sorted 0) <> d)) (PreH3 : (i_2 < n)) (PreH4 : (a_5 <> 0)) (PreH5 : (n = ((@Zlength Z) (original)))) (PreH6 : (((@Zlength Z) (copied)) = n)) (PreH7 : (((@Zlength Z) (sorted)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : (1 <= mx_5)) (PreH11 : (mx_5 <= 1000000000)) (PreH12 : (all_4 = mx_5)) (PreH13 : (1 <= q_3)) (PreH14 : (q_3 <= 31623)) (PreH15 : ((q_3 * q_3 ) <= mx_5)) (PreH16 : ((mx_5 % ( q_3 ) ) = 0)) (PreH17 : (0 <= z_2)) (PreH18 : (z_2 < 2)) (PreH19 : (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0))) (PreH20 : (1 <= d)) (PreH21 : (d <= mx_5)) (PreH22 : (0 <= ans_3)) (PreH23 : (ans_3 <= n)) (PreH24 : (0 <= i_2)) (PreH25 : (i_2 <= n)) (PreH26 : (0 <= present)) (PreH27 : (present <= 1)) (PreH28 : (0 <= count)) (PreH29 : (count <= i_2)) (PreH30 : (1 <= l)) (PreH31 : (l <= (d + 1 ))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH33 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH34 : (CopyMaxState original copied n mx_5 )) (PreH35 : (LcmPrefixState copied n mx_5 all_4 )) (PreH36 : (Permutation copied sorted )) (PreH37 : (DivisorBestState original mx_5 q_3 z_2 ans_3 )) (PreH38 : (DivisorScanState sorted d i_2 present count l )) (PreH39 : (z < 2)) (PreH40 : (a_4 <> 0)) (PreH41 : (n = ((@Zlength Z) (original)))) (PreH42 : (((@Zlength Z) (copied)) = n)) (PreH43 : (((@Zlength Z) (sorted)) = n)) (PreH44 : (1 <= n)) (PreH45 : (n <= 2000)) (PreH46 : (1 <= mx_4)) (PreH47 : (mx_4 <= 1000000000)) (PreH48 : (all_3 = mx_4)) (PreH49 : (1 <= q_2)) (PreH50 : (q_2 <= 31623)) (PreH51 : ((q_2 * q_2 ) <= mx_4)) (PreH52 : ((mx_4 % ( q_2 ) ) = 0)) (PreH53 : (0 <= z)) (PreH54 : (z <= 2)) (PreH55 : (0 <= ans_2)) (PreH56 : (ans_2 <= n)) (PreH57 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH58 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH59 : (CopyMaxState original copied n mx_4 )) (PreH60 : (LcmPrefixState copied n mx_4 all_3 )) (PreH61 : (Permutation copied sorted )) (PreH62 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH63 : ((mx_3 % ( q ) ) = 0)) (PreH64 : ((q * q ) <= mx_3)) (PreH65 : (a_3 <> 0)) (PreH66 : (n = ((@Zlength Z) (original)))) (PreH67 : (((@Zlength Z) (copied)) = n)) (PreH68 : (((@Zlength Z) (sorted)) = n)) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : (1 <= mx_3)) (PreH72 : (mx_3 <= 1000000000)) (PreH73 : (all_2 = mx_3)) (PreH74 : (1 <= q)) (PreH75 : (q <= 31624)) (PreH76 : (0 <= ans)) (PreH77 : (ans <= n)) (PreH78 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH79 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH80 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH81 : (CopyMaxState original copied n mx_3 )) (PreH82 : (LcmPrefixState copied n mx_3 all_2 )) (PreH83 : (Permutation copied sorted )) (PreH84 : (DivisorBestState original mx_3 q 0 ans )) (PreH85 : (a_2 <> 0)) (PreH86 : (n = ((@Zlength Z) (original)))) (PreH87 : (((@Zlength Z) (copied)) = n)) (PreH88 : (((@Zlength Z) (sorted)) = n)) (PreH89 : (1 <= n)) (PreH90 : (n <= 2000)) (PreH91 : (1 <= all)) (PreH92 : (all <= 1000000000)) (PreH93 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH94 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH95 : (CopyMaxState original copied n all )) (PreH96 : (LcmPrefixState copied n all all )) (PreH97 : (Permutation copied sorted )) (PreH98 : (Permutation copied sorted )) (PreH99 : (((@Zlength Z) (sorted)) = n)) (PreH100 : (all = mx_2)) (PreH101 : (i >= n)) (PreH102 : (a_2 <> 0)) (PreH103 : (n = ((@Zlength Z) (original)))) (PreH104 : (((@Zlength Z) (copied)) = n)) (PreH105 : (1 <= n)) (PreH106 : (n <= 2000)) (PreH107 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH108 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH109 : (1 <= mx_2)) (PreH110 : (mx_2 <= 1000000000)) (PreH111 : (0 <= i)) (PreH112 : (i <= n)) (PreH113 : (1 <= all)) (PreH114 : (all <= (mx_2 + 1 ))) (PreH115 : (CopyMaxState original copied n mx_2 )) (PreH116 : (LcmPrefixState copied i mx_2 all )) (PreH117 : (finished_i >= n)) (PreH118 : (a <> 0)) (PreH119 : (n = ((@Zlength Z) (original)))) (PreH120 : (1 <= n)) (PreH121 : (n <= 2000)) (PreH122 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH123 : (0 <= finished_i)) (PreH124 : (finished_i <= n)) (PreH125 : (0 <= mx)) (PreH126 : (mx <= 1000000000)) (PreH127 : (CopyMaxState original copied finished_i mx )) (PreH128 : (retval <> 0)) (PreH129 : (original = input_values)) (PreH130 : (n = ((@Zlength Z) (original)))) (PreH131 : (1 <= n)) (PreH132 : (n <= 2000)) (PreH133 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  (IntArray.full a_5 n sorted )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a_5)
  **  ((( &( "mx" ) )) # Int  |-> mx_5)
  **  ((( &( "all" ) )) # Int64  |-> all_4)
  **  ((( &( "q" ) )) # Int  |-> q_3)
  **  ((( &( "z" ) )) # Int  |-> z_2)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "ans" ) )) # Int  |-> ans_3)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "present" ) )) # Int  |-> present)
  **  ((( &( "count" ) )) # Int  |-> (count + 1 ))
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  (IntArray.full input n original )
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) )
&&
(FnPtrSpec.cmp_int.default))
|--
  “ ((Znth i_2 sorted 0) <= d) ”
) \/
(
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z) (a_5: Z) (mx_5: Z) (all_4: Z) (q_3: Z) (z_2: Z) (d: Z) (ans_3: Z) (i_2: Z) (present: Z) (count: Z) (l: Z)  (PreH1 : (l <= INT64_MAX)) (PreH2 : (all_4 <= INT64_MAX)) (PreH3 : (l >= INT64_MIN)) (PreH4 : (all_4 >= INT64_MIN)) (PreH5 : ((count + 1 ) <= INT_MAX)) (PreH6 : (present <= INT_MAX)) (PreH7 : (i_2 <= INT_MAX)) (PreH8 : (ans_3 <= INT_MAX)) (PreH9 : (d <= INT_MAX)) (PreH10 : (z_2 <= INT_MAX)) (PreH11 : (q_3 <= INT_MAX)) (PreH12 : (mx_5 <= INT_MAX)) (PreH13 : (n <= INT_MAX)) (PreH14 : ((count + 1 ) >= INT_MIN)) (PreH15 : (present >= INT_MIN)) (PreH16 : (i_2 >= INT_MIN)) (PreH17 : (ans_3 >= INT_MIN)) (PreH18 : (d >= INT_MIN)) (PreH19 : (z_2 >= INT_MIN)) (PreH20 : (q_3 >= INT_MIN)) (PreH21 : (mx_5 >= INT_MIN)) (PreH22 : (n >= INT_MIN)) (PreH23 : ((d % ( (Znth i_2 sorted 0) ) ) = 0)) (PreH24 : ((Znth i_2 sorted 0) <> d)) (PreH25 : (i_2 < n)) (PreH26 : (a_5 <> 0)) (PreH27 : (n = ((@Zlength Z) (original)))) (PreH28 : (((@Zlength Z) (copied)) = n)) (PreH29 : (((@Zlength Z) (sorted)) = n)) (PreH30 : (1 <= n)) (PreH31 : (n <= 2000)) (PreH32 : (1 <= mx_5)) (PreH33 : (mx_5 <= 1000000000)) (PreH34 : (all_4 = mx_5)) (PreH35 : (1 <= q_3)) (PreH36 : (q_3 <= 31623)) (PreH37 : ((q_3 * q_3 ) <= mx_5)) (PreH38 : ((mx_5 % ( q_3 ) ) = 0)) (PreH39 : (0 <= z_2)) (PreH40 : (z_2 < 2)) (PreH41 : (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0))) (PreH42 : (1 <= d)) (PreH43 : (d <= mx_5)) (PreH44 : (0 <= ans_3)) (PreH45 : (ans_3 <= n)) (PreH46 : (0 <= i_2)) (PreH47 : (i_2 <= n)) (PreH48 : (0 <= present)) (PreH49 : (present <= 1)) (PreH50 : (0 <= count)) (PreH51 : (count <= i_2)) (PreH52 : (1 <= l)) (PreH53 : (l <= (d + 1 ))) (PreH54 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH55 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH56 : (CopyMaxState original copied n mx_5 )) (PreH57 : (LcmPrefixState copied n mx_5 all_4 )) (PreH58 : (Permutation copied sorted )) (PreH59 : (DivisorBestState original mx_5 q_3 z_2 ans_3 )) (PreH60 : (DivisorScanState sorted d i_2 present count l )) (PreH61 : (z < 2)) (PreH62 : (a_4 <> 0)) (PreH63 : (n = ((@Zlength Z) (original)))) (PreH64 : (((@Zlength Z) (copied)) = n)) (PreH65 : (((@Zlength Z) (sorted)) = n)) (PreH66 : (1 <= n)) (PreH67 : (n <= 2000)) (PreH68 : (1 <= mx_4)) (PreH69 : (mx_4 <= 1000000000)) (PreH70 : (all_3 = mx_4)) (PreH71 : (1 <= q_2)) (PreH72 : (q_2 <= 31623)) (PreH73 : ((q_2 * q_2 ) <= mx_4)) (PreH74 : ((mx_4 % ( q_2 ) ) = 0)) (PreH75 : (0 <= z)) (PreH76 : (z <= 2)) (PreH77 : (0 <= ans_2)) (PreH78 : (ans_2 <= n)) (PreH79 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH80 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH81 : (CopyMaxState original copied n mx_4 )) (PreH82 : (LcmPrefixState copied n mx_4 all_3 )) (PreH83 : (Permutation copied sorted )) (PreH84 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH85 : ((mx_3 % ( q ) ) = 0)) (PreH86 : ((q * q ) <= mx_3)) (PreH87 : (a_3 <> 0)) (PreH88 : (n = ((@Zlength Z) (original)))) (PreH89 : (((@Zlength Z) (copied)) = n)) (PreH90 : (((@Zlength Z) (sorted)) = n)) (PreH91 : (1 <= n)) (PreH92 : (n <= 2000)) (PreH93 : (1 <= mx_3)) (PreH94 : (mx_3 <= 1000000000)) (PreH95 : (all_2 = mx_3)) (PreH96 : (1 <= q)) (PreH97 : (q <= 31624)) (PreH98 : (0 <= ans)) (PreH99 : (ans <= n)) (PreH100 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH101 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH102 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH103 : (CopyMaxState original copied n mx_3 )) (PreH104 : (LcmPrefixState copied n mx_3 all_2 )) (PreH105 : (Permutation copied sorted )) (PreH106 : (DivisorBestState original mx_3 q 0 ans )) (PreH107 : (a_2 <> 0)) (PreH108 : (n = ((@Zlength Z) (original)))) (PreH109 : (((@Zlength Z) (copied)) = n)) (PreH110 : (((@Zlength Z) (sorted)) = n)) (PreH111 : (1 <= n)) (PreH112 : (n <= 2000)) (PreH113 : (1 <= all)) (PreH114 : (all <= 1000000000)) (PreH115 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH116 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH117 : (CopyMaxState original copied n all )) (PreH118 : (LcmPrefixState copied n all all )) (PreH119 : (Permutation copied sorted )) (PreH120 : (Permutation copied sorted )) (PreH121 : (((@Zlength Z) (sorted)) = n)) (PreH122 : (all = mx_2)) (PreH123 : (i >= n)) (PreH124 : (a_2 <> 0)) (PreH125 : (n = ((@Zlength Z) (original)))) (PreH126 : (((@Zlength Z) (copied)) = n)) (PreH127 : (1 <= n)) (PreH128 : (n <= 2000)) (PreH129 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH130 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH131 : (1 <= mx_2)) (PreH132 : (mx_2 <= 1000000000)) (PreH133 : (0 <= i)) (PreH134 : (i <= n)) (PreH135 : (1 <= all)) (PreH136 : (all <= (mx_2 + 1 ))) (PreH137 : (CopyMaxState original copied n mx_2 )) (PreH138 : (LcmPrefixState copied i mx_2 all )) (PreH139 : (finished_i >= n)) (PreH140 : (a <> 0)) (PreH141 : (n = ((@Zlength Z) (original)))) (PreH142 : (1 <= n)) (PreH143 : (n <= 2000)) (PreH144 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH145 : (0 <= finished_i)) (PreH146 : (finished_i <= n)) (PreH147 : (0 <= mx)) (PreH148 : (mx <= 1000000000)) (PreH149 : (CopyMaxState original copied finished_i mx )) (PreH150 : (retval <> 0)) (PreH151 : (original = input_values)) (PreH152 : (n = ((@Zlength Z) (original)))) (PreH153 : (1 <= n)) (PreH154 : (n <= 2000)) (PreH155 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  (IntArray.full a_5 n sorted )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a_5)
  **  ((( &( "mx" ) )) # Int  |-> mx_5)
  **  ((( &( "all" ) )) # Int64  |-> all_4)
  **  ((( &( "q" ) )) # Int  |-> q_3)
  **  ((( &( "z" ) )) # Int  |-> z_2)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "ans" ) )) # Int  |-> ans_3)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "present" ) )) # Int  |-> present)
  **  ((( &( "count" ) )) # Int  |-> (count + 1 ))
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  (IntArray.full input n original )
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) )
&&
(FnPtrSpec.cmp_int.default))
|--
  “ ((Znth i_2 sorted 0) <= d) ”
).

Definition solver_partial_solve_wit_18_pure_split_goal_1 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z) (a_5: Z) (mx_5: Z) (all_4: Z) (q_3: Z) (z_2: Z) (d: Z) (ans_3: Z) (i_2: Z) (present: Z) (count: Z) (l: Z)  (PreH1 : (l <= INT64_MAX)) (PreH2 : (all_4 <= INT64_MAX)) (PreH3 : (l >= INT64_MIN)) (PreH4 : (all_4 >= INT64_MIN)) (PreH5 : ((count + 1 ) <= INT_MAX)) (PreH6 : (present <= INT_MAX)) (PreH7 : (i_2 <= INT_MAX)) (PreH8 : (ans_3 <= INT_MAX)) (PreH9 : (d <= INT_MAX)) (PreH10 : (z_2 <= INT_MAX)) (PreH11 : (q_3 <= INT_MAX)) (PreH12 : (mx_5 <= INT_MAX)) (PreH13 : (n <= INT_MAX)) (PreH14 : ((count + 1 ) >= INT_MIN)) (PreH15 : (present >= INT_MIN)) (PreH16 : (i_2 >= INT_MIN)) (PreH17 : (ans_3 >= INT_MIN)) (PreH18 : (d >= INT_MIN)) (PreH19 : (z_2 >= INT_MIN)) (PreH20 : (q_3 >= INT_MIN)) (PreH21 : (mx_5 >= INT_MIN)) (PreH22 : (n >= INT_MIN)) (PreH23 : ((d % ( (Znth i_2 sorted 0) ) ) = 0)) (PreH24 : ((Znth i_2 sorted 0) <> d)) (PreH25 : (i_2 < n)) (PreH26 : (a_5 <> 0)) (PreH27 : (n = ((@Zlength Z) (original)))) (PreH28 : (((@Zlength Z) (copied)) = n)) (PreH29 : (((@Zlength Z) (sorted)) = n)) (PreH30 : (1 <= n)) (PreH31 : (n <= 2000)) (PreH32 : (1 <= mx_5)) (PreH33 : (mx_5 <= 1000000000)) (PreH34 : (all_4 = mx_5)) (PreH35 : (1 <= q_3)) (PreH36 : (q_3 <= 31623)) (PreH37 : ((q_3 * q_3 ) <= mx_5)) (PreH38 : ((mx_5 % ( q_3 ) ) = 0)) (PreH39 : (0 <= z_2)) (PreH40 : (z_2 < 2)) (PreH41 : (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0))) (PreH42 : (1 <= d)) (PreH43 : (d <= mx_5)) (PreH44 : (0 <= ans_3)) (PreH45 : (ans_3 <= n)) (PreH46 : (0 <= i_2)) (PreH47 : (i_2 <= n)) (PreH48 : (0 <= present)) (PreH49 : (present <= 1)) (PreH50 : (0 <= count)) (PreH51 : (count <= i_2)) (PreH52 : (1 <= l)) (PreH53 : (l <= (d + 1 ))) (PreH54 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH55 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH56 : (CopyMaxState original copied n mx_5 )) (PreH57 : (LcmPrefixState copied n mx_5 all_4 )) (PreH58 : (Permutation copied sorted )) (PreH59 : (DivisorBestState original mx_5 q_3 z_2 ans_3 )) (PreH60 : (DivisorScanState sorted d i_2 present count l )) (PreH61 : (z < 2)) (PreH62 : (a_4 <> 0)) (PreH63 : (n = ((@Zlength Z) (original)))) (PreH64 : (((@Zlength Z) (copied)) = n)) (PreH65 : (((@Zlength Z) (sorted)) = n)) (PreH66 : (1 <= n)) (PreH67 : (n <= 2000)) (PreH68 : (1 <= mx_4)) (PreH69 : (mx_4 <= 1000000000)) (PreH70 : (all_3 = mx_4)) (PreH71 : (1 <= q_2)) (PreH72 : (q_2 <= 31623)) (PreH73 : ((q_2 * q_2 ) <= mx_4)) (PreH74 : ((mx_4 % ( q_2 ) ) = 0)) (PreH75 : (0 <= z)) (PreH76 : (z <= 2)) (PreH77 : (0 <= ans_2)) (PreH78 : (ans_2 <= n)) (PreH79 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH80 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH81 : (CopyMaxState original copied n mx_4 )) (PreH82 : (LcmPrefixState copied n mx_4 all_3 )) (PreH83 : (Permutation copied sorted )) (PreH84 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH85 : ((mx_3 % ( q ) ) = 0)) (PreH86 : ((q * q ) <= mx_3)) (PreH87 : (a_3 <> 0)) (PreH88 : (n = ((@Zlength Z) (original)))) (PreH89 : (((@Zlength Z) (copied)) = n)) (PreH90 : (((@Zlength Z) (sorted)) = n)) (PreH91 : (1 <= n)) (PreH92 : (n <= 2000)) (PreH93 : (1 <= mx_3)) (PreH94 : (mx_3 <= 1000000000)) (PreH95 : (all_2 = mx_3)) (PreH96 : (1 <= q)) (PreH97 : (q <= 31624)) (PreH98 : (0 <= ans)) (PreH99 : (ans <= n)) (PreH100 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH101 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH102 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH103 : (CopyMaxState original copied n mx_3 )) (PreH104 : (LcmPrefixState copied n mx_3 all_2 )) (PreH105 : (Permutation copied sorted )) (PreH106 : (DivisorBestState original mx_3 q 0 ans )) (PreH107 : (a_2 <> 0)) (PreH108 : (n = ((@Zlength Z) (original)))) (PreH109 : (((@Zlength Z) (copied)) = n)) (PreH110 : (((@Zlength Z) (sorted)) = n)) (PreH111 : (1 <= n)) (PreH112 : (n <= 2000)) (PreH113 : (1 <= all)) (PreH114 : (all <= 1000000000)) (PreH115 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH116 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH117 : (CopyMaxState original copied n all )) (PreH118 : (LcmPrefixState copied n all all )) (PreH119 : (Permutation copied sorted )) (PreH120 : (Permutation copied sorted )) (PreH121 : (((@Zlength Z) (sorted)) = n)) (PreH122 : (all = mx_2)) (PreH123 : (i >= n)) (PreH124 : (a_2 <> 0)) (PreH125 : (n = ((@Zlength Z) (original)))) (PreH126 : (((@Zlength Z) (copied)) = n)) (PreH127 : (1 <= n)) (PreH128 : (n <= 2000)) (PreH129 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH130 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH131 : (1 <= mx_2)) (PreH132 : (mx_2 <= 1000000000)) (PreH133 : (0 <= i)) (PreH134 : (i <= n)) (PreH135 : (1 <= all)) (PreH136 : (all <= (mx_2 + 1 ))) (PreH137 : (CopyMaxState original copied n mx_2 )) (PreH138 : (LcmPrefixState copied i mx_2 all )) (PreH139 : (finished_i >= n)) (PreH140 : (a <> 0)) (PreH141 : (n = ((@Zlength Z) (original)))) (PreH142 : (1 <= n)) (PreH143 : (n <= 2000)) (PreH144 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH145 : (0 <= finished_i)) (PreH146 : (finished_i <= n)) (PreH147 : (0 <= mx)) (PreH148 : (mx <= 1000000000)) (PreH149 : (CopyMaxState original copied finished_i mx )) (PreH150 : (retval <> 0)) (PreH151 : (original = input_values)) (PreH152 : (n = ((@Zlength Z) (original)))) (PreH153 : (1 <= n)) (PreH154 : (n <= 2000)) (PreH155 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  (IntArray.full a_5 n sorted )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a_5)
  **  ((( &( "mx" ) )) # Int  |-> mx_5)
  **  ((( &( "all" ) )) # Int64  |-> all_4)
  **  ((( &( "q" ) )) # Int  |-> q_3)
  **  ((( &( "z" ) )) # Int  |-> z_2)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "ans" ) )) # Int  |-> ans_3)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "present" ) )) # Int  |-> present)
  **  ((( &( "count" ) )) # Int  |-> (count + 1 ))
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  (IntArray.full input n original )
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) )
&&
(FnPtrSpec.cmp_int.default))
|--
  “ ((Znth i_2 sorted 0) <= d) ”
.

Definition solver_partial_solve_wit_18_aux :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z) (a_4: Z) (mx_4: Z) (all_3: Z) (q_2: Z) (z: Z) (ans_2: Z) (a_5: Z) (mx_5: Z) (all_4: Z) (q_3: Z) (z_2: Z) (d: Z) (ans_3: Z) (i_2: Z) (present: Z) (count: Z) (l: Z)  (PreH1 : ((d % ( (Znth i_2 sorted 0) ) ) = 0)) (PreH2 : ((Znth i_2 sorted 0) <> d)) (PreH3 : (i_2 < n)) (PreH4 : (a_5 <> 0)) (PreH5 : (n = ((@Zlength Z) (original)))) (PreH6 : (((@Zlength Z) (copied)) = n)) (PreH7 : (((@Zlength Z) (sorted)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : (1 <= mx_5)) (PreH11 : (mx_5 <= 1000000000)) (PreH12 : (all_4 = mx_5)) (PreH13 : (1 <= q_3)) (PreH14 : (q_3 <= 31623)) (PreH15 : ((q_3 * q_3 ) <= mx_5)) (PreH16 : ((mx_5 % ( q_3 ) ) = 0)) (PreH17 : (0 <= z_2)) (PreH18 : (z_2 < 2)) (PreH19 : (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0))) (PreH20 : (1 <= d)) (PreH21 : (d <= mx_5)) (PreH22 : (0 <= ans_3)) (PreH23 : (ans_3 <= n)) (PreH24 : (0 <= i_2)) (PreH25 : (i_2 <= n)) (PreH26 : (0 <= present)) (PreH27 : (present <= 1)) (PreH28 : (0 <= count)) (PreH29 : (count <= i_2)) (PreH30 : (1 <= l)) (PreH31 : (l <= (d + 1 ))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH33 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH34 : (CopyMaxState original copied n mx_5 )) (PreH35 : (LcmPrefixState copied n mx_5 all_4 )) (PreH36 : (Permutation copied sorted )) (PreH37 : (DivisorBestState original mx_5 q_3 z_2 ans_3 )) (PreH38 : (DivisorScanState sorted d i_2 present count l )) (PreH39 : (z < 2)) (PreH40 : (a_4 <> 0)) (PreH41 : (n = ((@Zlength Z) (original)))) (PreH42 : (((@Zlength Z) (copied)) = n)) (PreH43 : (((@Zlength Z) (sorted)) = n)) (PreH44 : (1 <= n)) (PreH45 : (n <= 2000)) (PreH46 : (1 <= mx_4)) (PreH47 : (mx_4 <= 1000000000)) (PreH48 : (all_3 = mx_4)) (PreH49 : (1 <= q_2)) (PreH50 : (q_2 <= 31623)) (PreH51 : ((q_2 * q_2 ) <= mx_4)) (PreH52 : ((mx_4 % ( q_2 ) ) = 0)) (PreH53 : (0 <= z)) (PreH54 : (z <= 2)) (PreH55 : (0 <= ans_2)) (PreH56 : (ans_2 <= n)) (PreH57 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH58 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH59 : (CopyMaxState original copied n mx_4 )) (PreH60 : (LcmPrefixState copied n mx_4 all_3 )) (PreH61 : (Permutation copied sorted )) (PreH62 : (DivisorBestState original mx_4 q_2 z ans_2 )) (PreH63 : ((mx_3 % ( q ) ) = 0)) (PreH64 : ((q * q ) <= mx_3)) (PreH65 : (a_3 <> 0)) (PreH66 : (n = ((@Zlength Z) (original)))) (PreH67 : (((@Zlength Z) (copied)) = n)) (PreH68 : (((@Zlength Z) (sorted)) = n)) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : (1 <= mx_3)) (PreH72 : (mx_3 <= 1000000000)) (PreH73 : (all_2 = mx_3)) (PreH74 : (1 <= q)) (PreH75 : (q <= 31624)) (PreH76 : (0 <= ans)) (PreH77 : (ans <= n)) (PreH78 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH79 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH80 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH81 : (CopyMaxState original copied n mx_3 )) (PreH82 : (LcmPrefixState copied n mx_3 all_2 )) (PreH83 : (Permutation copied sorted )) (PreH84 : (DivisorBestState original mx_3 q 0 ans )) (PreH85 : (a_2 <> 0)) (PreH86 : (n = ((@Zlength Z) (original)))) (PreH87 : (((@Zlength Z) (copied)) = n)) (PreH88 : (((@Zlength Z) (sorted)) = n)) (PreH89 : (1 <= n)) (PreH90 : (n <= 2000)) (PreH91 : (1 <= all)) (PreH92 : (all <= 1000000000)) (PreH93 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH94 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH95 : (CopyMaxState original copied n all )) (PreH96 : (LcmPrefixState copied n all all )) (PreH97 : (Permutation copied sorted )) (PreH98 : (Permutation copied sorted )) (PreH99 : (((@Zlength Z) (sorted)) = n)) (PreH100 : (all = mx_2)) (PreH101 : (i >= n)) (PreH102 : (a_2 <> 0)) (PreH103 : (n = ((@Zlength Z) (original)))) (PreH104 : (((@Zlength Z) (copied)) = n)) (PreH105 : (1 <= n)) (PreH106 : (n <= 2000)) (PreH107 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH108 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH109 : (1 <= mx_2)) (PreH110 : (mx_2 <= 1000000000)) (PreH111 : (0 <= i)) (PreH112 : (i <= n)) (PreH113 : (1 <= all)) (PreH114 : (all <= (mx_2 + 1 ))) (PreH115 : (CopyMaxState original copied n mx_2 )) (PreH116 : (LcmPrefixState copied i mx_2 all )) (PreH117 : (finished_i >= n)) (PreH118 : (a <> 0)) (PreH119 : (n = ((@Zlength Z) (original)))) (PreH120 : (1 <= n)) (PreH121 : (n <= 2000)) (PreH122 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH123 : (0 <= finished_i)) (PreH124 : (finished_i <= n)) (PreH125 : (0 <= mx)) (PreH126 : (mx <= 1000000000)) (PreH127 : (CopyMaxState original copied finished_i mx )) (PreH128 : (retval <> 0)) (PreH129 : (original = input_values)) (PreH130 : (n = ((@Zlength Z) (original)))) (PreH131 : (1 <= n)) (PreH132 : (n <= 2000)) (PreH133 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  (IntArray.full a_5 n sorted )
  **  (IntArray.full input n original )
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) )
&&
(FnPtrSpec.cmp_int.default))
|--
(  “ (1 <= d) ”
  &&  “ (d <= 1000000000) ”
  &&  “ (1 <= l) ”
  &&  “ (l <= (d + 1 )) ”
  &&  “ (1 <= (Znth i_2 sorted 0)) ”
  &&  “ ((Znth i_2 sorted 0) <= d) ”
  &&  “ ((d % ( (Znth i_2 sorted 0) ) ) = 0) ”
  &&  “ ((Znth i_2 sorted 0) <> d) ”
  &&  “ (i_2 < n) ”
  &&  “ (a_5 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= mx_5) ”
  &&  “ (mx_5 <= 1000000000) ”
  &&  “ (all_4 = mx_5) ”
  &&  “ (1 <= q_3) ”
  &&  “ (q_3 <= 31623) ”
  &&  “ ((q_3 * q_3 ) <= mx_5) ”
  &&  “ ((mx_5 % ( q_3 ) ) = 0) ”
  &&  “ (0 <= z_2) ”
  &&  “ (z_2 < 2) ”
  &&  “ (d = (Znth z_2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) 0)) ”
  &&  “ (1 <= d) ”
  &&  “ (d <= mx_5) ”
  &&  “ (0 <= ans_3) ”
  &&  “ (ans_3 <= n) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 <= n) ”
  &&  “ (0 <= present) ”
  &&  “ (present <= 1) ”
  &&  “ (0 <= count) ”
  &&  “ (count <= i_2) ”
  &&  “ (1 <= l) ”
  &&  “ (l <= (d + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n mx_5 ) ”
  &&  “ (LcmPrefixState copied n mx_5 all_4 ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (DivisorBestState original mx_5 q_3 z_2 ans_3 ) ”
  &&  “ (DivisorScanState sorted d i_2 present count l ) ”
  &&  “ (z < 2) ”
  &&  “ (a_4 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= mx_4) ”
  &&  “ (mx_4 <= 1000000000) ”
  &&  “ (all_3 = mx_4) ”
  &&  “ (1 <= q_2) ”
  &&  “ (q_2 <= 31623) ”
  &&  “ ((q_2 * q_2 ) <= mx_4) ”
  &&  “ ((mx_4 % ( q_2 ) ) = 0) ”
  &&  “ (0 <= z) ”
  &&  “ (z <= 2) ”
  &&  “ (0 <= ans_2) ”
  &&  “ (ans_2 <= n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n mx_4 ) ”
  &&  “ (LcmPrefixState copied n mx_4 all_3 ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (DivisorBestState original mx_4 q_2 z ans_2 ) ”
  &&  “ ((mx_3 % ( q ) ) = 0) ”
  &&  “ ((q * q ) <= mx_3) ”
  &&  “ (a_3 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= mx_3) ”
  &&  “ (mx_3 <= 1000000000) ”
  &&  “ (all_2 = mx_3) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 31624) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= n) ”
  &&  “ (((q - 1 ) * (q - 1 ) ) <= mx_3) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n mx_3 ) ”
  &&  “ (LcmPrefixState copied n mx_3 all_2 ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (DivisorBestState original mx_3 q 0 ans ) ”
  &&  “ (a_2 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= all) ”
  &&  “ (all <= 1000000000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n all ) ”
  &&  “ (LcmPrefixState copied n all all ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (all = mx_2) ”
  &&  “ (i >= n) ”
  &&  “ (a_2 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000))) ”
  &&  “ (1 <= mx_2) ”
  &&  “ (mx_2 <= 1000000000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= all) ”
  &&  “ (all <= (mx_2 + 1 )) ”
  &&  “ (CopyMaxState original copied n mx_2 ) ”
  &&  “ (LcmPrefixState copied i mx_2 all ) ”
  &&  “ (finished_i >= n) ”
  &&  “ (a <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ (0 <= finished_i) ”
  &&  “ (finished_i <= n) ”
  &&  “ (0 <= mx) ”
  &&  “ (mx <= 1000000000) ”
  &&  “ (CopyMaxState original copied finished_i mx ) ”
  &&  “ (retval <> 0) ”
  &&  “ (original = input_values) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  (IntArray.full a_5 n sorted )
  **  (IntArray.full input n original )
  **  (IntArray.full ( &( "ds" ) ) 2 ((@cons Z) (q_3) (((@cons Z) ((mx_5 ÷ q_3 )) ((@nil Z))))) )
&&
(FnPtrSpec.cmp_int.default))
.

Definition solver_partial_solve_wit_18 := solver_partial_solve_wit_18_pure -> solver_partial_solve_wit_18_aux.

Definition solver_partial_solve_wit_19 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (original: (@list Z)) (copied: (@list Z)) (finished_i: Z) (sorted: (@list Z)) (retval: Z) (a: Z) (mx: Z) (a_2: Z) (mx_2: Z) (i: Z) (all: Z) (a_3: Z) (mx_3: Z) (all_2: Z) (q: Z) (ans: Z)  (PreH1 : (a_3 <> 0)) (PreH2 : (n = ((@Zlength Z) (original)))) (PreH3 : (((@Zlength Z) (sorted)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= all_2)) (PreH7 : (all_2 <= 1000000000)) (PreH8 : (all_2 = all_2)) (PreH9 : (0 <= ans)) (PreH10 : (ans <= n)) (PreH11 : (Spec original ans )) (PreH12 : ((q * q ) > mx_3)) (PreH13 : (a_3 <> 0)) (PreH14 : (n = ((@Zlength Z) (original)))) (PreH15 : (((@Zlength Z) (copied)) = n)) (PreH16 : (((@Zlength Z) (sorted)) = n)) (PreH17 : (1 <= n)) (PreH18 : (n <= 2000)) (PreH19 : (1 <= mx_3)) (PreH20 : (mx_3 <= 1000000000)) (PreH21 : (all_2 = mx_3)) (PreH22 : (1 <= q)) (PreH23 : (q <= 31624)) (PreH24 : (0 <= ans)) (PreH25 : (ans <= n)) (PreH26 : (((q - 1 ) * (q - 1 ) ) <= mx_3)) (PreH27 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH28 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH29 : (CopyMaxState original copied n mx_3 )) (PreH30 : (LcmPrefixState copied n mx_3 all_2 )) (PreH31 : (Permutation copied sorted )) (PreH32 : (DivisorBestState original mx_3 q 0 ans )) (PreH33 : (a_2 <> 0)) (PreH34 : (n = ((@Zlength Z) (original)))) (PreH35 : (((@Zlength Z) (copied)) = n)) (PreH36 : (((@Zlength Z) (sorted)) = n)) (PreH37 : (1 <= n)) (PreH38 : (n <= 2000)) (PreH39 : (1 <= all)) (PreH40 : (all <= 1000000000)) (PreH41 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH42 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH43 : (CopyMaxState original copied n all )) (PreH44 : (LcmPrefixState copied n all all )) (PreH45 : (Permutation copied sorted )) (PreH46 : (Permutation copied sorted )) (PreH47 : (((@Zlength Z) (sorted)) = n)) (PreH48 : (all = mx_2)) (PreH49 : (i >= n)) (PreH50 : (a_2 <> 0)) (PreH51 : (n = ((@Zlength Z) (original)))) (PreH52 : (((@Zlength Z) (copied)) = n)) (PreH53 : (1 <= n)) (PreH54 : (n <= 2000)) (PreH55 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH56 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000)))) (PreH57 : (1 <= mx_2)) (PreH58 : (mx_2 <= 1000000000)) (PreH59 : (0 <= i)) (PreH60 : (i <= n)) (PreH61 : (1 <= all)) (PreH62 : (all <= (mx_2 + 1 ))) (PreH63 : (CopyMaxState original copied n mx_2 )) (PreH64 : (LcmPrefixState copied i mx_2 all )) (PreH65 : (finished_i >= n)) (PreH66 : (a <> 0)) (PreH67 : (n = ((@Zlength Z) (original)))) (PreH68 : (1 <= n)) (PreH69 : (n <= 2000)) (PreH70 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))) (PreH71 : (0 <= finished_i)) (PreH72 : (finished_i <= n)) (PreH73 : (0 <= mx)) (PreH74 : (mx <= 1000000000)) (PreH75 : (CopyMaxState original copied finished_i mx )) (PreH76 : (retval <> 0)) (PreH77 : (original = input_values)) (PreH78 : (n = ((@Zlength Z) (original)))) (PreH79 : (1 <= n)) (PreH80 : (n <= 2000)) (PreH81 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000)))),
(  (IntArray.full input n original )
  **  (IntArray.full a_3 n sorted )
&&
(FnPtrSpec.cmp_int.default))
|--
(  “ (a_3 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= all_2) ”
  &&  “ (all_2 <= 1000000000) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= n) ”
  &&  “ (Spec original ans ) ”
  &&  “ ((q * q ) > mx_3) ”
  &&  “ (a_3 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= mx_3) ”
  &&  “ (mx_3 <= 1000000000) ”
  &&  “ (all_2 = mx_3) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 31624) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= n) ”
  &&  “ (((q - 1 ) * (q - 1 ) ) <= mx_3) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n mx_3 ) ”
  &&  “ (LcmPrefixState copied n mx_3 all_2 ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (DivisorBestState original mx_3 q 0 ans ) ”
  &&  “ (a_2 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (1 <= all) ”
  &&  “ (all <= 1000000000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (CopyMaxState original copied n all ) ”
  &&  “ (LcmPrefixState copied n all all ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (Permutation copied sorted ) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (all = mx_2) ”
  &&  “ (i >= n) ”
  &&  “ (a_2 <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (((@Zlength Z) (copied)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k copied 0)) /\ ((Znth k copied 0) <= 1000000000))) ”
  &&  “ (1 <= mx_2) ”
  &&  “ (mx_2 <= 1000000000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= all) ”
  &&  “ (all <= (mx_2 + 1 )) ”
  &&  “ (CopyMaxState original copied n mx_2 ) ”
  &&  “ (LcmPrefixState copied i mx_2 all ) ”
  &&  “ (finished_i >= n) ”
  &&  “ (a <> 0) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  “ (0 <= finished_i) ”
  &&  “ (finished_i <= n) ”
  &&  “ (0 <= mx) ”
  &&  “ (mx <= 1000000000) ”
  &&  “ (CopyMaxState original copied finished_i mx ) ”
  &&  “ (retval <> 0) ”
  &&  “ (original = input_values) ”
  &&  “ (n = ((@Zlength Z) (original))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k original 0)) /\ ((Znth k original 0) <= 1000000000))) ”
  &&  (IntArray.full a_3 ((@Zlength Z) (input_values)) sorted )
  **  (IntArray.full input n original )
&&
(FnPtrSpec.cmp_int.default))
.

Definition solver_which_implies_wit_1 :=
forall (n: Z) (copied: (@list Z)) (finished_i: Z) (a: Z)  (PreH1 : (finished_i = n)) (PreH2 : (((@Zlength Z) (copied)) = finished_i)),
  (IntArray.seg a 0 finished_i copied )
|--
  (IntArray.full a n copied )
.

Module Type VC_Correct.


Axiom proof_of_gcdll_safety_wit_1 : gcdll_safety_wit_1.
Axiom proof_of_gcdll_entail_wit_1 : gcdll_entail_wit_1.
Axiom proof_of_gcdll_entail_wit_2 : gcdll_entail_wit_2.
Axiom proof_of_gcdll_return_wit_1 : gcdll_return_wit_1.
Axiom proof_of_lcm_cap_safety_wit_1 : lcm_cap_safety_wit_1.
Axiom proof_of_lcm_cap_safety_wit_2 : lcm_cap_safety_wit_2.
Axiom proof_of_lcm_cap_safety_wit_3 : lcm_cap_safety_wit_3.
Axiom proof_of_lcm_cap_safety_wit_4 : lcm_cap_safety_wit_4.
Axiom proof_of_lcm_cap_safety_wit_5 : lcm_cap_safety_wit_5.
Axiom proof_of_lcm_cap_safety_wit_6 : lcm_cap_safety_wit_6.
Axiom proof_of_lcm_cap_safety_wit_7 : lcm_cap_safety_wit_7.
Axiom proof_of_lcm_cap_safety_wit_8 : lcm_cap_safety_wit_8.
Axiom proof_of_lcm_cap_entail_wit_1 : lcm_cap_entail_wit_1.
Axiom proof_of_lcm_cap_return_wit_1 : lcm_cap_return_wit_1.
Axiom proof_of_lcm_cap_return_wit_2 : lcm_cap_return_wit_2.
Axiom proof_of_lcm_cap_return_wit_3 : lcm_cap_return_wit_3.
Axiom proof_of_lcm_cap_partial_solve_wit_1 : lcm_cap_partial_solve_wit_1.
Axiom proof_of_cmp_int_safety_wit_1 : cmp_int_safety_wit_1.
Axiom proof_of_cmp_int_safety_wit_2 : cmp_int_safety_wit_2.
Axiom proof_of_cmp_int_safety_wit_3 : cmp_int_safety_wit_3.
Axiom proof_of_cmp_int_safety_wit_4 : cmp_int_safety_wit_4.
Axiom proof_of_cmp_int_return_wit_1 : cmp_int_return_wit_1.
Axiom proof_of_cmp_int_return_wit_2 : cmp_int_return_wit_2.
Axiom proof_of_cmp_int_return_wit_3 : cmp_int_return_wit_3.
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
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_entail_wit_3_1 : solver_entail_wit_3_1.
Axiom proof_of_solver_entail_wit_3_2 : solver_entail_wit_3_2.
Axiom proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Axiom proof_of_solver_entail_wit_5 : solver_entail_wit_5.
Axiom proof_of_solver_entail_wit_6 : solver_entail_wit_6.
Axiom proof_of_solver_entail_wit_7 : solver_entail_wit_7.
Axiom proof_of_solver_entail_wit_8 : solver_entail_wit_8.
Axiom proof_of_solver_entail_wit_9 : solver_entail_wit_9.
Axiom proof_of_solver_entail_wit_10 : solver_entail_wit_10.
Axiom proof_of_solver_entail_wit_11_1 : solver_entail_wit_11_1.
Axiom proof_of_solver_entail_wit_11_2 : solver_entail_wit_11_2.
Axiom proof_of_solver_entail_wit_11_3 : solver_entail_wit_11_3.
Axiom proof_of_solver_entail_wit_11_4 : solver_entail_wit_11_4.
Axiom proof_of_solver_entail_wit_12_1 : solver_entail_wit_12_1.
Axiom proof_of_solver_entail_wit_12_2 : solver_entail_wit_12_2.
Axiom proof_of_solver_entail_wit_12_3 : solver_entail_wit_12_3.
Axiom proof_of_solver_entail_wit_12_4 : solver_entail_wit_12_4.
Axiom proof_of_solver_entail_wit_13 : solver_entail_wit_13.
Axiom proof_of_solver_entail_wit_14_1 : solver_entail_wit_14_1.
Axiom proof_of_solver_entail_wit_14_2 : solver_entail_wit_14_2.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_return_wit_2 : solver_return_wit_2.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.
Axiom proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3.
Axiom proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4.
Axiom proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5.
Axiom proof_of_solver_partial_solve_wit_6_pure : solver_partial_solve_wit_6_pure.
Axiom proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6.
Axiom proof_of_solver_partial_solve_wit_7 : solver_partial_solve_wit_7.
Axiom proof_of_solver_partial_solve_wit_8_pure : solver_partial_solve_wit_8_pure.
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
Axiom proof_of_solver_partial_solve_wit_18_pure : solver_partial_solve_wit_18_pure.
Axiom proof_of_solver_partial_solve_wit_18 : solver_partial_solve_wit_18.
Axiom proof_of_solver_partial_solve_wit_19 : solver_partial_solve_wit_19.
Axiom proof_of_solver_which_implies_wit_1 : solver_which_implies_wit_1.

End VC_Correct.
