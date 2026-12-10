From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ * i32; i32;  * i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (values: (@list Z)),
ALL (b_data: (@list Z)),
HoareFun ([ * i32; i32;  * i32; i32; i32], i32)%ctype
  (fun '((_ as a), ((_ as n), ((_ as b), ((_ as m), (_ as k))))) =>
  (“ (1 <= k) ”
  &&  “ (k <= ((@Zlength Z) (b_data))) ”
  &&  “ (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 200000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth i b_data 0)) /\ ((Znth i b_data 0) <= 1000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (m = ((@Zlength Z) (b_data))) ”
  &&  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 ((@repeat_Z Z) (0) (1000001)) )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Z) (0) (1000001)) )))
  (fun '((_ as a), ((_ as n), ((_ as b), ((_ as m), (_ as k))))) retval =>
  (“ (Spec k values b_data retval ) ”
  &&  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 ((@repeat_Z Z) (0) (1000001)) )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Z) (0) (1000001)) )))
  F.
End solver.
Module minimum.
Definition default : naive_C_Rules.Spec ([i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32], i32)%ctype
  (fun '((_ as a), (_ as b)) =>
  (TT && emp ))
  (fun '((_ as a), (_ as b)) retval =>
  (“ (retval = (z_min (a) (b))) ”
  &&  emp))
  F.
End minimum.
End Specs.

Module FnPtrSpec.
Module solver.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End solver.
Module minimum.
Definition default : Assertion :=
  func_ptr_spec ( &( "minimum" ) ) Specs.minimum.default.
End minimum.
End FnPtrSpec.

(*----- Function minimum -----*)

Definition minimum_return_wit_1 :=
(
forall (a: Z) (b: Z)  (PreH1 : (a < b)),
  TT && emp 
|--
  “ (a = (z_min (a) (b))) ”
  &&  emp
) \/
(
forall (a: Z) (b: Z)  (PreH1 : (a < b)),
  TT && emp 
|--
  “ (a = (z_min (a) (b))) ”
  &&  emp
).

Definition minimum_return_wit_1_split_goal_1 :=
forall (a: Z) (b: Z)  (PreH1 : (a < b)),
  (a = (z_min (a) (b)))
.

Definition minimum_return_wit_2 :=
(
forall (a: Z) (b: Z)  (PreH1 : (a >= b)),
  TT && emp 
|--
  “ (b = (z_min (a) (b))) ”
  &&  emp
) \/
(
forall (a: Z) (b: Z)  (PreH1 : (a >= b)),
  TT && emp 
|--
  “ (b = (z_min (a) (b))) ”
  &&  emp
).

Definition minimum_return_wit_2_split_goal_1 :=
forall (a: Z) (b: Z)  (PreH1 : (a >= b)),
  (b = (z_min (a) (b)))
.

(*----- Function solver -----*)

Definition solver_safety_wit_1 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= ((@Zlength Z) (b_data)))) (PreH3 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH4 : (((@Zlength Z) (values)) <= 200000)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000)))) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth i b_data 0)) /\ ((Znth i b_data 0) <= 1000000)))) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : (m = ((@Zlength Z) (b_data)))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 ((@repeat_Z Z) (0) (1000001)) )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Z) (0) (1000001)) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
(
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (i: Z)  (PreH1 : (i < m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Z) (b_data)))) (PreH4 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (m = ((@Zlength Z) (b_data)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (FrequencyTable ((@sublist Z) (0) (i) (b_data)) need_data )),
  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full b m b_data )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full a n values )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Z) (0) (1000001)) )
|--
  “ (((Znth (Znth i b_data 0) need_data 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (Znth i b_data 0) need_data 0) + 1 )) ”
) \/
(
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (i: Z)  (PreH1 : (i < m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Z) (b_data)))) (PreH4 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (m = ((@Zlength Z) (b_data)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (FrequencyTable ((@sublist Z) (0) (i) (b_data)) need_data )),
  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full b m b_data )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full a n values )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Z) (0) (1000001)) )
|--
  “ (((Znth (Znth i b_data 0) need_data 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (Znth i b_data 0) need_data 0) + 1 )) ”
).

Definition solver_safety_wit_2_split_goal_1 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (i: Z)  (PreH1 : (i < m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Z) (b_data)))) (PreH4 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (m = ((@Zlength Z) (b_data)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (FrequencyTable ((@sublist Z) (0) (i) (b_data)) need_data )),
  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full b m b_data )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full a n values )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Z) (0) (1000001)) )
|--
  “ (((Znth (Znth i b_data 0) need_data 0) + 1 ) <= INT_MAX) ”
.

Definition solver_safety_wit_2_split_goal_2 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (i: Z)  (PreH1 : (i < m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Z) (b_data)))) (PreH4 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (m = ((@Zlength Z) (b_data)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (FrequencyTable ((@sublist Z) (0) (i) (b_data)) need_data )),
  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full b m b_data )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full a n values )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Z) (0) (1000001)) )
|--
  “ ((INT_MIN) <= ((Znth (Znth i b_data 0) need_data 0) + 1 )) ”
.

Definition solver_safety_wit_3 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (i: Z)  (PreH1 : (i < m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Z) (b_data)))) (PreH4 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (m = ((@Zlength Z) (b_data)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (FrequencyTable ((@sublist Z) (0) (i) (b_data)) need_data )),
  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full b m b_data )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full a n values )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Z) (0) (1000001)) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_4 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (i: Z)  (PreH1 : (i < m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Z) (b_data)))) (PreH4 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (m = ((@Zlength Z) (b_data)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (FrequencyTable ((@sublist Z) (0) (i) (b_data)) need_data )),
  (IntArray.full ( &( "need" ) ) 1000001 ((@replace_Znth Z) ((Znth i b_data 0)) (((Znth (Znth i b_data 0) need_data 0) + 1 )) (need_data)) )
  **  (IntArray.full b m b_data )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full a n values )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Z) (0) (1000001)) )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_5 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (i: Z)  (PreH1 : (i < m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Z) (b_data)))) (PreH4 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (m = ((@Zlength Z) (b_data)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (FrequencyTable ((@sublist Z) (0) (i) (b_data)) need_data )),
  (IntArray.full ( &( "need" ) ) 1000001 ((@replace_Znth Z) ((Znth i b_data 0)) (((Znth (Znth i b_data 0) need_data 0) + 1 )) (need_data)) )
  **  (IntArray.full b m b_data )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full a n values )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Z) (0) (1000001)) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_6 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (i: Z)  (PreH1 : (i >= m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Z) (b_data)))) (PreH4 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (m = ((@Zlength Z) (b_data)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (FrequencyTable ((@sublist Z) (0) (i) (b_data)) need_data )),
  ((( &( "answer" ) )) # Int  |->_)
  **  ((( &( "matched" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Z) (0) (1000001)) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_7 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (i: Z)  (PreH1 : (i >= m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Z) (b_data)))) (PreH4 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (m = ((@Zlength Z) (b_data)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (FrequencyTable ((@sublist Z) (0) (i) (b_data)) need_data )),
  ((( &( "matched" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Z) (0) (1000001)) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_8 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (i: Z)  (PreH1 : (i >= m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Z) (b_data)))) (PreH4 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (m = ((@Zlength Z) (b_data)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (FrequencyTable ((@sublist Z) (0) (i) (b_data)) need_data )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "answer" ) )) # Int  |-> 0)
  **  ((( &( "matched" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Z) (0) (1000001)) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_9 :=
(
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z)  (PreH1 : (retval = (z_min ((Znth (Znth i values 0) have_data 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH2 : (i < m)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Z) (b_data)))) (PreH5 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH6 : (((@Zlength Z) (values)) <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (m = ((@Zlength Z) (b_data)))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : (0 <= matched)) (PreH14 : (matched <= i)) (PreH15 : (answer = 0)) (PreH16 : (FrequencyTable b_data need_data )) (PreH17 : (FrequencyTable ((@sublist Z) (0) (i) (values)) have_data )) (PreH18 : (TableMatchScore need_data have_data matched )),
  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 have_data )
  **  (IntArray.full a n values )
  **  ((( &( "v" ) )) # Int  |-> (Znth i values 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "matched" ) )) # Int  |-> matched)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full b m b_data )
|--
  “ ((matched - retval ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (matched - retval )) ”
) \/
(
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z)  (PreH1 : (retval = (z_min ((Znth (Znth i values 0) have_data 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH2 : (i < m)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Z) (b_data)))) (PreH5 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH6 : (((@Zlength Z) (values)) <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (m = ((@Zlength Z) (b_data)))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : (0 <= matched)) (PreH14 : (matched <= i)) (PreH15 : (answer = 0)) (PreH16 : (FrequencyTable b_data need_data )) (PreH17 : (FrequencyTable ((@sublist Z) (0) (i) (values)) have_data )) (PreH18 : (TableMatchScore need_data have_data matched )),
  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 have_data )
  **  (IntArray.full a n values )
  **  ((( &( "v" ) )) # Int  |-> (Znth i values 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "matched" ) )) # Int  |-> matched)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full b m b_data )
|--
  “ ((matched - retval ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (matched - retval )) ”
).

Definition solver_safety_wit_9_split_goal_1 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z)  (PreH1 : (retval = (z_min ((Znth (Znth i values 0) have_data 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH2 : (i < m)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Z) (b_data)))) (PreH5 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH6 : (((@Zlength Z) (values)) <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (m = ((@Zlength Z) (b_data)))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : (0 <= matched)) (PreH14 : (matched <= i)) (PreH15 : (answer = 0)) (PreH16 : (FrequencyTable b_data need_data )) (PreH17 : (FrequencyTable ((@sublist Z) (0) (i) (values)) have_data )) (PreH18 : (TableMatchScore need_data have_data matched )),
  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 have_data )
  **  (IntArray.full a n values )
  **  ((( &( "v" ) )) # Int  |-> (Znth i values 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "matched" ) )) # Int  |-> matched)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full b m b_data )
|--
  “ ((matched - retval ) <= INT_MAX) ”
.

Definition solver_safety_wit_9_split_goal_2 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z)  (PreH1 : (retval = (z_min ((Znth (Znth i values 0) have_data 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH2 : (i < m)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Z) (b_data)))) (PreH5 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH6 : (((@Zlength Z) (values)) <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (m = ((@Zlength Z) (b_data)))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : (0 <= matched)) (PreH14 : (matched <= i)) (PreH15 : (answer = 0)) (PreH16 : (FrequencyTable b_data need_data )) (PreH17 : (FrequencyTable ((@sublist Z) (0) (i) (values)) have_data )) (PreH18 : (TableMatchScore need_data have_data matched )),
  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 have_data )
  **  (IntArray.full a n values )
  **  ((( &( "v" ) )) # Int  |-> (Znth i values 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "matched" ) )) # Int  |-> matched)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full b m b_data )
|--
  “ ((INT_MIN) <= (matched - retval )) ”
.

Definition solver_safety_wit_10 :=
(
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z)  (PreH1 : (retval = (z_min ((Znth (Znth i values 0) have_data 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH2 : (i < m)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Z) (b_data)))) (PreH5 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH6 : (((@Zlength Z) (values)) <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (m = ((@Zlength Z) (b_data)))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : (0 <= matched)) (PreH14 : (matched <= i)) (PreH15 : (answer = 0)) (PreH16 : (FrequencyTable b_data need_data )) (PreH17 : (FrequencyTable ((@sublist Z) (0) (i) (values)) have_data )) (PreH18 : (TableMatchScore need_data have_data matched )),
  (IntArray.full ( &( "have" ) ) 1000001 have_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full a n values )
  **  ((( &( "v" ) )) # Int  |-> (Znth i values 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "matched" ) )) # Int  |-> (matched - retval ))
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full b m b_data )
|--
  “ (((Znth (Znth i values 0) have_data 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (Znth i values 0) have_data 0) + 1 )) ”
) \/
(
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z)  (PreH1 : (retval = (z_min ((Znth (Znth i values 0) have_data 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH2 : (i < m)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Z) (b_data)))) (PreH5 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH6 : (((@Zlength Z) (values)) <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (m = ((@Zlength Z) (b_data)))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : (0 <= matched)) (PreH14 : (matched <= i)) (PreH15 : (answer = 0)) (PreH16 : (FrequencyTable b_data need_data )) (PreH17 : (FrequencyTable ((@sublist Z) (0) (i) (values)) have_data )) (PreH18 : (TableMatchScore need_data have_data matched )),
  (IntArray.full ( &( "have" ) ) 1000001 have_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full a n values )
  **  ((( &( "v" ) )) # Int  |-> (Znth i values 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "matched" ) )) # Int  |-> (matched - retval ))
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full b m b_data )
|--
  “ (((Znth (Znth i values 0) have_data 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (Znth i values 0) have_data 0) + 1 )) ”
).

Definition solver_safety_wit_10_split_goal_1 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z)  (PreH1 : (retval = (z_min ((Znth (Znth i values 0) have_data 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH2 : (i < m)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Z) (b_data)))) (PreH5 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH6 : (((@Zlength Z) (values)) <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (m = ((@Zlength Z) (b_data)))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : (0 <= matched)) (PreH14 : (matched <= i)) (PreH15 : (answer = 0)) (PreH16 : (FrequencyTable b_data need_data )) (PreH17 : (FrequencyTable ((@sublist Z) (0) (i) (values)) have_data )) (PreH18 : (TableMatchScore need_data have_data matched )),
  (IntArray.full ( &( "have" ) ) 1000001 have_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full a n values )
  **  ((( &( "v" ) )) # Int  |-> (Znth i values 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "matched" ) )) # Int  |-> (matched - retval ))
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full b m b_data )
|--
  “ (((Znth (Znth i values 0) have_data 0) + 1 ) <= INT_MAX) ”
.

Definition solver_safety_wit_10_split_goal_2 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z)  (PreH1 : (retval = (z_min ((Znth (Znth i values 0) have_data 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH2 : (i < m)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Z) (b_data)))) (PreH5 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH6 : (((@Zlength Z) (values)) <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (m = ((@Zlength Z) (b_data)))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : (0 <= matched)) (PreH14 : (matched <= i)) (PreH15 : (answer = 0)) (PreH16 : (FrequencyTable b_data need_data )) (PreH17 : (FrequencyTable ((@sublist Z) (0) (i) (values)) have_data )) (PreH18 : (TableMatchScore need_data have_data matched )),
  (IntArray.full ( &( "have" ) ) 1000001 have_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full a n values )
  **  ((( &( "v" ) )) # Int  |-> (Znth i values 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "matched" ) )) # Int  |-> (matched - retval ))
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full b m b_data )
|--
  “ ((INT_MIN) <= ((Znth (Znth i values 0) have_data 0) + 1 )) ”
.

Definition solver_safety_wit_11 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z)  (PreH1 : (retval = (z_min ((Znth (Znth i values 0) have_data 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH2 : (i < m)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Z) (b_data)))) (PreH5 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH6 : (((@Zlength Z) (values)) <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (m = ((@Zlength Z) (b_data)))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : (0 <= matched)) (PreH14 : (matched <= i)) (PreH15 : (answer = 0)) (PreH16 : (FrequencyTable b_data need_data )) (PreH17 : (FrequencyTable ((@sublist Z) (0) (i) (values)) have_data )) (PreH18 : (TableMatchScore need_data have_data matched )),
  (IntArray.full ( &( "have" ) ) 1000001 have_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full a n values )
  **  ((( &( "v" ) )) # Int  |-> (Znth i values 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "matched" ) )) # Int  |-> (matched - retval ))
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full b m b_data )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_12 :=
(
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) have_data 0) + 1 )) (have_data)) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH2 : (retval = (z_min ((Znth (Znth i values 0) have_data 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH3 : (i < m)) (PreH4 : (1 <= k)) (PreH5 : (k <= ((@Zlength Z) (b_data)))) (PreH6 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (values)) <= 200000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : (m = ((@Zlength Z) (b_data)))) (PreH12 : (0 <= i)) (PreH13 : (i <= m)) (PreH14 : (0 <= matched)) (PreH15 : (matched <= i)) (PreH16 : (answer = 0)) (PreH17 : (FrequencyTable b_data need_data )) (PreH18 : (FrequencyTable ((@sublist Z) (0) (i) (values)) have_data )) (PreH19 : (TableMatchScore need_data have_data matched )),
  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) have_data 0) + 1 )) (have_data)) )
  **  (IntArray.full a n values )
  **  ((( &( "v" ) )) # Int  |-> (Znth i values 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "matched" ) )) # Int  |-> (matched - retval ))
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full b m b_data )
|--
  “ (((matched - retval ) + retval_2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((matched - retval ) + retval_2 )) ”
) \/
(
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) have_data 0) + 1 )) (have_data)) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH2 : (retval = (z_min ((Znth (Znth i values 0) have_data 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH3 : (i < m)) (PreH4 : (1 <= k)) (PreH5 : (k <= ((@Zlength Z) (b_data)))) (PreH6 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (values)) <= 200000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : (m = ((@Zlength Z) (b_data)))) (PreH12 : (0 <= i)) (PreH13 : (i <= m)) (PreH14 : (0 <= matched)) (PreH15 : (matched <= i)) (PreH16 : (answer = 0)) (PreH17 : (FrequencyTable b_data need_data )) (PreH18 : (FrequencyTable ((@sublist Z) (0) (i) (values)) have_data )) (PreH19 : (TableMatchScore need_data have_data matched )),
  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) have_data 0) + 1 )) (have_data)) )
  **  (IntArray.full a n values )
  **  ((( &( "v" ) )) # Int  |-> (Znth i values 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "matched" ) )) # Int  |-> (matched - retval ))
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full b m b_data )
|--
  “ (((matched - retval ) + retval_2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((matched - retval ) + retval_2 )) ”
).

Definition solver_safety_wit_12_split_goal_1 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) have_data 0) + 1 )) (have_data)) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH2 : (retval = (z_min ((Znth (Znth i values 0) have_data 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH3 : (i < m)) (PreH4 : (1 <= k)) (PreH5 : (k <= ((@Zlength Z) (b_data)))) (PreH6 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (values)) <= 200000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : (m = ((@Zlength Z) (b_data)))) (PreH12 : (0 <= i)) (PreH13 : (i <= m)) (PreH14 : (0 <= matched)) (PreH15 : (matched <= i)) (PreH16 : (answer = 0)) (PreH17 : (FrequencyTable b_data need_data )) (PreH18 : (FrequencyTable ((@sublist Z) (0) (i) (values)) have_data )) (PreH19 : (TableMatchScore need_data have_data matched )),
  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) have_data 0) + 1 )) (have_data)) )
  **  (IntArray.full a n values )
  **  ((( &( "v" ) )) # Int  |-> (Znth i values 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "matched" ) )) # Int  |-> (matched - retval ))
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full b m b_data )
|--
  “ (((matched - retval ) + retval_2 ) <= INT_MAX) ”
.

Definition solver_safety_wit_12_split_goal_2 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) have_data 0) + 1 )) (have_data)) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH2 : (retval = (z_min ((Znth (Znth i values 0) have_data 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH3 : (i < m)) (PreH4 : (1 <= k)) (PreH5 : (k <= ((@Zlength Z) (b_data)))) (PreH6 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (values)) <= 200000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : (m = ((@Zlength Z) (b_data)))) (PreH12 : (0 <= i)) (PreH13 : (i <= m)) (PreH14 : (0 <= matched)) (PreH15 : (matched <= i)) (PreH16 : (answer = 0)) (PreH17 : (FrequencyTable b_data need_data )) (PreH18 : (FrequencyTable ((@sublist Z) (0) (i) (values)) have_data )) (PreH19 : (TableMatchScore need_data have_data matched )),
  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) have_data 0) + 1 )) (have_data)) )
  **  (IntArray.full a n values )
  **  ((( &( "v" ) )) # Int  |-> (Znth i values 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "matched" ) )) # Int  |-> (matched - retval ))
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full b m b_data )
|--
  “ ((INT_MIN) <= ((matched - retval ) + retval_2 )) ”
.

Definition solver_safety_wit_13 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) have_data 0) + 1 )) (have_data)) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH2 : (retval = (z_min ((Znth (Znth i values 0) have_data 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH3 : (i < m)) (PreH4 : (1 <= k)) (PreH5 : (k <= ((@Zlength Z) (b_data)))) (PreH6 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (values)) <= 200000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : (m = ((@Zlength Z) (b_data)))) (PreH12 : (0 <= i)) (PreH13 : (i <= m)) (PreH14 : (0 <= matched)) (PreH15 : (matched <= i)) (PreH16 : (answer = 0)) (PreH17 : (FrequencyTable b_data need_data )) (PreH18 : (FrequencyTable ((@sublist Z) (0) (i) (values)) have_data )) (PreH19 : (TableMatchScore need_data have_data matched )),
  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) have_data 0) + 1 )) (have_data)) )
  **  (IntArray.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "matched" ) )) # Int  |-> ((matched - retval ) + retval_2 ))
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full b m b_data )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_14 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) have_data 0) + 1 )) (have_data)) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH2 : (retval = (z_min ((Znth (Znth i values 0) have_data 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH3 : (i < m)) (PreH4 : (1 <= k)) (PreH5 : (k <= ((@Zlength Z) (b_data)))) (PreH6 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (values)) <= 200000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : (m = ((@Zlength Z) (b_data)))) (PreH12 : (0 <= i)) (PreH13 : (i <= m)) (PreH14 : (0 <= matched)) (PreH15 : (matched <= i)) (PreH16 : (answer = 0)) (PreH17 : (FrequencyTable b_data need_data )) (PreH18 : (FrequencyTable ((@sublist Z) (0) (i) (values)) have_data )) (PreH19 : (TableMatchScore need_data have_data matched )),
  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) have_data 0) + 1 )) (have_data)) )
  **  (IntArray.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "matched" ) )) # Int  |-> ((matched - retval ) + retval_2 ))
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full b m b_data )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_15 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z)  (PreH1 : (matched >= k)) (PreH2 : (i >= m)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Z) (b_data)))) (PreH5 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH6 : (((@Zlength Z) (values)) <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (m = ((@Zlength Z) (b_data)))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : (0 <= matched)) (PreH14 : (matched <= i)) (PreH15 : (answer = 0)) (PreH16 : (FrequencyTable b_data need_data )) (PreH17 : (FrequencyTable ((@sublist Z) (0) (i) (values)) have_data )) (PreH18 : (TableMatchScore need_data have_data matched )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "matched" ) )) # Int  |-> matched)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 have_data )
|--
  “ ((answer + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (answer + 1 )) ”
.

Definition solver_safety_wit_16 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z)  (PreH1 : (matched >= k)) (PreH2 : (i >= m)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Z) (b_data)))) (PreH5 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH6 : (((@Zlength Z) (values)) <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (m = ((@Zlength Z) (b_data)))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : (0 <= matched)) (PreH14 : (matched <= i)) (PreH15 : (answer = 0)) (PreH16 : (FrequencyTable b_data need_data )) (PreH17 : (FrequencyTable ((@sublist Z) (0) (i) (values)) have_data )) (PreH18 : (TableMatchScore need_data have_data matched )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "matched" ) )) # Int  |-> matched)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 have_data )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_17 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Z) (b_data)))) (PreH4 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (m = ((@Zlength Z) (b_data)))) (PreH10 : (m <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= matched)) (PreH13 : (matched <= m)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= ((i - m ) + 1 ))) (PreH16 : (FrequencyTable b_data need_data )) (PreH17 : (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data )) (PreH18 : (TableMatchScore need_data have_data matched )) (PreH19 : (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer )),
  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "matched" ) )) # Int  |-> matched)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 have_data )
|--
  “ ((i - m ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - m )) ”
.

Definition solver_safety_wit_18 :=
(
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z)  (PreH1 : (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH2 : (i < n)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Z) (b_data)))) (PreH5 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH6 : (((@Zlength Z) (values)) <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (m = ((@Zlength Z) (b_data)))) (PreH11 : (m <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= matched)) (PreH14 : (matched <= m)) (PreH15 : (0 <= answer)) (PreH16 : (answer <= ((i - m ) + 1 ))) (PreH17 : (FrequencyTable b_data need_data )) (PreH18 : (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data )) (PreH19 : (TableMatchScore need_data have_data matched )) (PreH20 : (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer )),
  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 have_data )
  **  (IntArray.full a n values )
  **  ((( &( "v" ) )) # Int  |-> (Znth (i - m ) values 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "matched" ) )) # Int  |-> matched)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full b m b_data )
|--
  “ ((matched - retval ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (matched - retval )) ”
) \/
(
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z)  (PreH1 : (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH2 : (i < n)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Z) (b_data)))) (PreH5 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH6 : (((@Zlength Z) (values)) <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (m = ((@Zlength Z) (b_data)))) (PreH11 : (m <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= matched)) (PreH14 : (matched <= m)) (PreH15 : (0 <= answer)) (PreH16 : (answer <= ((i - m ) + 1 ))) (PreH17 : (FrequencyTable b_data need_data )) (PreH18 : (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data )) (PreH19 : (TableMatchScore need_data have_data matched )) (PreH20 : (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer )),
  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 have_data )
  **  (IntArray.full a n values )
  **  ((( &( "v" ) )) # Int  |-> (Znth (i - m ) values 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "matched" ) )) # Int  |-> matched)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full b m b_data )
|--
  “ ((matched - retval ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (matched - retval )) ”
).

Definition solver_safety_wit_18_split_goal_1 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z)  (PreH1 : (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH2 : (i < n)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Z) (b_data)))) (PreH5 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH6 : (((@Zlength Z) (values)) <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (m = ((@Zlength Z) (b_data)))) (PreH11 : (m <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= matched)) (PreH14 : (matched <= m)) (PreH15 : (0 <= answer)) (PreH16 : (answer <= ((i - m ) + 1 ))) (PreH17 : (FrequencyTable b_data need_data )) (PreH18 : (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data )) (PreH19 : (TableMatchScore need_data have_data matched )) (PreH20 : (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer )),
  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 have_data )
  **  (IntArray.full a n values )
  **  ((( &( "v" ) )) # Int  |-> (Znth (i - m ) values 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "matched" ) )) # Int  |-> matched)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full b m b_data )
|--
  “ ((matched - retval ) <= INT_MAX) ”
.

Definition solver_safety_wit_18_split_goal_2 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z)  (PreH1 : (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH2 : (i < n)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Z) (b_data)))) (PreH5 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH6 : (((@Zlength Z) (values)) <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (m = ((@Zlength Z) (b_data)))) (PreH11 : (m <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= matched)) (PreH14 : (matched <= m)) (PreH15 : (0 <= answer)) (PreH16 : (answer <= ((i - m ) + 1 ))) (PreH17 : (FrequencyTable b_data need_data )) (PreH18 : (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data )) (PreH19 : (TableMatchScore need_data have_data matched )) (PreH20 : (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer )),
  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 have_data )
  **  (IntArray.full a n values )
  **  ((( &( "v" ) )) # Int  |-> (Znth (i - m ) values 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "matched" ) )) # Int  |-> matched)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full b m b_data )
|--
  “ ((INT_MIN) <= (matched - retval )) ”
.

Definition solver_safety_wit_19 :=
(
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z)  (PreH1 : (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH2 : (i < n)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Z) (b_data)))) (PreH5 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH6 : (((@Zlength Z) (values)) <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (m = ((@Zlength Z) (b_data)))) (PreH11 : (m <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= matched)) (PreH14 : (matched <= m)) (PreH15 : (0 <= answer)) (PreH16 : (answer <= ((i - m ) + 1 ))) (PreH17 : (FrequencyTable b_data need_data )) (PreH18 : (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data )) (PreH19 : (TableMatchScore need_data have_data matched )) (PreH20 : (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer )),
  (IntArray.full ( &( "have" ) ) 1000001 have_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full a n values )
  **  ((( &( "v" ) )) # Int  |-> (Znth (i - m ) values 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "matched" ) )) # Int  |-> (matched - retval ))
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full b m b_data )
|--
  “ (((Znth (Znth (i - m ) values 0) have_data 0) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) ”
) \/
(
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z)  (PreH1 : (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH2 : (i < n)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Z) (b_data)))) (PreH5 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH6 : (((@Zlength Z) (values)) <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (m = ((@Zlength Z) (b_data)))) (PreH11 : (m <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= matched)) (PreH14 : (matched <= m)) (PreH15 : (0 <= answer)) (PreH16 : (answer <= ((i - m ) + 1 ))) (PreH17 : (FrequencyTable b_data need_data )) (PreH18 : (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data )) (PreH19 : (TableMatchScore need_data have_data matched )) (PreH20 : (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer )),
  (IntArray.full ( &( "have" ) ) 1000001 have_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full a n values )
  **  ((( &( "v" ) )) # Int  |-> (Znth (i - m ) values 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "matched" ) )) # Int  |-> (matched - retval ))
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full b m b_data )
|--
  “ (((Znth (Znth (i - m ) values 0) have_data 0) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) ”
).

Definition solver_safety_wit_19_split_goal_1 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z)  (PreH1 : (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH2 : (i < n)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Z) (b_data)))) (PreH5 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH6 : (((@Zlength Z) (values)) <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (m = ((@Zlength Z) (b_data)))) (PreH11 : (m <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= matched)) (PreH14 : (matched <= m)) (PreH15 : (0 <= answer)) (PreH16 : (answer <= ((i - m ) + 1 ))) (PreH17 : (FrequencyTable b_data need_data )) (PreH18 : (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data )) (PreH19 : (TableMatchScore need_data have_data matched )) (PreH20 : (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer )),
  (IntArray.full ( &( "have" ) ) 1000001 have_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full a n values )
  **  ((( &( "v" ) )) # Int  |-> (Znth (i - m ) values 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "matched" ) )) # Int  |-> (matched - retval ))
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full b m b_data )
|--
  “ (((Znth (Znth (i - m ) values 0) have_data 0) - 1 ) <= INT_MAX) ”
.

Definition solver_safety_wit_19_split_goal_2 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z)  (PreH1 : (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH2 : (i < n)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Z) (b_data)))) (PreH5 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH6 : (((@Zlength Z) (values)) <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (m = ((@Zlength Z) (b_data)))) (PreH11 : (m <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= matched)) (PreH14 : (matched <= m)) (PreH15 : (0 <= answer)) (PreH16 : (answer <= ((i - m ) + 1 ))) (PreH17 : (FrequencyTable b_data need_data )) (PreH18 : (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data )) (PreH19 : (TableMatchScore need_data have_data matched )) (PreH20 : (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer )),
  (IntArray.full ( &( "have" ) ) 1000001 have_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full a n values )
  **  ((( &( "v" ) )) # Int  |-> (Znth (i - m ) values 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "matched" ) )) # Int  |-> (matched - retval ))
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full b m b_data )
|--
  “ ((INT_MIN) <= ((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) ”
.

Definition solver_safety_wit_20 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z)  (PreH1 : (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH2 : (i < n)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Z) (b_data)))) (PreH5 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH6 : (((@Zlength Z) (values)) <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (m = ((@Zlength Z) (b_data)))) (PreH11 : (m <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= matched)) (PreH14 : (matched <= m)) (PreH15 : (0 <= answer)) (PreH16 : (answer <= ((i - m ) + 1 ))) (PreH17 : (FrequencyTable b_data need_data )) (PreH18 : (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data )) (PreH19 : (TableMatchScore need_data have_data matched )) (PreH20 : (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer )),
  (IntArray.full ( &( "have" ) ) 1000001 have_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full a n values )
  **  ((( &( "v" ) )) # Int  |-> (Znth (i - m ) values 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "matched" ) )) # Int  |-> (matched - retval ))
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full b m b_data )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_21 :=
(
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (z_min ((Znth (Znth (i - m ) values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH2 : (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= ((@Zlength Z) (b_data)))) (PreH6 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (values)) <= 200000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : (m = ((@Zlength Z) (b_data)))) (PreH12 : (m <= i)) (PreH13 : (i <= n)) (PreH14 : (0 <= matched)) (PreH15 : (matched <= m)) (PreH16 : (0 <= answer)) (PreH17 : (answer <= ((i - m ) + 1 ))) (PreH18 : (FrequencyTable b_data need_data )) (PreH19 : (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data )) (PreH20 : (TableMatchScore need_data have_data matched )) (PreH21 : (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer )),
  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) )
  **  (IntArray.full a n values )
  **  ((( &( "v" ) )) # Int  |-> (Znth (i - m ) values 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "matched" ) )) # Int  |-> (matched - retval ))
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full b m b_data )
|--
  “ (((matched - retval ) + retval_2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((matched - retval ) + retval_2 )) ”
) \/
(
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (z_min ((Znth (Znth (i - m ) values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH2 : (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= ((@Zlength Z) (b_data)))) (PreH6 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (values)) <= 200000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : (m = ((@Zlength Z) (b_data)))) (PreH12 : (m <= i)) (PreH13 : (i <= n)) (PreH14 : (0 <= matched)) (PreH15 : (matched <= m)) (PreH16 : (0 <= answer)) (PreH17 : (answer <= ((i - m ) + 1 ))) (PreH18 : (FrequencyTable b_data need_data )) (PreH19 : (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data )) (PreH20 : (TableMatchScore need_data have_data matched )) (PreH21 : (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer )),
  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) )
  **  (IntArray.full a n values )
  **  ((( &( "v" ) )) # Int  |-> (Znth (i - m ) values 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "matched" ) )) # Int  |-> (matched - retval ))
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full b m b_data )
|--
  “ (((matched - retval ) + retval_2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((matched - retval ) + retval_2 )) ”
).

Definition solver_safety_wit_21_split_goal_1 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (z_min ((Znth (Znth (i - m ) values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH2 : (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= ((@Zlength Z) (b_data)))) (PreH6 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (values)) <= 200000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : (m = ((@Zlength Z) (b_data)))) (PreH12 : (m <= i)) (PreH13 : (i <= n)) (PreH14 : (0 <= matched)) (PreH15 : (matched <= m)) (PreH16 : (0 <= answer)) (PreH17 : (answer <= ((i - m ) + 1 ))) (PreH18 : (FrequencyTable b_data need_data )) (PreH19 : (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data )) (PreH20 : (TableMatchScore need_data have_data matched )) (PreH21 : (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer )),
  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) )
  **  (IntArray.full a n values )
  **  ((( &( "v" ) )) # Int  |-> (Znth (i - m ) values 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "matched" ) )) # Int  |-> (matched - retval ))
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full b m b_data )
|--
  “ (((matched - retval ) + retval_2 ) <= INT_MAX) ”
.

Definition solver_safety_wit_21_split_goal_2 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (z_min ((Znth (Znth (i - m ) values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH2 : (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= ((@Zlength Z) (b_data)))) (PreH6 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (values)) <= 200000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : (m = ((@Zlength Z) (b_data)))) (PreH12 : (m <= i)) (PreH13 : (i <= n)) (PreH14 : (0 <= matched)) (PreH15 : (matched <= m)) (PreH16 : (0 <= answer)) (PreH17 : (answer <= ((i - m ) + 1 ))) (PreH18 : (FrequencyTable b_data need_data )) (PreH19 : (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data )) (PreH20 : (TableMatchScore need_data have_data matched )) (PreH21 : (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer )),
  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) )
  **  (IntArray.full a n values )
  **  ((( &( "v" ) )) # Int  |-> (Znth (i - m ) values 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "matched" ) )) # Int  |-> (matched - retval ))
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full b m b_data )
|--
  “ ((INT_MIN) <= ((matched - retval ) + retval_2 )) ”
.

Definition solver_safety_wit_22 :=
(
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH2 : (retval_2 = (z_min ((Znth (Znth (i - m ) values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH3 : (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH4 : (i < n)) (PreH5 : (1 <= k)) (PreH6 : (k <= ((@Zlength Z) (b_data)))) (PreH7 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH8 : (((@Zlength Z) (values)) <= 200000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : (m = ((@Zlength Z) (b_data)))) (PreH13 : (m <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= matched)) (PreH16 : (matched <= m)) (PreH17 : (0 <= answer)) (PreH18 : (answer <= ((i - m ) + 1 ))) (PreH19 : (FrequencyTable b_data need_data )) (PreH20 : (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data )) (PreH21 : (TableMatchScore need_data have_data matched )) (PreH22 : (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer )),
  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) )
  **  (IntArray.full a n values )
  **  ((( &( "v" ) )) # Int  |-> (Znth i values 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "matched" ) )) # Int  |-> ((matched - retval ) + retval_2 ))
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full b m b_data )
|--
  “ ((((matched - retval ) + retval_2 ) - retval_3 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((matched - retval ) + retval_2 ) - retval_3 )) ”
) \/
(
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH2 : (retval_2 = (z_min ((Znth (Znth (i - m ) values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH3 : (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH4 : (i < n)) (PreH5 : (1 <= k)) (PreH6 : (k <= ((@Zlength Z) (b_data)))) (PreH7 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH8 : (((@Zlength Z) (values)) <= 200000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : (m = ((@Zlength Z) (b_data)))) (PreH13 : (m <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= matched)) (PreH16 : (matched <= m)) (PreH17 : (0 <= answer)) (PreH18 : (answer <= ((i - m ) + 1 ))) (PreH19 : (FrequencyTable b_data need_data )) (PreH20 : (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data )) (PreH21 : (TableMatchScore need_data have_data matched )) (PreH22 : (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer )),
  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) )
  **  (IntArray.full a n values )
  **  ((( &( "v" ) )) # Int  |-> (Znth i values 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "matched" ) )) # Int  |-> ((matched - retval ) + retval_2 ))
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full b m b_data )
|--
  “ ((((matched - retval ) + retval_2 ) - retval_3 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((matched - retval ) + retval_2 ) - retval_3 )) ”
).

Definition solver_safety_wit_22_split_goal_1 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH2 : (retval_2 = (z_min ((Znth (Znth (i - m ) values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH3 : (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH4 : (i < n)) (PreH5 : (1 <= k)) (PreH6 : (k <= ((@Zlength Z) (b_data)))) (PreH7 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH8 : (((@Zlength Z) (values)) <= 200000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : (m = ((@Zlength Z) (b_data)))) (PreH13 : (m <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= matched)) (PreH16 : (matched <= m)) (PreH17 : (0 <= answer)) (PreH18 : (answer <= ((i - m ) + 1 ))) (PreH19 : (FrequencyTable b_data need_data )) (PreH20 : (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data )) (PreH21 : (TableMatchScore need_data have_data matched )) (PreH22 : (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer )),
  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) )
  **  (IntArray.full a n values )
  **  ((( &( "v" ) )) # Int  |-> (Znth i values 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "matched" ) )) # Int  |-> ((matched - retval ) + retval_2 ))
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full b m b_data )
|--
  “ ((((matched - retval ) + retval_2 ) - retval_3 ) <= INT_MAX) ”
.

Definition solver_safety_wit_22_split_goal_2 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH2 : (retval_2 = (z_min ((Znth (Znth (i - m ) values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH3 : (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH4 : (i < n)) (PreH5 : (1 <= k)) (PreH6 : (k <= ((@Zlength Z) (b_data)))) (PreH7 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH8 : (((@Zlength Z) (values)) <= 200000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : (m = ((@Zlength Z) (b_data)))) (PreH13 : (m <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= matched)) (PreH16 : (matched <= m)) (PreH17 : (0 <= answer)) (PreH18 : (answer <= ((i - m ) + 1 ))) (PreH19 : (FrequencyTable b_data need_data )) (PreH20 : (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data )) (PreH21 : (TableMatchScore need_data have_data matched )) (PreH22 : (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer )),
  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) )
  **  (IntArray.full a n values )
  **  ((( &( "v" ) )) # Int  |-> (Znth i values 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "matched" ) )) # Int  |-> ((matched - retval ) + retval_2 ))
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full b m b_data )
|--
  “ ((INT_MIN) <= (((matched - retval ) + retval_2 ) - retval_3 )) ”
.

Definition solver_safety_wit_23 :=
(
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH2 : (retval_2 = (z_min ((Znth (Znth (i - m ) values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH3 : (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH4 : (i < n)) (PreH5 : (1 <= k)) (PreH6 : (k <= ((@Zlength Z) (b_data)))) (PreH7 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH8 : (((@Zlength Z) (values)) <= 200000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : (m = ((@Zlength Z) (b_data)))) (PreH13 : (m <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= matched)) (PreH16 : (matched <= m)) (PreH17 : (0 <= answer)) (PreH18 : (answer <= ((i - m ) + 1 ))) (PreH19 : (FrequencyTable b_data need_data )) (PreH20 : (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data )) (PreH21 : (TableMatchScore need_data have_data matched )) (PreH22 : (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer )),
  (IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full a n values )
  **  ((( &( "v" ) )) # Int  |-> (Znth i values 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "matched" ) )) # Int  |-> (((matched - retval ) + retval_2 ) - retval_3 ))
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full b m b_data )
|--
  “ (((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0) + 1 )) ”
) \/
(
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH2 : (retval_2 = (z_min ((Znth (Znth (i - m ) values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH3 : (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH4 : (i < n)) (PreH5 : (1 <= k)) (PreH6 : (k <= ((@Zlength Z) (b_data)))) (PreH7 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH8 : (((@Zlength Z) (values)) <= 200000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : (m = ((@Zlength Z) (b_data)))) (PreH13 : (m <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= matched)) (PreH16 : (matched <= m)) (PreH17 : (0 <= answer)) (PreH18 : (answer <= ((i - m ) + 1 ))) (PreH19 : (FrequencyTable b_data need_data )) (PreH20 : (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data )) (PreH21 : (TableMatchScore need_data have_data matched )) (PreH22 : (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer )),
  (IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full a n values )
  **  ((( &( "v" ) )) # Int  |-> (Znth i values 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "matched" ) )) # Int  |-> (((matched - retval ) + retval_2 ) - retval_3 ))
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full b m b_data )
|--
  “ (((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0) + 1 )) ”
).

Definition solver_safety_wit_23_split_goal_1 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH2 : (retval_2 = (z_min ((Znth (Znth (i - m ) values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH3 : (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH4 : (i < n)) (PreH5 : (1 <= k)) (PreH6 : (k <= ((@Zlength Z) (b_data)))) (PreH7 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH8 : (((@Zlength Z) (values)) <= 200000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : (m = ((@Zlength Z) (b_data)))) (PreH13 : (m <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= matched)) (PreH16 : (matched <= m)) (PreH17 : (0 <= answer)) (PreH18 : (answer <= ((i - m ) + 1 ))) (PreH19 : (FrequencyTable b_data need_data )) (PreH20 : (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data )) (PreH21 : (TableMatchScore need_data have_data matched )) (PreH22 : (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer )),
  (IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full a n values )
  **  ((( &( "v" ) )) # Int  |-> (Znth i values 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "matched" ) )) # Int  |-> (((matched - retval ) + retval_2 ) - retval_3 ))
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full b m b_data )
|--
  “ (((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0) + 1 ) <= INT_MAX) ”
.

Definition solver_safety_wit_23_split_goal_2 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH2 : (retval_2 = (z_min ((Znth (Znth (i - m ) values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH3 : (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH4 : (i < n)) (PreH5 : (1 <= k)) (PreH6 : (k <= ((@Zlength Z) (b_data)))) (PreH7 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH8 : (((@Zlength Z) (values)) <= 200000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : (m = ((@Zlength Z) (b_data)))) (PreH13 : (m <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= matched)) (PreH16 : (matched <= m)) (PreH17 : (0 <= answer)) (PreH18 : (answer <= ((i - m ) + 1 ))) (PreH19 : (FrequencyTable b_data need_data )) (PreH20 : (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data )) (PreH21 : (TableMatchScore need_data have_data matched )) (PreH22 : (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer )),
  (IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full a n values )
  **  ((( &( "v" ) )) # Int  |-> (Znth i values 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "matched" ) )) # Int  |-> (((matched - retval ) + retval_2 ) - retval_3 ))
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full b m b_data )
|--
  “ ((INT_MIN) <= ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0) + 1 )) ”
.

Definition solver_safety_wit_24 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH2 : (retval_2 = (z_min ((Znth (Znth (i - m ) values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH3 : (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH4 : (i < n)) (PreH5 : (1 <= k)) (PreH6 : (k <= ((@Zlength Z) (b_data)))) (PreH7 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH8 : (((@Zlength Z) (values)) <= 200000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : (m = ((@Zlength Z) (b_data)))) (PreH13 : (m <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= matched)) (PreH16 : (matched <= m)) (PreH17 : (0 <= answer)) (PreH18 : (answer <= ((i - m ) + 1 ))) (PreH19 : (FrequencyTable b_data need_data )) (PreH20 : (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data )) (PreH21 : (TableMatchScore need_data have_data matched )) (PreH22 : (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer )),
  (IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full a n values )
  **  ((( &( "v" ) )) # Int  |-> (Znth i values 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "matched" ) )) # Int  |-> (((matched - retval ) + retval_2 ) - retval_3 ))
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full b m b_data )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_25 :=
(
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0) + 1 )) (((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)))) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH2 : (retval_3 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH3 : (retval_2 = (z_min ((Znth (Znth (i - m ) values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH4 : (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH5 : (i < n)) (PreH6 : (1 <= k)) (PreH7 : (k <= ((@Zlength Z) (b_data)))) (PreH8 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH9 : (((@Zlength Z) (values)) <= 200000)) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH12 : (n = ((@Zlength Z) (values)))) (PreH13 : (m = ((@Zlength Z) (b_data)))) (PreH14 : (m <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= matched)) (PreH17 : (matched <= m)) (PreH18 : (0 <= answer)) (PreH19 : (answer <= ((i - m ) + 1 ))) (PreH20 : (FrequencyTable b_data need_data )) (PreH21 : (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data )) (PreH22 : (TableMatchScore need_data have_data matched )) (PreH23 : (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer )),
  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0) + 1 )) (((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)))) )
  **  (IntArray.full a n values )
  **  ((( &( "v" ) )) # Int  |-> (Znth i values 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "matched" ) )) # Int  |-> (((matched - retval ) + retval_2 ) - retval_3 ))
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full b m b_data )
|--
  “ (((((matched - retval ) + retval_2 ) - retval_3 ) + retval_4 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((matched - retval ) + retval_2 ) - retval_3 ) + retval_4 )) ”
) \/
(
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0) + 1 )) (((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)))) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH2 : (retval_3 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH3 : (retval_2 = (z_min ((Znth (Znth (i - m ) values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH4 : (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH5 : (i < n)) (PreH6 : (1 <= k)) (PreH7 : (k <= ((@Zlength Z) (b_data)))) (PreH8 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH9 : (((@Zlength Z) (values)) <= 200000)) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH12 : (n = ((@Zlength Z) (values)))) (PreH13 : (m = ((@Zlength Z) (b_data)))) (PreH14 : (m <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= matched)) (PreH17 : (matched <= m)) (PreH18 : (0 <= answer)) (PreH19 : (answer <= ((i - m ) + 1 ))) (PreH20 : (FrequencyTable b_data need_data )) (PreH21 : (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data )) (PreH22 : (TableMatchScore need_data have_data matched )) (PreH23 : (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer )),
  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0) + 1 )) (((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)))) )
  **  (IntArray.full a n values )
  **  ((( &( "v" ) )) # Int  |-> (Znth i values 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "matched" ) )) # Int  |-> (((matched - retval ) + retval_2 ) - retval_3 ))
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full b m b_data )
|--
  “ (((((matched - retval ) + retval_2 ) - retval_3 ) + retval_4 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((matched - retval ) + retval_2 ) - retval_3 ) + retval_4 )) ”
).

Definition solver_safety_wit_25_split_goal_1 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0) + 1 )) (((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)))) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH2 : (retval_3 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH3 : (retval_2 = (z_min ((Znth (Znth (i - m ) values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH4 : (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH5 : (i < n)) (PreH6 : (1 <= k)) (PreH7 : (k <= ((@Zlength Z) (b_data)))) (PreH8 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH9 : (((@Zlength Z) (values)) <= 200000)) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH12 : (n = ((@Zlength Z) (values)))) (PreH13 : (m = ((@Zlength Z) (b_data)))) (PreH14 : (m <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= matched)) (PreH17 : (matched <= m)) (PreH18 : (0 <= answer)) (PreH19 : (answer <= ((i - m ) + 1 ))) (PreH20 : (FrequencyTable b_data need_data )) (PreH21 : (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data )) (PreH22 : (TableMatchScore need_data have_data matched )) (PreH23 : (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer )),
  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0) + 1 )) (((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)))) )
  **  (IntArray.full a n values )
  **  ((( &( "v" ) )) # Int  |-> (Znth i values 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "matched" ) )) # Int  |-> (((matched - retval ) + retval_2 ) - retval_3 ))
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full b m b_data )
|--
  “ (((((matched - retval ) + retval_2 ) - retval_3 ) + retval_4 ) <= INT_MAX) ”
.

Definition solver_safety_wit_25_split_goal_2 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0) + 1 )) (((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)))) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH2 : (retval_3 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH3 : (retval_2 = (z_min ((Znth (Znth (i - m ) values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH4 : (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH5 : (i < n)) (PreH6 : (1 <= k)) (PreH7 : (k <= ((@Zlength Z) (b_data)))) (PreH8 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH9 : (((@Zlength Z) (values)) <= 200000)) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH12 : (n = ((@Zlength Z) (values)))) (PreH13 : (m = ((@Zlength Z) (b_data)))) (PreH14 : (m <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= matched)) (PreH17 : (matched <= m)) (PreH18 : (0 <= answer)) (PreH19 : (answer <= ((i - m ) + 1 ))) (PreH20 : (FrequencyTable b_data need_data )) (PreH21 : (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data )) (PreH22 : (TableMatchScore need_data have_data matched )) (PreH23 : (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer )),
  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0) + 1 )) (((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)))) )
  **  (IntArray.full a n values )
  **  ((( &( "v" ) )) # Int  |-> (Znth i values 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "matched" ) )) # Int  |-> (((matched - retval ) + retval_2 ) - retval_3 ))
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full b m b_data )
|--
  “ ((INT_MIN) <= ((((matched - retval ) + retval_2 ) - retval_3 ) + retval_4 )) ”
.

Definition solver_safety_wit_26 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (((((matched - retval ) + retval_2 ) - retval_3 ) + retval_4 ) >= k)) (PreH2 : (retval_4 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0) + 1 )) (((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)))) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH3 : (retval_3 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH4 : (retval_2 = (z_min ((Znth (Znth (i - m ) values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH5 : (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH6 : (i < n)) (PreH7 : (1 <= k)) (PreH8 : (k <= ((@Zlength Z) (b_data)))) (PreH9 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH10 : (((@Zlength Z) (values)) <= 200000)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH13 : (n = ((@Zlength Z) (values)))) (PreH14 : (m = ((@Zlength Z) (b_data)))) (PreH15 : (m <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= matched)) (PreH18 : (matched <= m)) (PreH19 : (0 <= answer)) (PreH20 : (answer <= ((i - m ) + 1 ))) (PreH21 : (FrequencyTable b_data need_data )) (PreH22 : (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data )) (PreH23 : (TableMatchScore need_data have_data matched )) (PreH24 : (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer )),
  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0) + 1 )) (((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)))) )
  **  (IntArray.full a n values )
  **  ((( &( "v" ) )) # Int  |-> (Znth i values 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "matched" ) )) # Int  |-> ((((matched - retval ) + retval_2 ) - retval_3 ) + retval_4 ))
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full b m b_data )
|--
  “ ((answer + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (answer + 1 )) ”
.

Definition solver_safety_wit_27 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (((((matched - retval ) + retval_2 ) - retval_3 ) + retval_4 ) >= k)) (PreH2 : (retval_4 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0) + 1 )) (((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)))) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH3 : (retval_3 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH4 : (retval_2 = (z_min ((Znth (Znth (i - m ) values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH5 : (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH6 : (i < n)) (PreH7 : (1 <= k)) (PreH8 : (k <= ((@Zlength Z) (b_data)))) (PreH9 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH10 : (((@Zlength Z) (values)) <= 200000)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH13 : (n = ((@Zlength Z) (values)))) (PreH14 : (m = ((@Zlength Z) (b_data)))) (PreH15 : (m <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= matched)) (PreH18 : (matched <= m)) (PreH19 : (0 <= answer)) (PreH20 : (answer <= ((i - m ) + 1 ))) (PreH21 : (FrequencyTable b_data need_data )) (PreH22 : (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data )) (PreH23 : (TableMatchScore need_data have_data matched )) (PreH24 : (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer )),
  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0) + 1 )) (((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)))) )
  **  (IntArray.full a n values )
  **  ((( &( "v" ) )) # Int  |-> (Znth i values 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "matched" ) )) # Int  |-> ((((matched - retval ) + retval_2 ) - retval_3 ) + retval_4 ))
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full b m b_data )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_28 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (((((matched - retval ) + retval_2 ) - retval_3 ) + retval_4 ) >= k)) (PreH2 : (retval_4 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0) + 1 )) (((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)))) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH3 : (retval_3 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH4 : (retval_2 = (z_min ((Znth (Znth (i - m ) values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH5 : (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH6 : (i < n)) (PreH7 : (1 <= k)) (PreH8 : (k <= ((@Zlength Z) (b_data)))) (PreH9 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH10 : (((@Zlength Z) (values)) <= 200000)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH13 : (n = ((@Zlength Z) (values)))) (PreH14 : (m = ((@Zlength Z) (b_data)))) (PreH15 : (m <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= matched)) (PreH18 : (matched <= m)) (PreH19 : (0 <= answer)) (PreH20 : (answer <= ((i - m ) + 1 ))) (PreH21 : (FrequencyTable b_data need_data )) (PreH22 : (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data )) (PreH23 : (TableMatchScore need_data have_data matched )) (PreH24 : (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer )),
  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0) + 1 )) (((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)))) )
  **  (IntArray.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "matched" ) )) # Int  |-> ((((matched - retval ) + retval_2 ) - retval_3 ) + retval_4 ))
  **  ((( &( "answer" ) )) # Int  |-> (answer + 1 ))
  **  (IntArray.full b m b_data )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_29 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (((((matched - retval ) + retval_2 ) - retval_3 ) + retval_4 ) >= k)) (PreH2 : (retval_4 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0) + 1 )) (((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)))) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH3 : (retval_3 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH4 : (retval_2 = (z_min ((Znth (Znth (i - m ) values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH5 : (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH6 : (i < n)) (PreH7 : (1 <= k)) (PreH8 : (k <= ((@Zlength Z) (b_data)))) (PreH9 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH10 : (((@Zlength Z) (values)) <= 200000)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH13 : (n = ((@Zlength Z) (values)))) (PreH14 : (m = ((@Zlength Z) (b_data)))) (PreH15 : (m <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= matched)) (PreH18 : (matched <= m)) (PreH19 : (0 <= answer)) (PreH20 : (answer <= ((i - m ) + 1 ))) (PreH21 : (FrequencyTable b_data need_data )) (PreH22 : (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data )) (PreH23 : (TableMatchScore need_data have_data matched )) (PreH24 : (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer )),
  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0) + 1 )) (((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)))) )
  **  (IntArray.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "matched" ) )) # Int  |-> ((((matched - retval ) + retval_2 ) - retval_3 ) + retval_4 ))
  **  ((( &( "answer" ) )) # Int  |-> (answer + 1 ))
  **  (IntArray.full b m b_data )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_30 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (((((matched - retval ) + retval_2 ) - retval_3 ) + retval_4 ) < k)) (PreH2 : (retval_4 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0) + 1 )) (((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)))) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH3 : (retval_3 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH4 : (retval_2 = (z_min ((Znth (Znth (i - m ) values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH5 : (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH6 : (i < n)) (PreH7 : (1 <= k)) (PreH8 : (k <= ((@Zlength Z) (b_data)))) (PreH9 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH10 : (((@Zlength Z) (values)) <= 200000)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH13 : (n = ((@Zlength Z) (values)))) (PreH14 : (m = ((@Zlength Z) (b_data)))) (PreH15 : (m <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= matched)) (PreH18 : (matched <= m)) (PreH19 : (0 <= answer)) (PreH20 : (answer <= ((i - m ) + 1 ))) (PreH21 : (FrequencyTable b_data need_data )) (PreH22 : (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data )) (PreH23 : (TableMatchScore need_data have_data matched )) (PreH24 : (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer )),
  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0) + 1 )) (((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)))) )
  **  (IntArray.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "matched" ) )) # Int  |-> ((((matched - retval ) + retval_2 ) - retval_3 ) + retval_4 ))
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full b m b_data )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_31 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (((((matched - retval ) + retval_2 ) - retval_3 ) + retval_4 ) < k)) (PreH2 : (retval_4 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0) + 1 )) (((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)))) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH3 : (retval_3 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH4 : (retval_2 = (z_min ((Znth (Znth (i - m ) values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH5 : (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH6 : (i < n)) (PreH7 : (1 <= k)) (PreH8 : (k <= ((@Zlength Z) (b_data)))) (PreH9 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH10 : (((@Zlength Z) (values)) <= 200000)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH13 : (n = ((@Zlength Z) (values)))) (PreH14 : (m = ((@Zlength Z) (b_data)))) (PreH15 : (m <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= matched)) (PreH18 : (matched <= m)) (PreH19 : (0 <= answer)) (PreH20 : (answer <= ((i - m ) + 1 ))) (PreH21 : (FrequencyTable b_data need_data )) (PreH22 : (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data )) (PreH23 : (TableMatchScore need_data have_data matched )) (PreH24 : (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer )),
  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0) + 1 )) (((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)))) )
  **  (IntArray.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "matched" ) )) # Int  |-> ((((matched - retval ) + retval_2 ) - retval_3 ) + retval_4 ))
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full b m b_data )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_32 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Z) (b_data)))) (PreH4 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (m = ((@Zlength Z) (b_data)))) (PreH10 : (m <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= matched)) (PreH13 : (matched <= m)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= ((i - m ) + 1 ))) (PreH16 : (FrequencyTable b_data need_data )) (PreH17 : (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data )) (PreH18 : (TableMatchScore need_data have_data matched )) (PreH19 : (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "matched" ) )) # Int  |-> matched)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 have_data )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_33 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (original_have: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Z) (b_data)))) (PreH4 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (m = ((@Zlength Z) (b_data)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= matched)) (PreH13 : (matched <= m)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= ((n - m ) + 1 ))) (PreH16 : (FrequencyTable b_data need_data )) (PreH17 : (FrequencyTable ((@sublist Z) ((n - m )) (n) (values)) original_have )) (PreH18 : (ClearedByPrefix original_have values i have_data )) (PreH19 : (TableMatchScore need_data original_have matched )) (PreH20 : (CountedGoodWindows k values b_data ((n - m ) + 1 ) answer )),
  (IntArray.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "matched" ) )) # Int  |-> matched)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full b m b_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 have_data )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_34 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (original_have: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Z) (b_data)))) (PreH4 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (m = ((@Zlength Z) (b_data)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= matched)) (PreH13 : (matched <= m)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= ((n - m ) + 1 ))) (PreH16 : (FrequencyTable b_data need_data )) (PreH17 : (FrequencyTable ((@sublist Z) ((n - m )) (n) (values)) original_have )) (PreH18 : (ClearedByPrefix original_have values i have_data )) (PreH19 : (TableMatchScore need_data original_have matched )) (PreH20 : (CountedGoodWindows k values b_data ((n - m ) + 1 ) answer )),
  (IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Z) ((Znth i values 0)) (0) (have_data)) )
  **  (IntArray.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "matched" ) )) # Int  |-> matched)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full b m b_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_35 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (original_have: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Z) (b_data)))) (PreH4 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (m = ((@Zlength Z) (b_data)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= matched)) (PreH13 : (matched <= m)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= ((n - m ) + 1 ))) (PreH16 : (FrequencyTable b_data need_data )) (PreH17 : (FrequencyTable ((@sublist Z) ((n - m )) (n) (values)) original_have )) (PreH18 : (ClearedByPrefix original_have values i have_data )) (PreH19 : (TableMatchScore need_data original_have matched )) (PreH20 : (CountedGoodWindows k values b_data ((n - m ) + 1 ) answer )),
  (IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Z) ((Znth i values 0)) (0) (have_data)) )
  **  (IntArray.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "matched" ) )) # Int  |-> matched)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full b m b_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_36 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (original_have: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Z) (b_data)))) (PreH4 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (m = ((@Zlength Z) (b_data)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= matched)) (PreH13 : (matched <= m)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= ((n - m ) + 1 ))) (PreH16 : (FrequencyTable b_data need_data )) (PreH17 : (FrequencyTable ((@sublist Z) ((n - m )) (n) (values)) original_have )) (PreH18 : (ClearedByPrefix original_have values i have_data )) (PreH19 : (TableMatchScore need_data original_have matched )) (PreH20 : (CountedGoodWindows k values b_data ((n - m ) + 1 ) answer )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "matched" ) )) # Int  |-> matched)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 have_data )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_37 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (original_need: (@list Z)) (need_data: (@list Z)) (i: Z) (matched: Z) (answer: Z)  (PreH1 : (i < m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Z) (b_data)))) (PreH4 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (m = ((@Zlength Z) (b_data)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (0 <= matched)) (PreH13 : (matched <= m)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= ((n - m ) + 1 ))) (PreH16 : (FrequencyTable b_data original_need )) (PreH17 : (ClearedByPrefix original_need b_data i need_data )) (PreH18 : (CountedGoodWindows k values b_data ((n - m ) + 1 ) answer )),
  (IntArray.full b m b_data )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "matched" ) )) # Int  |-> matched)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full a n values )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Z) (0) (1000001)) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_38 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (original_need: (@list Z)) (need_data: (@list Z)) (i: Z) (matched: Z) (answer: Z)  (PreH1 : (i < m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Z) (b_data)))) (PreH4 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (m = ((@Zlength Z) (b_data)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (0 <= matched)) (PreH13 : (matched <= m)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= ((n - m ) + 1 ))) (PreH16 : (FrequencyTable b_data original_need )) (PreH17 : (ClearedByPrefix original_need b_data i need_data )) (PreH18 : (CountedGoodWindows k values b_data ((n - m ) + 1 ) answer )),
  (IntArray.full ( &( "need" ) ) 1000001 ((@replace_Znth Z) ((Znth i b_data 0)) (0) (need_data)) )
  **  (IntArray.full b m b_data )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "matched" ) )) # Int  |-> matched)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full a n values )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Z) (0) (1000001)) )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_39 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (original_need: (@list Z)) (need_data: (@list Z)) (i: Z) (matched: Z) (answer: Z)  (PreH1 : (i < m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Z) (b_data)))) (PreH4 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (m = ((@Zlength Z) (b_data)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (0 <= matched)) (PreH13 : (matched <= m)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= ((n - m ) + 1 ))) (PreH16 : (FrequencyTable b_data original_need )) (PreH17 : (ClearedByPrefix original_need b_data i need_data )) (PreH18 : (CountedGoodWindows k values b_data ((n - m ) + 1 ) answer )),
  (IntArray.full ( &( "need" ) ) 1000001 ((@replace_Znth Z) ((Znth i b_data 0)) (0) (need_data)) )
  **  (IntArray.full b m b_data )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "matched" ) )) # Int  |-> matched)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full a n values )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Z) (0) (1000001)) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= ((@Zlength Z) (b_data)))) (PreH3 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH4 : (((@Zlength Z) (values)) <= 200000)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000)))) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth i b_data 0)) /\ ((Znth i b_data 0) <= 1000000)))) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : (m = ((@Zlength Z) (b_data)))),
  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 ((@repeat_Z Z) (0) (1000001)) )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Z) (0) (1000001)) )
|--
  EX (need_data: (@list Z)) ,
  “ (1 <= k) ”
  &&  “ (k <= ((@Zlength Z) (b_data))) ”
  &&  “ (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (m = ((@Zlength Z) (b_data))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= m) ”
  &&  “ (FrequencyTable ((@sublist Z) (0) (0) (b_data)) need_data ) ”
  &&  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Z) (0) (1000001)) )
) \/
(
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (m: Z) (k: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= ((@Zlength Z) (b_data)))) (PreH3 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH4 : (((@Zlength Z) (values)) <= 200000)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000)))) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth i b_data 0)) /\ ((Znth i b_data 0) <= 1000000)))) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : (m = ((@Zlength Z) (b_data)))),
  TT && emp 
|--
  “ (FrequencyTable ((@sublist Z) (0) (0) (b_data)) ((@repeat_Z Z) (0) (1000001)) ) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (m: Z) (k: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= ((@Zlength Z) (b_data)))) (PreH3 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH4 : (((@Zlength Z) (values)) <= 200000)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000)))) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth i b_data 0)) /\ ((Znth i b_data 0) <= 1000000)))) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : (m = ((@Zlength Z) (b_data)))),
  (FrequencyTable ((@sublist Z) (0) (0) (b_data)) ((@repeat_Z Z) (0) (1000001)) )
.

Definition solver_entail_wit_2 :=
(
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (i: Z)  (PreH1 : (i < m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Z) (b_data)))) (PreH4 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (m = ((@Zlength Z) (b_data)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (FrequencyTable ((@sublist Z) (0) (i) (b_data)) need_data )),
  (IntArray.full ( &( "need" ) ) 1000001 ((@replace_Znth Z) ((Znth i b_data 0)) (((Znth (Znth i b_data 0) need_data 0) + 1 )) (need_data)) )
  **  (IntArray.full b m b_data )
  **  (IntArray.full a n values )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Z) (0) (1000001)) )
|--
  EX (need_data_2: (@list Z)) ,
  “ (1 <= k) ”
  &&  “ (k <= ((@Zlength Z) (b_data))) ”
  &&  “ (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (m = ((@Zlength Z) (b_data))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= m) ”
  &&  “ (FrequencyTable ((@sublist Z) (0) ((i + 1 )) (b_data)) need_data_2 ) ”
  &&  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data_2 )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Z) (0) (1000001)) )
) \/
(
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (m: Z) (k: Z) (need_data: (@list Z)) (i: Z)  (PreH1 : (i < m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Z) (b_data)))) (PreH4 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (m = ((@Zlength Z) (b_data)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (FrequencyTable ((@sublist Z) (0) (i) (b_data)) need_data )),
  TT && emp 
|--
  “ (FrequencyTable ((@sublist Z) (0) ((i + 1 )) (b_data)) ((@replace_Znth Z) ((Znth i b_data 0)) (((Znth (Znth i b_data 0) need_data 0) + 1 )) (need_data)) ) ”
  &&  emp
).

Definition solver_entail_wit_2_split_goal_1 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (m: Z) (k: Z) (need_data: (@list Z)) (i: Z)  (PreH1 : (i < m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Z) (b_data)))) (PreH4 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (m = ((@Zlength Z) (b_data)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (FrequencyTable ((@sublist Z) (0) (i) (b_data)) need_data )),
  (FrequencyTable ((@sublist Z) (0) ((i + 1 )) (b_data)) ((@replace_Znth Z) ((Znth i b_data 0)) (((Znth (Znth i b_data 0) need_data 0) + 1 )) (need_data)) )
.

Definition solver_entail_wit_3 :=
(
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (i: Z)  (PreH1 : (i >= m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Z) (b_data)))) (PreH4 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (m = ((@Zlength Z) (b_data)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (FrequencyTable ((@sublist Z) (0) (i) (b_data)) need_data )),
  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Z) (0) (1000001)) )
|--
  EX (need_data_2: (@list Z))  (have_data: (@list Z)) ,
  “ (1 <= k) ”
  &&  “ (k <= ((@Zlength Z) (b_data))) ”
  &&  “ (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (m = ((@Zlength Z) (b_data))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= m) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 = 0) ”
  &&  “ (FrequencyTable b_data need_data_2 ) ”
  &&  “ (FrequencyTable ((@sublist Z) (0) (0) (values)) have_data ) ”
  &&  “ (TableMatchScore need_data_2 have_data 0 ) ”
  &&  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data_2 )
  **  (IntArray.full ( &( "have" ) ) 1000001 have_data )
) \/
(
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (m: Z) (k: Z) (need_data: (@list Z)) (i: Z)  (PreH1 : (i >= m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Z) (b_data)))) (PreH4 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (m = ((@Zlength Z) (b_data)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (FrequencyTable ((@sublist Z) (0) (i) (b_data)) need_data )),
  TT && emp 
|--
  “ (TableMatchScore need_data ((@repeat_Z Z) (0) (1000001)) 0 ) ”
  &&  “ (FrequencyTable ((@sublist Z) (0) (0) (values)) ((@repeat_Z Z) (0) (1000001)) ) ”
  &&  “ (FrequencyTable b_data need_data ) ”
  &&  emp
).

Definition solver_entail_wit_3_split_goal_1 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (m: Z) (k: Z) (need_data: (@list Z)) (i: Z)  (PreH1 : (i >= m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Z) (b_data)))) (PreH4 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (m = ((@Zlength Z) (b_data)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (FrequencyTable ((@sublist Z) (0) (i) (b_data)) need_data )),
  (TableMatchScore need_data ((@repeat_Z Z) (0) (1000001)) 0 )
.

Definition solver_entail_wit_3_split_goal_2 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (m: Z) (k: Z) (need_data: (@list Z)) (i: Z)  (PreH1 : (i >= m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Z) (b_data)))) (PreH4 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (m = ((@Zlength Z) (b_data)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (FrequencyTable ((@sublist Z) (0) (i) (b_data)) need_data )),
  (FrequencyTable ((@sublist Z) (0) (0) (values)) ((@repeat_Z Z) (0) (1000001)) )
.

Definition solver_entail_wit_3_split_goal_3 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (m: Z) (k: Z) (need_data: (@list Z)) (i: Z)  (PreH1 : (i >= m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Z) (b_data)))) (PreH4 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (m = ((@Zlength Z) (b_data)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (FrequencyTable ((@sublist Z) (0) (i) (b_data)) need_data )),
  (FrequencyTable b_data need_data )
.

Definition solver_entail_wit_4 :=
(
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) have_data 0) + 1 )) (have_data)) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH2 : (retval = (z_min ((Znth (Znth i values 0) have_data 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH3 : (i < m)) (PreH4 : (1 <= k)) (PreH5 : (k <= ((@Zlength Z) (b_data)))) (PreH6 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (values)) <= 200000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : (m = ((@Zlength Z) (b_data)))) (PreH12 : (0 <= i)) (PreH13 : (i <= m)) (PreH14 : (0 <= matched)) (PreH15 : (matched <= i)) (PreH16 : (answer = 0)) (PreH17 : (FrequencyTable b_data need_data )) (PreH18 : (FrequencyTable ((@sublist Z) (0) (i) (values)) have_data )) (PreH19 : (TableMatchScore need_data have_data matched )),
  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) have_data 0) + 1 )) (have_data)) )
  **  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
|--
  EX (need_data_2: (@list Z))  (have_data_2: (@list Z)) ,
  “ (1 <= k) ”
  &&  “ (k <= ((@Zlength Z) (b_data))) ”
  &&  “ (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (m = ((@Zlength Z) (b_data))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= m) ”
  &&  “ (0 <= ((matched - retval ) + retval_2 )) ”
  &&  “ (((matched - retval ) + retval_2 ) <= (i + 1 )) ”
  &&  “ (answer = 0) ”
  &&  “ (FrequencyTable b_data need_data_2 ) ”
  &&  “ (FrequencyTable ((@sublist Z) (0) ((i + 1 )) (values)) have_data_2 ) ”
  &&  “ (TableMatchScore need_data_2 have_data_2 ((matched - retval ) + retval_2 ) ) ”
  &&  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data_2 )
  **  (IntArray.full ( &( "have" ) ) 1000001 have_data_2 )
) \/
(
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) have_data 0) + 1 )) (have_data)) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH2 : (retval = (z_min ((Znth (Znth i values 0) have_data 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH3 : (i < m)) (PreH4 : (1 <= k)) (PreH5 : (k <= ((@Zlength Z) (b_data)))) (PreH6 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (values)) <= 200000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : (m = ((@Zlength Z) (b_data)))) (PreH12 : (0 <= i)) (PreH13 : (i <= m)) (PreH14 : (0 <= matched)) (PreH15 : (matched <= i)) (PreH16 : (answer = 0)) (PreH17 : (FrequencyTable b_data need_data )) (PreH18 : (FrequencyTable ((@sublist Z) (0) (i) (values)) have_data )) (PreH19 : (TableMatchScore need_data have_data matched )),
  TT && emp 
|--
  “ (TableMatchScore need_data ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) have_data 0) + 1 )) (have_data)) ((matched - retval ) + retval_2 ) ) ”
  &&  “ (FrequencyTable ((@sublist Z) (0) ((i + 1 )) (values)) ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) have_data 0) + 1 )) (have_data)) ) ”
  &&  “ (((matched - retval ) + retval_2 ) <= (i + 1 )) ”
  &&  “ (0 <= ((matched - retval ) + retval_2 )) ”
  &&  emp
).

Definition solver_entail_wit_4_split_goal_1 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) have_data 0) + 1 )) (have_data)) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH2 : (retval = (z_min ((Znth (Znth i values 0) have_data 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH3 : (i < m)) (PreH4 : (1 <= k)) (PreH5 : (k <= ((@Zlength Z) (b_data)))) (PreH6 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (values)) <= 200000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : (m = ((@Zlength Z) (b_data)))) (PreH12 : (0 <= i)) (PreH13 : (i <= m)) (PreH14 : (0 <= matched)) (PreH15 : (matched <= i)) (PreH16 : (answer = 0)) (PreH17 : (FrequencyTable b_data need_data )) (PreH18 : (FrequencyTable ((@sublist Z) (0) (i) (values)) have_data )) (PreH19 : (TableMatchScore need_data have_data matched )),
  (TableMatchScore need_data ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) have_data 0) + 1 )) (have_data)) ((matched - retval ) + retval_2 ) )
.

Definition solver_entail_wit_4_split_goal_2 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) have_data 0) + 1 )) (have_data)) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH2 : (retval = (z_min ((Znth (Znth i values 0) have_data 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH3 : (i < m)) (PreH4 : (1 <= k)) (PreH5 : (k <= ((@Zlength Z) (b_data)))) (PreH6 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (values)) <= 200000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : (m = ((@Zlength Z) (b_data)))) (PreH12 : (0 <= i)) (PreH13 : (i <= m)) (PreH14 : (0 <= matched)) (PreH15 : (matched <= i)) (PreH16 : (answer = 0)) (PreH17 : (FrequencyTable b_data need_data )) (PreH18 : (FrequencyTable ((@sublist Z) (0) (i) (values)) have_data )) (PreH19 : (TableMatchScore need_data have_data matched )),
  (FrequencyTable ((@sublist Z) (0) ((i + 1 )) (values)) ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) have_data 0) + 1 )) (have_data)) )
.

Definition solver_entail_wit_4_split_goal_3 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) have_data 0) + 1 )) (have_data)) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH2 : (retval = (z_min ((Znth (Znth i values 0) have_data 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH3 : (i < m)) (PreH4 : (1 <= k)) (PreH5 : (k <= ((@Zlength Z) (b_data)))) (PreH6 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (values)) <= 200000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : (m = ((@Zlength Z) (b_data)))) (PreH12 : (0 <= i)) (PreH13 : (i <= m)) (PreH14 : (0 <= matched)) (PreH15 : (matched <= i)) (PreH16 : (answer = 0)) (PreH17 : (FrequencyTable b_data need_data )) (PreH18 : (FrequencyTable ((@sublist Z) (0) (i) (values)) have_data )) (PreH19 : (TableMatchScore need_data have_data matched )),
  (((matched - retval ) + retval_2 ) <= (i + 1 ))
.

Definition solver_entail_wit_4_split_goal_4 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) have_data 0) + 1 )) (have_data)) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH2 : (retval = (z_min ((Znth (Znth i values 0) have_data 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH3 : (i < m)) (PreH4 : (1 <= k)) (PreH5 : (k <= ((@Zlength Z) (b_data)))) (PreH6 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (values)) <= 200000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : (m = ((@Zlength Z) (b_data)))) (PreH12 : (0 <= i)) (PreH13 : (i <= m)) (PreH14 : (0 <= matched)) (PreH15 : (matched <= i)) (PreH16 : (answer = 0)) (PreH17 : (FrequencyTable b_data need_data )) (PreH18 : (FrequencyTable ((@sublist Z) (0) (i) (values)) have_data )) (PreH19 : (TableMatchScore need_data have_data matched )),
  (0 <= ((matched - retval ) + retval_2 ))
.

Definition solver_entail_wit_5_1 :=
(
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z)  (PreH1 : (matched >= k)) (PreH2 : (i >= m)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Z) (b_data)))) (PreH5 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH6 : (((@Zlength Z) (values)) <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (m = ((@Zlength Z) (b_data)))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : (0 <= matched)) (PreH14 : (matched <= i)) (PreH15 : (answer = 0)) (PreH16 : (FrequencyTable b_data need_data )) (PreH17 : (FrequencyTable ((@sublist Z) (0) (i) (values)) have_data )) (PreH18 : (TableMatchScore need_data have_data matched )),
  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 have_data )
|--
  EX (need_data_2: (@list Z))  (have_data_2: (@list Z)) ,
  “ (1 <= k) ”
  &&  “ (k <= ((@Zlength Z) (b_data))) ”
  &&  “ (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (m = ((@Zlength Z) (b_data))) ”
  &&  “ (m <= m) ”
  &&  “ (m <= n) ”
  &&  “ (0 <= matched) ”
  &&  “ (matched <= m) ”
  &&  “ (0 <= (answer + 1 )) ”
  &&  “ ((answer + 1 ) <= ((m - m ) + 1 )) ”
  &&  “ (FrequencyTable b_data need_data_2 ) ”
  &&  “ (FrequencyTable ((@sublist Z) ((m - m )) (m) (values)) have_data_2 ) ”
  &&  “ (TableMatchScore need_data_2 have_data_2 matched ) ”
  &&  “ (CountedGoodWindows k values b_data ((m - m ) + 1 ) (answer + 1 ) ) ”
  &&  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data_2 )
  **  (IntArray.full ( &( "have" ) ) 1000001 have_data_2 )
) \/
(
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z)  (PreH1 : (matched >= k)) (PreH2 : (i >= m)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Z) (b_data)))) (PreH5 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH6 : (((@Zlength Z) (values)) <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (m = ((@Zlength Z) (b_data)))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : (0 <= matched)) (PreH14 : (matched <= i)) (PreH15 : (answer = 0)) (PreH16 : (FrequencyTable b_data need_data )) (PreH17 : (FrequencyTable ((@sublist Z) (0) (i) (values)) have_data )) (PreH18 : (TableMatchScore need_data have_data matched )),
  TT && emp 
|--
  “ (CountedGoodWindows k values b_data ((m - m ) + 1 ) (0 + 1 ) ) ”
  &&  “ (FrequencyTable ((@sublist Z) ((m - m )) (m) (values)) have_data ) ”
  &&  emp
).

Definition solver_entail_wit_5_1_split_goal_1 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z)  (PreH1 : (matched >= k)) (PreH2 : (i >= m)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Z) (b_data)))) (PreH5 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH6 : (((@Zlength Z) (values)) <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (m = ((@Zlength Z) (b_data)))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : (0 <= matched)) (PreH14 : (matched <= i)) (PreH15 : (answer = 0)) (PreH16 : (FrequencyTable b_data need_data )) (PreH17 : (FrequencyTable ((@sublist Z) (0) (i) (values)) have_data )) (PreH18 : (TableMatchScore need_data have_data matched )),
  (CountedGoodWindows k values b_data ((m - m ) + 1 ) (0 + 1 ) )
.

Definition solver_entail_wit_5_1_split_goal_2 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z)  (PreH1 : (matched >= k)) (PreH2 : (i >= m)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Z) (b_data)))) (PreH5 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH6 : (((@Zlength Z) (values)) <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (m = ((@Zlength Z) (b_data)))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : (0 <= matched)) (PreH14 : (matched <= i)) (PreH15 : (answer = 0)) (PreH16 : (FrequencyTable b_data need_data )) (PreH17 : (FrequencyTable ((@sublist Z) (0) (i) (values)) have_data )) (PreH18 : (TableMatchScore need_data have_data matched )),
  (FrequencyTable ((@sublist Z) ((m - m )) (m) (values)) have_data )
.

Definition solver_entail_wit_5_2 :=
(
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z)  (PreH1 : (matched < k)) (PreH2 : (i >= m)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Z) (b_data)))) (PreH5 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH6 : (((@Zlength Z) (values)) <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (m = ((@Zlength Z) (b_data)))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : (0 <= matched)) (PreH14 : (matched <= i)) (PreH15 : (answer = 0)) (PreH16 : (FrequencyTable b_data need_data )) (PreH17 : (FrequencyTable ((@sublist Z) (0) (i) (values)) have_data )) (PreH18 : (TableMatchScore need_data have_data matched )),
  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 have_data )
|--
  EX (need_data_2: (@list Z))  (have_data_2: (@list Z)) ,
  “ (1 <= k) ”
  &&  “ (k <= ((@Zlength Z) (b_data))) ”
  &&  “ (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (m = ((@Zlength Z) (b_data))) ”
  &&  “ (m <= m) ”
  &&  “ (m <= n) ”
  &&  “ (0 <= matched) ”
  &&  “ (matched <= m) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= ((m - m ) + 1 )) ”
  &&  “ (FrequencyTable b_data need_data_2 ) ”
  &&  “ (FrequencyTable ((@sublist Z) ((m - m )) (m) (values)) have_data_2 ) ”
  &&  “ (TableMatchScore need_data_2 have_data_2 matched ) ”
  &&  “ (CountedGoodWindows k values b_data ((m - m ) + 1 ) answer ) ”
  &&  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data_2 )
  **  (IntArray.full ( &( "have" ) ) 1000001 have_data_2 )
) \/
(
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z)  (PreH1 : (matched < k)) (PreH2 : (i >= m)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Z) (b_data)))) (PreH5 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH6 : (((@Zlength Z) (values)) <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (m = ((@Zlength Z) (b_data)))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : (0 <= matched)) (PreH14 : (matched <= i)) (PreH15 : (answer = 0)) (PreH16 : (FrequencyTable b_data need_data )) (PreH17 : (FrequencyTable ((@sublist Z) (0) (i) (values)) have_data )) (PreH18 : (TableMatchScore need_data have_data matched )),
  TT && emp 
|--
  “ (CountedGoodWindows k values b_data ((m - m ) + 1 ) 0 ) ”
  &&  “ (FrequencyTable ((@sublist Z) ((m - m )) (m) (values)) have_data ) ”
  &&  emp
).

Definition solver_entail_wit_5_2_split_goal_1 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z)  (PreH1 : (matched < k)) (PreH2 : (i >= m)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Z) (b_data)))) (PreH5 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH6 : (((@Zlength Z) (values)) <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (m = ((@Zlength Z) (b_data)))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : (0 <= matched)) (PreH14 : (matched <= i)) (PreH15 : (answer = 0)) (PreH16 : (FrequencyTable b_data need_data )) (PreH17 : (FrequencyTable ((@sublist Z) (0) (i) (values)) have_data )) (PreH18 : (TableMatchScore need_data have_data matched )),
  (CountedGoodWindows k values b_data ((m - m ) + 1 ) 0 )
.

Definition solver_entail_wit_5_2_split_goal_2 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z)  (PreH1 : (matched < k)) (PreH2 : (i >= m)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Z) (b_data)))) (PreH5 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH6 : (((@Zlength Z) (values)) <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (m = ((@Zlength Z) (b_data)))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : (0 <= matched)) (PreH14 : (matched <= i)) (PreH15 : (answer = 0)) (PreH16 : (FrequencyTable b_data need_data )) (PreH17 : (FrequencyTable ((@sublist Z) (0) (i) (values)) have_data )) (PreH18 : (TableMatchScore need_data have_data matched )),
  (FrequencyTable ((@sublist Z) ((m - m )) (m) (values)) have_data )
.

Definition solver_entail_wit_6_1 :=
(
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (((((matched - retval ) + retval_2 ) - retval_3 ) + retval_4 ) >= k)) (PreH2 : (retval_4 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0) + 1 )) (((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)))) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH3 : (retval_3 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH4 : (retval_2 = (z_min ((Znth (Znth (i - m ) values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH5 : (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH6 : (i < n)) (PreH7 : (1 <= k)) (PreH8 : (k <= ((@Zlength Z) (b_data)))) (PreH9 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH10 : (((@Zlength Z) (values)) <= 200000)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH13 : (n = ((@Zlength Z) (values)))) (PreH14 : (m = ((@Zlength Z) (b_data)))) (PreH15 : (m <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= matched)) (PreH18 : (matched <= m)) (PreH19 : (0 <= answer)) (PreH20 : (answer <= ((i - m ) + 1 ))) (PreH21 : (FrequencyTable b_data need_data )) (PreH22 : (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data )) (PreH23 : (TableMatchScore need_data have_data matched )) (PreH24 : (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer )),
  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0) + 1 )) (((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)))) )
  **  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
|--
  EX (need_data_2: (@list Z))  (have_data_2: (@list Z)) ,
  “ (1 <= k) ”
  &&  “ (k <= ((@Zlength Z) (b_data))) ”
  &&  “ (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (m = ((@Zlength Z) (b_data))) ”
  &&  “ (m <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= ((((matched - retval ) + retval_2 ) - retval_3 ) + retval_4 )) ”
  &&  “ (((((matched - retval ) + retval_2 ) - retval_3 ) + retval_4 ) <= m) ”
  &&  “ (0 <= (answer + 1 )) ”
  &&  “ ((answer + 1 ) <= (((i + 1 ) - m ) + 1 )) ”
  &&  “ (FrequencyTable b_data need_data_2 ) ”
  &&  “ (FrequencyTable ((@sublist Z) (((i + 1 ) - m )) ((i + 1 )) (values)) have_data_2 ) ”
  &&  “ (TableMatchScore need_data_2 have_data_2 ((((matched - retval ) + retval_2 ) - retval_3 ) + retval_4 ) ) ”
  &&  “ (CountedGoodWindows k values b_data (((i + 1 ) - m ) + 1 ) (answer + 1 ) ) ”
  &&  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data_2 )
  **  (IntArray.full ( &( "have" ) ) 1000001 have_data_2 )
) \/
(
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (((((matched - retval ) + retval_2 ) - retval_3 ) + retval_4 ) >= k)) (PreH2 : (retval_4 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0) + 1 )) (((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)))) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH3 : (retval_3 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH4 : (retval_2 = (z_min ((Znth (Znth (i - m ) values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH5 : (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH6 : (i < n)) (PreH7 : (1 <= k)) (PreH8 : (k <= ((@Zlength Z) (b_data)))) (PreH9 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH10 : (((@Zlength Z) (values)) <= 200000)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH13 : (n = ((@Zlength Z) (values)))) (PreH14 : (m = ((@Zlength Z) (b_data)))) (PreH15 : (m <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= matched)) (PreH18 : (matched <= m)) (PreH19 : (0 <= answer)) (PreH20 : (answer <= ((i - m ) + 1 ))) (PreH21 : (FrequencyTable b_data need_data )) (PreH22 : (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data )) (PreH23 : (TableMatchScore need_data have_data matched )) (PreH24 : (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer )),
  TT && emp 
|--
  “ (CountedGoodWindows k values b_data (((i + 1 ) - m ) + 1 ) (answer + 1 ) ) ”
  &&  “ (TableMatchScore need_data ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0) + 1 )) (((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)))) ((((matched - retval ) + retval_2 ) - retval_3 ) + retval_4 ) ) ”
  &&  “ (FrequencyTable ((@sublist Z) (((i + 1 ) - m )) ((i + 1 )) (values)) ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0) + 1 )) (((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)))) ) ”
  &&  “ (((((matched - retval ) + retval_2 ) - retval_3 ) + retval_4 ) <= m) ”
  &&  emp
).

Definition solver_entail_wit_6_1_split_goal_1 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (((((matched - retval ) + retval_2 ) - retval_3 ) + retval_4 ) >= k)) (PreH2 : (retval_4 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0) + 1 )) (((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)))) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH3 : (retval_3 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH4 : (retval_2 = (z_min ((Znth (Znth (i - m ) values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH5 : (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH6 : (i < n)) (PreH7 : (1 <= k)) (PreH8 : (k <= ((@Zlength Z) (b_data)))) (PreH9 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH10 : (((@Zlength Z) (values)) <= 200000)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH13 : (n = ((@Zlength Z) (values)))) (PreH14 : (m = ((@Zlength Z) (b_data)))) (PreH15 : (m <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= matched)) (PreH18 : (matched <= m)) (PreH19 : (0 <= answer)) (PreH20 : (answer <= ((i - m ) + 1 ))) (PreH21 : (FrequencyTable b_data need_data )) (PreH22 : (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data )) (PreH23 : (TableMatchScore need_data have_data matched )) (PreH24 : (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer )),
  (CountedGoodWindows k values b_data (((i + 1 ) - m ) + 1 ) (answer + 1 ) )
.

Definition solver_entail_wit_6_1_split_goal_2 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (((((matched - retval ) + retval_2 ) - retval_3 ) + retval_4 ) >= k)) (PreH2 : (retval_4 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0) + 1 )) (((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)))) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH3 : (retval_3 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH4 : (retval_2 = (z_min ((Znth (Znth (i - m ) values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH5 : (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH6 : (i < n)) (PreH7 : (1 <= k)) (PreH8 : (k <= ((@Zlength Z) (b_data)))) (PreH9 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH10 : (((@Zlength Z) (values)) <= 200000)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH13 : (n = ((@Zlength Z) (values)))) (PreH14 : (m = ((@Zlength Z) (b_data)))) (PreH15 : (m <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= matched)) (PreH18 : (matched <= m)) (PreH19 : (0 <= answer)) (PreH20 : (answer <= ((i - m ) + 1 ))) (PreH21 : (FrequencyTable b_data need_data )) (PreH22 : (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data )) (PreH23 : (TableMatchScore need_data have_data matched )) (PreH24 : (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer )),
  (TableMatchScore need_data ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0) + 1 )) (((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)))) ((((matched - retval ) + retval_2 ) - retval_3 ) + retval_4 ) )
.

Definition solver_entail_wit_6_1_split_goal_3 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (((((matched - retval ) + retval_2 ) - retval_3 ) + retval_4 ) >= k)) (PreH2 : (retval_4 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0) + 1 )) (((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)))) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH3 : (retval_3 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH4 : (retval_2 = (z_min ((Znth (Znth (i - m ) values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH5 : (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH6 : (i < n)) (PreH7 : (1 <= k)) (PreH8 : (k <= ((@Zlength Z) (b_data)))) (PreH9 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH10 : (((@Zlength Z) (values)) <= 200000)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH13 : (n = ((@Zlength Z) (values)))) (PreH14 : (m = ((@Zlength Z) (b_data)))) (PreH15 : (m <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= matched)) (PreH18 : (matched <= m)) (PreH19 : (0 <= answer)) (PreH20 : (answer <= ((i - m ) + 1 ))) (PreH21 : (FrequencyTable b_data need_data )) (PreH22 : (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data )) (PreH23 : (TableMatchScore need_data have_data matched )) (PreH24 : (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer )),
  (FrequencyTable ((@sublist Z) (((i + 1 ) - m )) ((i + 1 )) (values)) ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0) + 1 )) (((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)))) )
.

Definition solver_entail_wit_6_1_split_goal_4 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (((((matched - retval ) + retval_2 ) - retval_3 ) + retval_4 ) >= k)) (PreH2 : (retval_4 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0) + 1 )) (((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)))) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH3 : (retval_3 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH4 : (retval_2 = (z_min ((Znth (Znth (i - m ) values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH5 : (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH6 : (i < n)) (PreH7 : (1 <= k)) (PreH8 : (k <= ((@Zlength Z) (b_data)))) (PreH9 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH10 : (((@Zlength Z) (values)) <= 200000)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH13 : (n = ((@Zlength Z) (values)))) (PreH14 : (m = ((@Zlength Z) (b_data)))) (PreH15 : (m <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= matched)) (PreH18 : (matched <= m)) (PreH19 : (0 <= answer)) (PreH20 : (answer <= ((i - m ) + 1 ))) (PreH21 : (FrequencyTable b_data need_data )) (PreH22 : (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data )) (PreH23 : (TableMatchScore need_data have_data matched )) (PreH24 : (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer )),
  (((((matched - retval ) + retval_2 ) - retval_3 ) + retval_4 ) <= m)
.

Definition solver_entail_wit_6_2 :=
(
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (((((matched - retval ) + retval_2 ) - retval_3 ) + retval_4 ) < k)) (PreH2 : (retval_4 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0) + 1 )) (((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)))) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH3 : (retval_3 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH4 : (retval_2 = (z_min ((Znth (Znth (i - m ) values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH5 : (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH6 : (i < n)) (PreH7 : (1 <= k)) (PreH8 : (k <= ((@Zlength Z) (b_data)))) (PreH9 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH10 : (((@Zlength Z) (values)) <= 200000)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH13 : (n = ((@Zlength Z) (values)))) (PreH14 : (m = ((@Zlength Z) (b_data)))) (PreH15 : (m <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= matched)) (PreH18 : (matched <= m)) (PreH19 : (0 <= answer)) (PreH20 : (answer <= ((i - m ) + 1 ))) (PreH21 : (FrequencyTable b_data need_data )) (PreH22 : (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data )) (PreH23 : (TableMatchScore need_data have_data matched )) (PreH24 : (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer )),
  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0) + 1 )) (((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)))) )
  **  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
|--
  EX (need_data_2: (@list Z))  (have_data_2: (@list Z)) ,
  “ (1 <= k) ”
  &&  “ (k <= ((@Zlength Z) (b_data))) ”
  &&  “ (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (m = ((@Zlength Z) (b_data))) ”
  &&  “ (m <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= ((((matched - retval ) + retval_2 ) - retval_3 ) + retval_4 )) ”
  &&  “ (((((matched - retval ) + retval_2 ) - retval_3 ) + retval_4 ) <= m) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= (((i + 1 ) - m ) + 1 )) ”
  &&  “ (FrequencyTable b_data need_data_2 ) ”
  &&  “ (FrequencyTable ((@sublist Z) (((i + 1 ) - m )) ((i + 1 )) (values)) have_data_2 ) ”
  &&  “ (TableMatchScore need_data_2 have_data_2 ((((matched - retval ) + retval_2 ) - retval_3 ) + retval_4 ) ) ”
  &&  “ (CountedGoodWindows k values b_data (((i + 1 ) - m ) + 1 ) answer ) ”
  &&  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data_2 )
  **  (IntArray.full ( &( "have" ) ) 1000001 have_data_2 )
) \/
(
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (((((matched - retval ) + retval_2 ) - retval_3 ) + retval_4 ) < k)) (PreH2 : (retval_4 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0) + 1 )) (((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)))) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH3 : (retval_3 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH4 : (retval_2 = (z_min ((Znth (Znth (i - m ) values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH5 : (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH6 : (i < n)) (PreH7 : (1 <= k)) (PreH8 : (k <= ((@Zlength Z) (b_data)))) (PreH9 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH10 : (((@Zlength Z) (values)) <= 200000)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH13 : (n = ((@Zlength Z) (values)))) (PreH14 : (m = ((@Zlength Z) (b_data)))) (PreH15 : (m <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= matched)) (PreH18 : (matched <= m)) (PreH19 : (0 <= answer)) (PreH20 : (answer <= ((i - m ) + 1 ))) (PreH21 : (FrequencyTable b_data need_data )) (PreH22 : (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data )) (PreH23 : (TableMatchScore need_data have_data matched )) (PreH24 : (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer )),
  TT && emp 
|--
  “ (CountedGoodWindows k values b_data (((i + 1 ) - m ) + 1 ) answer ) ”
  &&  “ (TableMatchScore need_data ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0) + 1 )) (((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)))) ((((matched - retval ) + retval_2 ) - retval_3 ) + retval_4 ) ) ”
  &&  “ (FrequencyTable ((@sublist Z) (((i + 1 ) - m )) ((i + 1 )) (values)) ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0) + 1 )) (((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)))) ) ”
  &&  “ (0 <= ((((matched - retval ) + retval_2 ) - retval_3 ) + retval_4 )) ”
  &&  emp
).

Definition solver_entail_wit_6_2_split_goal_1 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (((((matched - retval ) + retval_2 ) - retval_3 ) + retval_4 ) < k)) (PreH2 : (retval_4 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0) + 1 )) (((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)))) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH3 : (retval_3 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH4 : (retval_2 = (z_min ((Znth (Znth (i - m ) values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH5 : (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH6 : (i < n)) (PreH7 : (1 <= k)) (PreH8 : (k <= ((@Zlength Z) (b_data)))) (PreH9 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH10 : (((@Zlength Z) (values)) <= 200000)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH13 : (n = ((@Zlength Z) (values)))) (PreH14 : (m = ((@Zlength Z) (b_data)))) (PreH15 : (m <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= matched)) (PreH18 : (matched <= m)) (PreH19 : (0 <= answer)) (PreH20 : (answer <= ((i - m ) + 1 ))) (PreH21 : (FrequencyTable b_data need_data )) (PreH22 : (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data )) (PreH23 : (TableMatchScore need_data have_data matched )) (PreH24 : (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer )),
  (CountedGoodWindows k values b_data (((i + 1 ) - m ) + 1 ) answer )
.

Definition solver_entail_wit_6_2_split_goal_2 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (((((matched - retval ) + retval_2 ) - retval_3 ) + retval_4 ) < k)) (PreH2 : (retval_4 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0) + 1 )) (((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)))) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH3 : (retval_3 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH4 : (retval_2 = (z_min ((Znth (Znth (i - m ) values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH5 : (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH6 : (i < n)) (PreH7 : (1 <= k)) (PreH8 : (k <= ((@Zlength Z) (b_data)))) (PreH9 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH10 : (((@Zlength Z) (values)) <= 200000)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH13 : (n = ((@Zlength Z) (values)))) (PreH14 : (m = ((@Zlength Z) (b_data)))) (PreH15 : (m <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= matched)) (PreH18 : (matched <= m)) (PreH19 : (0 <= answer)) (PreH20 : (answer <= ((i - m ) + 1 ))) (PreH21 : (FrequencyTable b_data need_data )) (PreH22 : (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data )) (PreH23 : (TableMatchScore need_data have_data matched )) (PreH24 : (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer )),
  (TableMatchScore need_data ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0) + 1 )) (((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)))) ((((matched - retval ) + retval_2 ) - retval_3 ) + retval_4 ) )
.

Definition solver_entail_wit_6_2_split_goal_3 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (((((matched - retval ) + retval_2 ) - retval_3 ) + retval_4 ) < k)) (PreH2 : (retval_4 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0) + 1 )) (((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)))) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH3 : (retval_3 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH4 : (retval_2 = (z_min ((Znth (Znth (i - m ) values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH5 : (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH6 : (i < n)) (PreH7 : (1 <= k)) (PreH8 : (k <= ((@Zlength Z) (b_data)))) (PreH9 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH10 : (((@Zlength Z) (values)) <= 200000)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH13 : (n = ((@Zlength Z) (values)))) (PreH14 : (m = ((@Zlength Z) (b_data)))) (PreH15 : (m <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= matched)) (PreH18 : (matched <= m)) (PreH19 : (0 <= answer)) (PreH20 : (answer <= ((i - m ) + 1 ))) (PreH21 : (FrequencyTable b_data need_data )) (PreH22 : (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data )) (PreH23 : (TableMatchScore need_data have_data matched )) (PreH24 : (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer )),
  (FrequencyTable ((@sublist Z) (((i + 1 ) - m )) ((i + 1 )) (values)) ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0) + 1 )) (((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)))) )
.

Definition solver_entail_wit_6_2_split_goal_4 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (((((matched - retval ) + retval_2 ) - retval_3 ) + retval_4 ) < k)) (PreH2 : (retval_4 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0) + 1 )) (((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)))) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH3 : (retval_3 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH4 : (retval_2 = (z_min ((Znth (Znth (i - m ) values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH5 : (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH6 : (i < n)) (PreH7 : (1 <= k)) (PreH8 : (k <= ((@Zlength Z) (b_data)))) (PreH9 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH10 : (((@Zlength Z) (values)) <= 200000)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH13 : (n = ((@Zlength Z) (values)))) (PreH14 : (m = ((@Zlength Z) (b_data)))) (PreH15 : (m <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= matched)) (PreH18 : (matched <= m)) (PreH19 : (0 <= answer)) (PreH20 : (answer <= ((i - m ) + 1 ))) (PreH21 : (FrequencyTable b_data need_data )) (PreH22 : (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data )) (PreH23 : (TableMatchScore need_data have_data matched )) (PreH24 : (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer )),
  (0 <= ((((matched - retval ) + retval_2 ) - retval_3 ) + retval_4 ))
.

Definition solver_entail_wit_7 :=
(
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Z) (b_data)))) (PreH4 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (m = ((@Zlength Z) (b_data)))) (PreH10 : (m <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= matched)) (PreH13 : (matched <= m)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= ((i - m ) + 1 ))) (PreH16 : (FrequencyTable b_data need_data )) (PreH17 : (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data )) (PreH18 : (TableMatchScore need_data have_data matched )) (PreH19 : (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer )),
  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 have_data )
|--
  EX (need_data_2: (@list Z))  (original_have: (@list Z))  (have_data_2: (@list Z)) ,
  “ (1 <= k) ”
  &&  “ (k <= ((@Zlength Z) (b_data))) ”
  &&  “ (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (m = ((@Zlength Z) (b_data))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= matched) ”
  &&  “ (matched <= m) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= ((n - m ) + 1 )) ”
  &&  “ (FrequencyTable b_data need_data_2 ) ”
  &&  “ (FrequencyTable ((@sublist Z) ((n - m )) (n) (values)) original_have ) ”
  &&  “ (ClearedByPrefix original_have values 0 have_data_2 ) ”
  &&  “ (TableMatchScore need_data_2 original_have matched ) ”
  &&  “ (CountedGoodWindows k values b_data ((n - m ) + 1 ) answer ) ”
  &&  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data_2 )
  **  (IntArray.full ( &( "have" ) ) 1000001 have_data_2 )
) \/
(
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Z) (b_data)))) (PreH4 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (m = ((@Zlength Z) (b_data)))) (PreH10 : (m <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= matched)) (PreH13 : (matched <= m)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= ((i - m ) + 1 ))) (PreH16 : (FrequencyTable b_data need_data )) (PreH17 : (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data )) (PreH18 : (TableMatchScore need_data have_data matched )) (PreH19 : (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer )),
  TT && emp 
|--
  EX (original_have: (@list Z)) ,
  “ (0 <= 0) ”
  &&  “ (0 <= ((@Zlength Z) (values))) ”
  &&  “ (answer <= ((((@Zlength Z) (values)) - ((@Zlength Z) (b_data)) ) + 1 )) ”
  &&  “ (FrequencyTable ((@sublist Z) ((((@Zlength Z) (values)) - ((@Zlength Z) (b_data)) )) (((@Zlength Z) (values))) (values)) original_have ) ”
  &&  “ (ClearedByPrefix original_have values 0 have_data ) ”
  &&  “ (TableMatchScore need_data original_have matched ) ”
  &&  “ (CountedGoodWindows k values b_data ((((@Zlength Z) (values)) - ((@Zlength Z) (b_data)) ) + 1 ) answer ) ”
  &&  emp
).

Definition solver_entail_wit_8 :=
(
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (original_have: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Z) (b_data)))) (PreH4 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (m = ((@Zlength Z) (b_data)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= matched)) (PreH13 : (matched <= m)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= ((n - m ) + 1 ))) (PreH16 : (FrequencyTable b_data need_data )) (PreH17 : (FrequencyTable ((@sublist Z) ((n - m )) (n) (values)) original_have )) (PreH18 : (ClearedByPrefix original_have values i have_data )) (PreH19 : (TableMatchScore need_data original_have matched )) (PreH20 : (CountedGoodWindows k values b_data ((n - m ) + 1 ) answer )),
  (IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Z) ((Znth i values 0)) (0) (have_data)) )
  **  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
|--
  EX (need_data_2: (@list Z))  (original_have_2: (@list Z))  (have_data_2: (@list Z)) ,
  “ (1 <= k) ”
  &&  “ (k <= ((@Zlength Z) (b_data))) ”
  &&  “ (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (m = ((@Zlength Z) (b_data))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= matched) ”
  &&  “ (matched <= m) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= ((n - m ) + 1 )) ”
  &&  “ (FrequencyTable b_data need_data_2 ) ”
  &&  “ (FrequencyTable ((@sublist Z) ((n - m )) (n) (values)) original_have_2 ) ”
  &&  “ (ClearedByPrefix original_have_2 values (i + 1 ) have_data_2 ) ”
  &&  “ (TableMatchScore need_data_2 original_have_2 matched ) ”
  &&  “ (CountedGoodWindows k values b_data ((n - m ) + 1 ) answer ) ”
  &&  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data_2 )
  **  (IntArray.full ( &( "have" ) ) 1000001 have_data_2 )
) \/
(
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (m: Z) (k: Z) (need_data: (@list Z)) (original_have: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Z) (b_data)))) (PreH4 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (m = ((@Zlength Z) (b_data)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= matched)) (PreH13 : (matched <= m)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= ((n - m ) + 1 ))) (PreH16 : (FrequencyTable b_data need_data )) (PreH17 : (FrequencyTable ((@sublist Z) ((n - m )) (n) (values)) original_have )) (PreH18 : (ClearedByPrefix original_have values i have_data )) (PreH19 : (TableMatchScore need_data original_have matched )) (PreH20 : (CountedGoodWindows k values b_data ((n - m ) + 1 ) answer )),
  TT && emp 
|--
  EX (original_have_2: (@list Z)) ,
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= ((@Zlength Z) (values))) ”
  &&  “ (FrequencyTable ((@sublist Z) ((((@Zlength Z) (values)) - ((@Zlength Z) (b_data)) )) (((@Zlength Z) (values))) (values)) original_have_2 ) ”
  &&  “ (ClearedByPrefix original_have_2 values (i + 1 ) ((@replace_Znth Z) ((Znth i values 0)) (0) (have_data)) ) ”
  &&  “ (TableMatchScore need_data original_have_2 matched ) ”
  &&  emp
).

Definition solver_entail_wit_9 :=
(
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (original_have: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Z) (b_data)))) (PreH4 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (m = ((@Zlength Z) (b_data)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= matched)) (PreH13 : (matched <= m)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= ((n - m ) + 1 ))) (PreH16 : (FrequencyTable b_data need_data )) (PreH17 : (FrequencyTable ((@sublist Z) ((n - m )) (n) (values)) original_have )) (PreH18 : (ClearedByPrefix original_have values i have_data )) (PreH19 : (TableMatchScore need_data original_have matched )) (PreH20 : (CountedGoodWindows k values b_data ((n - m ) + 1 ) answer )),
  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 have_data )
|--
  EX (original_need: (@list Z))  (need_data_2: (@list Z)) ,
  “ (1 <= k) ”
  &&  “ (k <= ((@Zlength Z) (b_data))) ”
  &&  “ (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (m = ((@Zlength Z) (b_data))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= m) ”
  &&  “ (0 <= matched) ”
  &&  “ (matched <= m) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= ((n - m ) + 1 )) ”
  &&  “ (FrequencyTable b_data original_need ) ”
  &&  “ (ClearedByPrefix original_need b_data 0 need_data_2 ) ”
  &&  “ (CountedGoodWindows k values b_data ((n - m ) + 1 ) answer ) ”
  &&  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data_2 )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Z) (0) (1000001)) )
) \/
(
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (m: Z) (k: Z) (need_data: (@list Z)) (original_have: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Z) (b_data)))) (PreH4 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (m = ((@Zlength Z) (b_data)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= matched)) (PreH13 : (matched <= m)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= ((n - m ) + 1 ))) (PreH16 : (FrequencyTable b_data need_data )) (PreH17 : (FrequencyTable ((@sublist Z) ((n - m )) (n) (values)) original_have )) (PreH18 : (ClearedByPrefix original_have values i have_data )) (PreH19 : (TableMatchScore need_data original_have matched )) (PreH20 : (CountedGoodWindows k values b_data ((n - m ) + 1 ) answer )),
  TT && emp 
|--
  EX (original_need: (@list Z)) ,
  “ (have_data = ((@repeat_Z Z) (0) (1000001))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= ((@Zlength Z) (b_data))) ”
  &&  “ (FrequencyTable b_data original_need ) ”
  &&  “ (ClearedByPrefix original_need b_data 0 need_data ) ”
  &&  emp
).

Definition solver_entail_wit_10 :=
(
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (original_need: (@list Z)) (need_data: (@list Z)) (i: Z) (matched: Z) (answer: Z)  (PreH1 : (i < m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Z) (b_data)))) (PreH4 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (m = ((@Zlength Z) (b_data)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (0 <= matched)) (PreH13 : (matched <= m)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= ((n - m ) + 1 ))) (PreH16 : (FrequencyTable b_data original_need )) (PreH17 : (ClearedByPrefix original_need b_data i need_data )) (PreH18 : (CountedGoodWindows k values b_data ((n - m ) + 1 ) answer )),
  (IntArray.full ( &( "need" ) ) 1000001 ((@replace_Znth Z) ((Znth i b_data 0)) (0) (need_data)) )
  **  (IntArray.full b m b_data )
  **  (IntArray.full a n values )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Z) (0) (1000001)) )
|--
  EX (original_need_2: (@list Z))  (need_data_2: (@list Z)) ,
  “ (1 <= k) ”
  &&  “ (k <= ((@Zlength Z) (b_data))) ”
  &&  “ (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (m = ((@Zlength Z) (b_data))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= m) ”
  &&  “ (0 <= matched) ”
  &&  “ (matched <= m) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= ((n - m ) + 1 )) ”
  &&  “ (FrequencyTable b_data original_need_2 ) ”
  &&  “ (ClearedByPrefix original_need_2 b_data (i + 1 ) need_data_2 ) ”
  &&  “ (CountedGoodWindows k values b_data ((n - m ) + 1 ) answer ) ”
  &&  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data_2 )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Z) (0) (1000001)) )
) \/
(
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (m: Z) (k: Z) (original_need: (@list Z)) (need_data: (@list Z)) (i: Z) (matched: Z) (answer: Z)  (PreH1 : (i < m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Z) (b_data)))) (PreH4 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (m = ((@Zlength Z) (b_data)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (0 <= matched)) (PreH13 : (matched <= m)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= ((n - m ) + 1 ))) (PreH16 : (FrequencyTable b_data original_need )) (PreH17 : (ClearedByPrefix original_need b_data i need_data )) (PreH18 : (CountedGoodWindows k values b_data ((n - m ) + 1 ) answer )),
  TT && emp 
|--
  EX (original_need_2: (@list Z)) ,
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= ((@Zlength Z) (b_data))) ”
  &&  “ (FrequencyTable b_data original_need_2 ) ”
  &&  “ (ClearedByPrefix original_need_2 b_data (i + 1 ) ((@replace_Znth Z) ((Znth i b_data 0)) (0) (need_data)) ) ”
  &&  emp
).

Definition solver_return_wit_1 :=
(
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (original_need: (@list Z)) (need_data: (@list Z)) (i: Z) (matched: Z) (answer: Z)  (PreH1 : (i >= m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Z) (b_data)))) (PreH4 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (m = ((@Zlength Z) (b_data)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (0 <= matched)) (PreH13 : (matched <= m)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= ((n - m ) + 1 ))) (PreH16 : (FrequencyTable b_data original_need )) (PreH17 : (ClearedByPrefix original_need b_data i need_data )) (PreH18 : (CountedGoodWindows k values b_data ((n - m ) + 1 ) answer )),
  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Z) (0) (1000001)) )
|--
  “ (Spec k values b_data answer ) ”
  &&  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 ((@repeat_Z Z) (0) (1000001)) )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Z) (0) (1000001)) )
) \/
(
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (m: Z) (k: Z) (original_need: (@list Z)) (need_data: (@list Z)) (i: Z) (matched: Z) (answer: Z)  (PreH1 : (i >= m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Z) (b_data)))) (PreH4 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (m = ((@Zlength Z) (b_data)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (0 <= matched)) (PreH13 : (matched <= m)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= ((n - m ) + 1 ))) (PreH16 : (FrequencyTable b_data original_need )) (PreH17 : (ClearedByPrefix original_need b_data i need_data )) (PreH18 : (CountedGoodWindows k values b_data ((n - m ) + 1 ) answer )),
  TT && emp 
|--
  “ (Spec k values b_data answer ) ”
  &&  “ (need_data = ((@repeat_Z Z) (0) (1000001))) ”
  &&  emp
).

Definition solver_return_wit_1_split_goal_1 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (m: Z) (k: Z) (original_need: (@list Z)) (need_data: (@list Z)) (i: Z) (matched: Z) (answer: Z)  (PreH1 : (i >= m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Z) (b_data)))) (PreH4 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (m = ((@Zlength Z) (b_data)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (0 <= matched)) (PreH13 : (matched <= m)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= ((n - m ) + 1 ))) (PreH16 : (FrequencyTable b_data original_need )) (PreH17 : (ClearedByPrefix original_need b_data i need_data )) (PreH18 : (CountedGoodWindows k values b_data ((n - m ) + 1 ) answer )),
  (Spec k values b_data answer )
.

Definition solver_return_wit_1_split_goal_2 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (m: Z) (k: Z) (original_need: (@list Z)) (need_data: (@list Z)) (i: Z) (matched: Z) (answer: Z)  (PreH1 : (i >= m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Z) (b_data)))) (PreH4 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (m = ((@Zlength Z) (b_data)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (0 <= matched)) (PreH13 : (matched <= m)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= ((n - m ) + 1 ))) (PreH16 : (FrequencyTable b_data original_need )) (PreH17 : (ClearedByPrefix original_need b_data i need_data )) (PreH18 : (CountedGoodWindows k values b_data ((n - m ) + 1 ) answer )),
  (need_data = ((@repeat_Z Z) (0) (1000001)))
.

Definition solver_partial_solve_wit_1 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (i: Z)  (PreH1 : (i < m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Z) (b_data)))) (PreH4 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (m = ((@Zlength Z) (b_data)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (FrequencyTable ((@sublist Z) (0) (i) (b_data)) need_data )),
  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Z) (0) (1000001)) )
|--
  “ (i < m) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= ((@Zlength Z) (b_data))) ”
  &&  “ (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (m = ((@Zlength Z) (b_data))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (FrequencyTable ((@sublist Z) (0) (i) (b_data)) need_data ) ”
  &&  (((b + (i * sizeof(INT)))) # Int  |-> (Znth i b_data 0))
  **  (IntArray.missing_i b i 0 m b_data )
  **  (IntArray.full a n values )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Z) (0) (1000001)) )
.

Definition solver_partial_solve_wit_2 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (i: Z)  (PreH1 : (i < m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Z) (b_data)))) (PreH4 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (m = ((@Zlength Z) (b_data)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (FrequencyTable ((@sublist Z) (0) (i) (b_data)) need_data )),
  (IntArray.full b m b_data )
  **  (IntArray.full a n values )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Z) (0) (1000001)) )
|--
  “ (i < m) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= ((@Zlength Z) (b_data))) ”
  &&  “ (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (m = ((@Zlength Z) (b_data))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (FrequencyTable ((@sublist Z) (0) (i) (b_data)) need_data ) ”
  &&  (((( &( "need" ) ) + ((Znth i b_data 0) * sizeof(INT)))) # Int  |-> (Znth (Znth i b_data 0) need_data 0))
  **  (IntArray.missing_i ( &( "need" ) ) (Znth i b_data 0) 0 1000001 need_data )
  **  (IntArray.full b m b_data )
  **  (IntArray.full a n values )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Z) (0) (1000001)) )
.

Definition solver_partial_solve_wit_3 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (i: Z)  (PreH1 : (i < m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Z) (b_data)))) (PreH4 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (m = ((@Zlength Z) (b_data)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (FrequencyTable ((@sublist Z) (0) (i) (b_data)) need_data )),
  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full b m b_data )
  **  (IntArray.full a n values )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Z) (0) (1000001)) )
|--
  “ (i < m) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= ((@Zlength Z) (b_data))) ”
  &&  “ (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (m = ((@Zlength Z) (b_data))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (FrequencyTable ((@sublist Z) (0) (i) (b_data)) need_data ) ”
  &&  (((( &( "need" ) ) + ((Znth i b_data 0) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "need" ) ) (Znth i b_data 0) 0 1000001 need_data )
  **  (IntArray.full b m b_data )
  **  (IntArray.full a n values )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Z) (0) (1000001)) )
.

Definition solver_partial_solve_wit_4 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z)  (PreH1 : (i < m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Z) (b_data)))) (PreH4 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (m = ((@Zlength Z) (b_data)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (0 <= matched)) (PreH13 : (matched <= i)) (PreH14 : (answer = 0)) (PreH15 : (FrequencyTable b_data need_data )) (PreH16 : (FrequencyTable ((@sublist Z) (0) (i) (values)) have_data )) (PreH17 : (TableMatchScore need_data have_data matched )),
  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 have_data )
|--
  “ (i < m) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= ((@Zlength Z) (b_data))) ”
  &&  “ (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (m = ((@Zlength Z) (b_data))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (0 <= matched) ”
  &&  “ (matched <= i) ”
  &&  “ (answer = 0) ”
  &&  “ (FrequencyTable b_data need_data ) ”
  &&  “ (FrequencyTable ((@sublist Z) (0) (i) (values)) have_data ) ”
  &&  “ (TableMatchScore need_data have_data matched ) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i values 0))
  **  (IntArray.missing_i a i 0 n values )
  **  (IntArray.full b m b_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 have_data )
.

Definition solver_partial_solve_wit_5 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z)  (PreH1 : (i < m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Z) (b_data)))) (PreH4 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (m = ((@Zlength Z) (b_data)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (0 <= matched)) (PreH13 : (matched <= i)) (PreH14 : (answer = 0)) (PreH15 : (FrequencyTable b_data need_data )) (PreH16 : (FrequencyTable ((@sublist Z) (0) (i) (values)) have_data )) (PreH17 : (TableMatchScore need_data have_data matched )),
  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 have_data )
|--
  “ (i < m) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= ((@Zlength Z) (b_data))) ”
  &&  “ (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (m = ((@Zlength Z) (b_data))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (0 <= matched) ”
  &&  “ (matched <= i) ”
  &&  “ (answer = 0) ”
  &&  “ (FrequencyTable b_data need_data ) ”
  &&  “ (FrequencyTable ((@sublist Z) (0) (i) (values)) have_data ) ”
  &&  “ (TableMatchScore need_data have_data matched ) ”
  &&  (((( &( "have" ) ) + ((Znth i values 0) * sizeof(INT)))) # Int  |-> (Znth (Znth i values 0) have_data 0))
  **  (IntArray.missing_i ( &( "have" ) ) (Znth i values 0) 0 1000001 have_data )
  **  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
.

Definition solver_partial_solve_wit_6 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z)  (PreH1 : (i < m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Z) (b_data)))) (PreH4 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (m = ((@Zlength Z) (b_data)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (0 <= matched)) (PreH13 : (matched <= i)) (PreH14 : (answer = 0)) (PreH15 : (FrequencyTable b_data need_data )) (PreH16 : (FrequencyTable ((@sublist Z) (0) (i) (values)) have_data )) (PreH17 : (TableMatchScore need_data have_data matched )),
  (IntArray.full ( &( "have" ) ) 1000001 have_data )
  **  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
|--
  “ (i < m) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= ((@Zlength Z) (b_data))) ”
  &&  “ (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (m = ((@Zlength Z) (b_data))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (0 <= matched) ”
  &&  “ (matched <= i) ”
  &&  “ (answer = 0) ”
  &&  “ (FrequencyTable b_data need_data ) ”
  &&  “ (FrequencyTable ((@sublist Z) (0) (i) (values)) have_data ) ”
  &&  “ (TableMatchScore need_data have_data matched ) ”
  &&  (((( &( "need" ) ) + ((Znth i values 0) * sizeof(INT)))) # Int  |-> (Znth (Znth i values 0) need_data 0))
  **  (IntArray.missing_i ( &( "need" ) ) (Znth i values 0) 0 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 have_data )
  **  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
.

Definition solver_partial_solve_wit_7 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z)  (PreH1 : (i < m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Z) (b_data)))) (PreH4 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (m = ((@Zlength Z) (b_data)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (0 <= matched)) (PreH13 : (matched <= i)) (PreH14 : (answer = 0)) (PreH15 : (FrequencyTable b_data need_data )) (PreH16 : (FrequencyTable ((@sublist Z) (0) (i) (values)) have_data )) (PreH17 : (TableMatchScore need_data have_data matched )),
  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 have_data )
  **  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
|--
  “ (i < m) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= ((@Zlength Z) (b_data))) ”
  &&  “ (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (m = ((@Zlength Z) (b_data))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (0 <= matched) ”
  &&  “ (matched <= i) ”
  &&  “ (answer = 0) ”
  &&  “ (FrequencyTable b_data need_data ) ”
  &&  “ (FrequencyTable ((@sublist Z) (0) (i) (values)) have_data ) ”
  &&  “ (TableMatchScore need_data have_data matched ) ”
  &&  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 have_data )
  **  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
.

Definition solver_partial_solve_wit_8 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z)  (PreH1 : (retval = (z_min ((Znth (Znth i values 0) have_data 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH2 : (i < m)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Z) (b_data)))) (PreH5 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH6 : (((@Zlength Z) (values)) <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (m = ((@Zlength Z) (b_data)))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : (0 <= matched)) (PreH14 : (matched <= i)) (PreH15 : (answer = 0)) (PreH16 : (FrequencyTable b_data need_data )) (PreH17 : (FrequencyTable ((@sublist Z) (0) (i) (values)) have_data )) (PreH18 : (TableMatchScore need_data have_data matched )),
  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 have_data )
  **  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
|--
  “ (retval = (z_min ((Znth (Znth i values 0) have_data 0)) ((Znth (Znth i values 0) need_data 0)))) ”
  &&  “ (i < m) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= ((@Zlength Z) (b_data))) ”
  &&  “ (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (m = ((@Zlength Z) (b_data))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (0 <= matched) ”
  &&  “ (matched <= i) ”
  &&  “ (answer = 0) ”
  &&  “ (FrequencyTable b_data need_data ) ”
  &&  “ (FrequencyTable ((@sublist Z) (0) (i) (values)) have_data ) ”
  &&  “ (TableMatchScore need_data have_data matched ) ”
  &&  (((( &( "have" ) ) + ((Znth i values 0) * sizeof(INT)))) # Int  |-> (Znth (Znth i values 0) have_data 0))
  **  (IntArray.missing_i ( &( "have" ) ) (Znth i values 0) 0 1000001 have_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
.

Definition solver_partial_solve_wit_9 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z)  (PreH1 : (retval = (z_min ((Znth (Znth i values 0) have_data 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH2 : (i < m)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Z) (b_data)))) (PreH5 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH6 : (((@Zlength Z) (values)) <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (m = ((@Zlength Z) (b_data)))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : (0 <= matched)) (PreH14 : (matched <= i)) (PreH15 : (answer = 0)) (PreH16 : (FrequencyTable b_data need_data )) (PreH17 : (FrequencyTable ((@sublist Z) (0) (i) (values)) have_data )) (PreH18 : (TableMatchScore need_data have_data matched )),
  (IntArray.full ( &( "have" ) ) 1000001 have_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
|--
  “ (retval = (z_min ((Znth (Znth i values 0) have_data 0)) ((Znth (Znth i values 0) need_data 0)))) ”
  &&  “ (i < m) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= ((@Zlength Z) (b_data))) ”
  &&  “ (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (m = ((@Zlength Z) (b_data))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (0 <= matched) ”
  &&  “ (matched <= i) ”
  &&  “ (answer = 0) ”
  &&  “ (FrequencyTable b_data need_data ) ”
  &&  “ (FrequencyTable ((@sublist Z) (0) (i) (values)) have_data ) ”
  &&  “ (TableMatchScore need_data have_data matched ) ”
  &&  (((( &( "have" ) ) + ((Znth i values 0) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "have" ) ) (Znth i values 0) 0 1000001 have_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
.

Definition solver_partial_solve_wit_10 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z)  (PreH1 : (retval = (z_min ((Znth (Znth i values 0) have_data 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH2 : (i < m)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Z) (b_data)))) (PreH5 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH6 : (((@Zlength Z) (values)) <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (m = ((@Zlength Z) (b_data)))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : (0 <= matched)) (PreH14 : (matched <= i)) (PreH15 : (answer = 0)) (PreH16 : (FrequencyTable b_data need_data )) (PreH17 : (FrequencyTable ((@sublist Z) (0) (i) (values)) have_data )) (PreH18 : (TableMatchScore need_data have_data matched )),
  (IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) have_data 0) + 1 )) (have_data)) )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
|--
  “ (retval = (z_min ((Znth (Znth i values 0) have_data 0)) ((Znth (Znth i values 0) need_data 0)))) ”
  &&  “ (i < m) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= ((@Zlength Z) (b_data))) ”
  &&  “ (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (m = ((@Zlength Z) (b_data))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (0 <= matched) ”
  &&  “ (matched <= i) ”
  &&  “ (answer = 0) ”
  &&  “ (FrequencyTable b_data need_data ) ”
  &&  “ (FrequencyTable ((@sublist Z) (0) (i) (values)) have_data ) ”
  &&  “ (TableMatchScore need_data have_data matched ) ”
  &&  (((( &( "have" ) ) + ((Znth i values 0) * sizeof(INT)))) # Int  |-> (Znth (Znth i values 0) ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) have_data 0) + 1 )) (have_data)) 0))
  **  (IntArray.missing_i ( &( "have" ) ) (Znth i values 0) 0 1000001 ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) have_data 0) + 1 )) (have_data)) )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
.

Definition solver_partial_solve_wit_11 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z)  (PreH1 : (retval = (z_min ((Znth (Znth i values 0) have_data 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH2 : (i < m)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Z) (b_data)))) (PreH5 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH6 : (((@Zlength Z) (values)) <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (m = ((@Zlength Z) (b_data)))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : (0 <= matched)) (PreH14 : (matched <= i)) (PreH15 : (answer = 0)) (PreH16 : (FrequencyTable b_data need_data )) (PreH17 : (FrequencyTable ((@sublist Z) (0) (i) (values)) have_data )) (PreH18 : (TableMatchScore need_data have_data matched )),
  (IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) have_data 0) + 1 )) (have_data)) )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
|--
  “ (retval = (z_min ((Znth (Znth i values 0) have_data 0)) ((Znth (Znth i values 0) need_data 0)))) ”
  &&  “ (i < m) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= ((@Zlength Z) (b_data))) ”
  &&  “ (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (m = ((@Zlength Z) (b_data))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (0 <= matched) ”
  &&  “ (matched <= i) ”
  &&  “ (answer = 0) ”
  &&  “ (FrequencyTable b_data need_data ) ”
  &&  “ (FrequencyTable ((@sublist Z) (0) (i) (values)) have_data ) ”
  &&  “ (TableMatchScore need_data have_data matched ) ”
  &&  (((( &( "need" ) ) + ((Znth i values 0) * sizeof(INT)))) # Int  |-> (Znth (Znth i values 0) need_data 0))
  **  (IntArray.missing_i ( &( "need" ) ) (Znth i values 0) 0 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) have_data 0) + 1 )) (have_data)) )
  **  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
.

Definition solver_partial_solve_wit_12 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z)  (PreH1 : (retval = (z_min ((Znth (Znth i values 0) have_data 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH2 : (i < m)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Z) (b_data)))) (PreH5 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH6 : (((@Zlength Z) (values)) <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (m = ((@Zlength Z) (b_data)))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : (0 <= matched)) (PreH14 : (matched <= i)) (PreH15 : (answer = 0)) (PreH16 : (FrequencyTable b_data need_data )) (PreH17 : (FrequencyTable ((@sublist Z) (0) (i) (values)) have_data )) (PreH18 : (TableMatchScore need_data have_data matched )),
  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) have_data 0) + 1 )) (have_data)) )
  **  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
|--
  “ (retval = (z_min ((Znth (Znth i values 0) have_data 0)) ((Znth (Znth i values 0) need_data 0)))) ”
  &&  “ (i < m) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= ((@Zlength Z) (b_data))) ”
  &&  “ (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (m = ((@Zlength Z) (b_data))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (0 <= matched) ”
  &&  “ (matched <= i) ”
  &&  “ (answer = 0) ”
  &&  “ (FrequencyTable b_data need_data ) ”
  &&  “ (FrequencyTable ((@sublist Z) (0) (i) (values)) have_data ) ”
  &&  “ (TableMatchScore need_data have_data matched ) ”
  &&  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) have_data 0) + 1 )) (have_data)) )
  **  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
.

Definition solver_partial_solve_wit_13 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Z) (b_data)))) (PreH4 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (m = ((@Zlength Z) (b_data)))) (PreH10 : (m <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= matched)) (PreH13 : (matched <= m)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= ((i - m ) + 1 ))) (PreH16 : (FrequencyTable b_data need_data )) (PreH17 : (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data )) (PreH18 : (TableMatchScore need_data have_data matched )) (PreH19 : (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer )),
  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 have_data )
|--
  “ (i < n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= ((@Zlength Z) (b_data))) ”
  &&  “ (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (m = ((@Zlength Z) (b_data))) ”
  &&  “ (m <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= matched) ”
  &&  “ (matched <= m) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= ((i - m ) + 1 )) ”
  &&  “ (FrequencyTable b_data need_data ) ”
  &&  “ (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data ) ”
  &&  “ (TableMatchScore need_data have_data matched ) ”
  &&  “ (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer ) ”
  &&  (((a + ((i - m ) * sizeof(INT)))) # Int  |-> (Znth (i - m ) values 0))
  **  (IntArray.missing_i a (i - m ) 0 n values )
  **  (IntArray.full b m b_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 have_data )
.

Definition solver_partial_solve_wit_14 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Z) (b_data)))) (PreH4 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (m = ((@Zlength Z) (b_data)))) (PreH10 : (m <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= matched)) (PreH13 : (matched <= m)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= ((i - m ) + 1 ))) (PreH16 : (FrequencyTable b_data need_data )) (PreH17 : (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data )) (PreH18 : (TableMatchScore need_data have_data matched )) (PreH19 : (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer )),
  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 have_data )
|--
  “ (i < n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= ((@Zlength Z) (b_data))) ”
  &&  “ (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (m = ((@Zlength Z) (b_data))) ”
  &&  “ (m <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= matched) ”
  &&  “ (matched <= m) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= ((i - m ) + 1 )) ”
  &&  “ (FrequencyTable b_data need_data ) ”
  &&  “ (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data ) ”
  &&  “ (TableMatchScore need_data have_data matched ) ”
  &&  “ (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer ) ”
  &&  (((( &( "have" ) ) + ((Znth (i - m ) values 0) * sizeof(INT)))) # Int  |-> (Znth (Znth (i - m ) values 0) have_data 0))
  **  (IntArray.missing_i ( &( "have" ) ) (Znth (i - m ) values 0) 0 1000001 have_data )
  **  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
.

Definition solver_partial_solve_wit_15 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Z) (b_data)))) (PreH4 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (m = ((@Zlength Z) (b_data)))) (PreH10 : (m <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= matched)) (PreH13 : (matched <= m)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= ((i - m ) + 1 ))) (PreH16 : (FrequencyTable b_data need_data )) (PreH17 : (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data )) (PreH18 : (TableMatchScore need_data have_data matched )) (PreH19 : (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer )),
  (IntArray.full ( &( "have" ) ) 1000001 have_data )
  **  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
|--
  “ (i < n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= ((@Zlength Z) (b_data))) ”
  &&  “ (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (m = ((@Zlength Z) (b_data))) ”
  &&  “ (m <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= matched) ”
  &&  “ (matched <= m) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= ((i - m ) + 1 )) ”
  &&  “ (FrequencyTable b_data need_data ) ”
  &&  “ (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data ) ”
  &&  “ (TableMatchScore need_data have_data matched ) ”
  &&  “ (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer ) ”
  &&  (((( &( "need" ) ) + ((Znth (i - m ) values 0) * sizeof(INT)))) # Int  |-> (Znth (Znth (i - m ) values 0) need_data 0))
  **  (IntArray.missing_i ( &( "need" ) ) (Znth (i - m ) values 0) 0 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 have_data )
  **  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
.

Definition solver_partial_solve_wit_16 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Z) (b_data)))) (PreH4 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (m = ((@Zlength Z) (b_data)))) (PreH10 : (m <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= matched)) (PreH13 : (matched <= m)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= ((i - m ) + 1 ))) (PreH16 : (FrequencyTable b_data need_data )) (PreH17 : (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data )) (PreH18 : (TableMatchScore need_data have_data matched )) (PreH19 : (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer )),
  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 have_data )
  **  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
|--
  “ (i < n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= ((@Zlength Z) (b_data))) ”
  &&  “ (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (m = ((@Zlength Z) (b_data))) ”
  &&  “ (m <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= matched) ”
  &&  “ (matched <= m) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= ((i - m ) + 1 )) ”
  &&  “ (FrequencyTable b_data need_data ) ”
  &&  “ (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data ) ”
  &&  “ (TableMatchScore need_data have_data matched ) ”
  &&  “ (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer ) ”
  &&  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 have_data )
  **  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
.

Definition solver_partial_solve_wit_17 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z)  (PreH1 : (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH2 : (i < n)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Z) (b_data)))) (PreH5 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH6 : (((@Zlength Z) (values)) <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (m = ((@Zlength Z) (b_data)))) (PreH11 : (m <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= matched)) (PreH14 : (matched <= m)) (PreH15 : (0 <= answer)) (PreH16 : (answer <= ((i - m ) + 1 ))) (PreH17 : (FrequencyTable b_data need_data )) (PreH18 : (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data )) (PreH19 : (TableMatchScore need_data have_data matched )) (PreH20 : (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer )),
  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 have_data )
  **  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
|--
  “ (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0)))) ”
  &&  “ (i < n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= ((@Zlength Z) (b_data))) ”
  &&  “ (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (m = ((@Zlength Z) (b_data))) ”
  &&  “ (m <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= matched) ”
  &&  “ (matched <= m) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= ((i - m ) + 1 )) ”
  &&  “ (FrequencyTable b_data need_data ) ”
  &&  “ (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data ) ”
  &&  “ (TableMatchScore need_data have_data matched ) ”
  &&  “ (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer ) ”
  &&  (((( &( "have" ) ) + ((Znth (i - m ) values 0) * sizeof(INT)))) # Int  |-> (Znth (Znth (i - m ) values 0) have_data 0))
  **  (IntArray.missing_i ( &( "have" ) ) (Znth (i - m ) values 0) 0 1000001 have_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
.

Definition solver_partial_solve_wit_18 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z)  (PreH1 : (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH2 : (i < n)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Z) (b_data)))) (PreH5 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH6 : (((@Zlength Z) (values)) <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (m = ((@Zlength Z) (b_data)))) (PreH11 : (m <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= matched)) (PreH14 : (matched <= m)) (PreH15 : (0 <= answer)) (PreH16 : (answer <= ((i - m ) + 1 ))) (PreH17 : (FrequencyTable b_data need_data )) (PreH18 : (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data )) (PreH19 : (TableMatchScore need_data have_data matched )) (PreH20 : (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer )),
  (IntArray.full ( &( "have" ) ) 1000001 have_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
|--
  “ (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0)))) ”
  &&  “ (i < n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= ((@Zlength Z) (b_data))) ”
  &&  “ (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (m = ((@Zlength Z) (b_data))) ”
  &&  “ (m <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= matched) ”
  &&  “ (matched <= m) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= ((i - m ) + 1 )) ”
  &&  “ (FrequencyTable b_data need_data ) ”
  &&  “ (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data ) ”
  &&  “ (TableMatchScore need_data have_data matched ) ”
  &&  “ (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer ) ”
  &&  (((( &( "have" ) ) + ((Znth (i - m ) values 0) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "have" ) ) (Znth (i - m ) values 0) 0 1000001 have_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
.

Definition solver_partial_solve_wit_19 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z)  (PreH1 : (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH2 : (i < n)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Z) (b_data)))) (PreH5 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH6 : (((@Zlength Z) (values)) <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (m = ((@Zlength Z) (b_data)))) (PreH11 : (m <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= matched)) (PreH14 : (matched <= m)) (PreH15 : (0 <= answer)) (PreH16 : (answer <= ((i - m ) + 1 ))) (PreH17 : (FrequencyTable b_data need_data )) (PreH18 : (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data )) (PreH19 : (TableMatchScore need_data have_data matched )) (PreH20 : (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer )),
  (IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
|--
  “ (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0)))) ”
  &&  “ (i < n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= ((@Zlength Z) (b_data))) ”
  &&  “ (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (m = ((@Zlength Z) (b_data))) ”
  &&  “ (m <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= matched) ”
  &&  “ (matched <= m) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= ((i - m ) + 1 )) ”
  &&  “ (FrequencyTable b_data need_data ) ”
  &&  “ (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data ) ”
  &&  “ (TableMatchScore need_data have_data matched ) ”
  &&  “ (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer ) ”
  &&  (((( &( "have" ) ) + ((Znth (i - m ) values 0) * sizeof(INT)))) # Int  |-> (Znth (Znth (i - m ) values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0))
  **  (IntArray.missing_i ( &( "have" ) ) (Znth (i - m ) values 0) 0 1000001 ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
.

Definition solver_partial_solve_wit_20 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z)  (PreH1 : (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH2 : (i < n)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Z) (b_data)))) (PreH5 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH6 : (((@Zlength Z) (values)) <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (m = ((@Zlength Z) (b_data)))) (PreH11 : (m <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= matched)) (PreH14 : (matched <= m)) (PreH15 : (0 <= answer)) (PreH16 : (answer <= ((i - m ) + 1 ))) (PreH17 : (FrequencyTable b_data need_data )) (PreH18 : (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data )) (PreH19 : (TableMatchScore need_data have_data matched )) (PreH20 : (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer )),
  (IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
|--
  “ (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0)))) ”
  &&  “ (i < n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= ((@Zlength Z) (b_data))) ”
  &&  “ (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (m = ((@Zlength Z) (b_data))) ”
  &&  “ (m <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= matched) ”
  &&  “ (matched <= m) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= ((i - m ) + 1 )) ”
  &&  “ (FrequencyTable b_data need_data ) ”
  &&  “ (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data ) ”
  &&  “ (TableMatchScore need_data have_data matched ) ”
  &&  “ (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer ) ”
  &&  (((( &( "need" ) ) + ((Znth (i - m ) values 0) * sizeof(INT)))) # Int  |-> (Znth (Znth (i - m ) values 0) need_data 0))
  **  (IntArray.missing_i ( &( "need" ) ) (Znth (i - m ) values 0) 0 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) )
  **  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
.

Definition solver_partial_solve_wit_21 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z)  (PreH1 : (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH2 : (i < n)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Z) (b_data)))) (PreH5 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH6 : (((@Zlength Z) (values)) <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (m = ((@Zlength Z) (b_data)))) (PreH11 : (m <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= matched)) (PreH14 : (matched <= m)) (PreH15 : (0 <= answer)) (PreH16 : (answer <= ((i - m ) + 1 ))) (PreH17 : (FrequencyTable b_data need_data )) (PreH18 : (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data )) (PreH19 : (TableMatchScore need_data have_data matched )) (PreH20 : (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer )),
  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) )
  **  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
|--
  “ (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0)))) ”
  &&  “ (i < n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= ((@Zlength Z) (b_data))) ”
  &&  “ (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (m = ((@Zlength Z) (b_data))) ”
  &&  “ (m <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= matched) ”
  &&  “ (matched <= m) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= ((i - m ) + 1 )) ”
  &&  “ (FrequencyTable b_data need_data ) ”
  &&  “ (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data ) ”
  &&  “ (TableMatchScore need_data have_data matched ) ”
  &&  “ (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer ) ”
  &&  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) )
  **  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
.

Definition solver_partial_solve_wit_22 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (z_min ((Znth (Znth (i - m ) values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH2 : (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= ((@Zlength Z) (b_data)))) (PreH6 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (values)) <= 200000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : (m = ((@Zlength Z) (b_data)))) (PreH12 : (m <= i)) (PreH13 : (i <= n)) (PreH14 : (0 <= matched)) (PreH15 : (matched <= m)) (PreH16 : (0 <= answer)) (PreH17 : (answer <= ((i - m ) + 1 ))) (PreH18 : (FrequencyTable b_data need_data )) (PreH19 : (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data )) (PreH20 : (TableMatchScore need_data have_data matched )) (PreH21 : (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer )),
  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) )
  **  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
|--
  “ (retval_2 = (z_min ((Znth (Znth (i - m ) values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth (i - m ) values 0) need_data 0)))) ”
  &&  “ (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0)))) ”
  &&  “ (i < n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= ((@Zlength Z) (b_data))) ”
  &&  “ (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (m = ((@Zlength Z) (b_data))) ”
  &&  “ (m <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= matched) ”
  &&  “ (matched <= m) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= ((i - m ) + 1 )) ”
  &&  “ (FrequencyTable b_data need_data ) ”
  &&  “ (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data ) ”
  &&  “ (TableMatchScore need_data have_data matched ) ”
  &&  “ (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer ) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i values 0))
  **  (IntArray.missing_i a i 0 n values )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) )
  **  (IntArray.full b m b_data )
.

Definition solver_partial_solve_wit_23 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (z_min ((Znth (Znth (i - m ) values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH2 : (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= ((@Zlength Z) (b_data)))) (PreH6 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (values)) <= 200000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : (m = ((@Zlength Z) (b_data)))) (PreH12 : (m <= i)) (PreH13 : (i <= n)) (PreH14 : (0 <= matched)) (PreH15 : (matched <= m)) (PreH16 : (0 <= answer)) (PreH17 : (answer <= ((i - m ) + 1 ))) (PreH18 : (FrequencyTable b_data need_data )) (PreH19 : (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data )) (PreH20 : (TableMatchScore need_data have_data matched )) (PreH21 : (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer )),
  (IntArray.full a n values )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) )
  **  (IntArray.full b m b_data )
|--
  “ (retval_2 = (z_min ((Znth (Znth (i - m ) values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth (i - m ) values 0) need_data 0)))) ”
  &&  “ (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0)))) ”
  &&  “ (i < n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= ((@Zlength Z) (b_data))) ”
  &&  “ (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (m = ((@Zlength Z) (b_data))) ”
  &&  “ (m <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= matched) ”
  &&  “ (matched <= m) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= ((i - m ) + 1 )) ”
  &&  “ (FrequencyTable b_data need_data ) ”
  &&  “ (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data ) ”
  &&  “ (TableMatchScore need_data have_data matched ) ”
  &&  “ (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer ) ”
  &&  (((( &( "have" ) ) + ((Znth i values 0) * sizeof(INT)))) # Int  |-> (Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0))
  **  (IntArray.missing_i ( &( "have" ) ) (Znth i values 0) 0 1000001 ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) )
  **  (IntArray.full a n values )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full b m b_data )
.

Definition solver_partial_solve_wit_24 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (z_min ((Znth (Znth (i - m ) values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH2 : (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= ((@Zlength Z) (b_data)))) (PreH6 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (values)) <= 200000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : (m = ((@Zlength Z) (b_data)))) (PreH12 : (m <= i)) (PreH13 : (i <= n)) (PreH14 : (0 <= matched)) (PreH15 : (matched <= m)) (PreH16 : (0 <= answer)) (PreH17 : (answer <= ((i - m ) + 1 ))) (PreH18 : (FrequencyTable b_data need_data )) (PreH19 : (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data )) (PreH20 : (TableMatchScore need_data have_data matched )) (PreH21 : (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer )),
  (IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) )
  **  (IntArray.full a n values )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full b m b_data )
|--
  “ (retval_2 = (z_min ((Znth (Znth (i - m ) values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth (i - m ) values 0) need_data 0)))) ”
  &&  “ (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0)))) ”
  &&  “ (i < n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= ((@Zlength Z) (b_data))) ”
  &&  “ (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (m = ((@Zlength Z) (b_data))) ”
  &&  “ (m <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= matched) ”
  &&  “ (matched <= m) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= ((i - m ) + 1 )) ”
  &&  “ (FrequencyTable b_data need_data ) ”
  &&  “ (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data ) ”
  &&  “ (TableMatchScore need_data have_data matched ) ”
  &&  “ (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer ) ”
  &&  (((( &( "need" ) ) + ((Znth i values 0) * sizeof(INT)))) # Int  |-> (Znth (Znth i values 0) need_data 0))
  **  (IntArray.missing_i ( &( "need" ) ) (Znth i values 0) 0 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) )
  **  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
.

Definition solver_partial_solve_wit_25 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (z_min ((Znth (Znth (i - m ) values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH2 : (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= ((@Zlength Z) (b_data)))) (PreH6 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (values)) <= 200000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : (m = ((@Zlength Z) (b_data)))) (PreH12 : (m <= i)) (PreH13 : (i <= n)) (PreH14 : (0 <= matched)) (PreH15 : (matched <= m)) (PreH16 : (0 <= answer)) (PreH17 : (answer <= ((i - m ) + 1 ))) (PreH18 : (FrequencyTable b_data need_data )) (PreH19 : (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data )) (PreH20 : (TableMatchScore need_data have_data matched )) (PreH21 : (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer )),
  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) )
  **  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
|--
  “ (retval_2 = (z_min ((Znth (Znth (i - m ) values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth (i - m ) values 0) need_data 0)))) ”
  &&  “ (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0)))) ”
  &&  “ (i < n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= ((@Zlength Z) (b_data))) ”
  &&  “ (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (m = ((@Zlength Z) (b_data))) ”
  &&  “ (m <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= matched) ”
  &&  “ (matched <= m) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= ((i - m ) + 1 )) ”
  &&  “ (FrequencyTable b_data need_data ) ”
  &&  “ (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data ) ”
  &&  “ (TableMatchScore need_data have_data matched ) ”
  &&  “ (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer ) ”
  &&  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) )
  **  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
.

Definition solver_partial_solve_wit_26 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH2 : (retval_2 = (z_min ((Znth (Znth (i - m ) values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH3 : (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH4 : (i < n)) (PreH5 : (1 <= k)) (PreH6 : (k <= ((@Zlength Z) (b_data)))) (PreH7 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH8 : (((@Zlength Z) (values)) <= 200000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : (m = ((@Zlength Z) (b_data)))) (PreH13 : (m <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= matched)) (PreH16 : (matched <= m)) (PreH17 : (0 <= answer)) (PreH18 : (answer <= ((i - m ) + 1 ))) (PreH19 : (FrequencyTable b_data need_data )) (PreH20 : (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data )) (PreH21 : (TableMatchScore need_data have_data matched )) (PreH22 : (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer )),
  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) )
  **  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
|--
  “ (retval_3 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth i values 0) need_data 0)))) ”
  &&  “ (retval_2 = (z_min ((Znth (Znth (i - m ) values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth (i - m ) values 0) need_data 0)))) ”
  &&  “ (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0)))) ”
  &&  “ (i < n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= ((@Zlength Z) (b_data))) ”
  &&  “ (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (m = ((@Zlength Z) (b_data))) ”
  &&  “ (m <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= matched) ”
  &&  “ (matched <= m) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= ((i - m ) + 1 )) ”
  &&  “ (FrequencyTable b_data need_data ) ”
  &&  “ (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data ) ”
  &&  “ (TableMatchScore need_data have_data matched ) ”
  &&  “ (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer ) ”
  &&  (((( &( "have" ) ) + ((Znth i values 0) * sizeof(INT)))) # Int  |-> (Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0))
  **  (IntArray.missing_i ( &( "have" ) ) (Znth i values 0) 0 1000001 ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
.

Definition solver_partial_solve_wit_27 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH2 : (retval_2 = (z_min ((Znth (Znth (i - m ) values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH3 : (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH4 : (i < n)) (PreH5 : (1 <= k)) (PreH6 : (k <= ((@Zlength Z) (b_data)))) (PreH7 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH8 : (((@Zlength Z) (values)) <= 200000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : (m = ((@Zlength Z) (b_data)))) (PreH13 : (m <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= matched)) (PreH16 : (matched <= m)) (PreH17 : (0 <= answer)) (PreH18 : (answer <= ((i - m ) + 1 ))) (PreH19 : (FrequencyTable b_data need_data )) (PreH20 : (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data )) (PreH21 : (TableMatchScore need_data have_data matched )) (PreH22 : (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer )),
  (IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
|--
  “ (retval_3 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth i values 0) need_data 0)))) ”
  &&  “ (retval_2 = (z_min ((Znth (Znth (i - m ) values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth (i - m ) values 0) need_data 0)))) ”
  &&  “ (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0)))) ”
  &&  “ (i < n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= ((@Zlength Z) (b_data))) ”
  &&  “ (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (m = ((@Zlength Z) (b_data))) ”
  &&  “ (m <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= matched) ”
  &&  “ (matched <= m) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= ((i - m ) + 1 )) ”
  &&  “ (FrequencyTable b_data need_data ) ”
  &&  “ (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data ) ”
  &&  “ (TableMatchScore need_data have_data matched ) ”
  &&  “ (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer ) ”
  &&  (((( &( "have" ) ) + ((Znth i values 0) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "have" ) ) (Znth i values 0) 0 1000001 ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
.

Definition solver_partial_solve_wit_28 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH2 : (retval_2 = (z_min ((Znth (Znth (i - m ) values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH3 : (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH4 : (i < n)) (PreH5 : (1 <= k)) (PreH6 : (k <= ((@Zlength Z) (b_data)))) (PreH7 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH8 : (((@Zlength Z) (values)) <= 200000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : (m = ((@Zlength Z) (b_data)))) (PreH13 : (m <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= matched)) (PreH16 : (matched <= m)) (PreH17 : (0 <= answer)) (PreH18 : (answer <= ((i - m ) + 1 ))) (PreH19 : (FrequencyTable b_data need_data )) (PreH20 : (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data )) (PreH21 : (TableMatchScore need_data have_data matched )) (PreH22 : (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer )),
  (IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0) + 1 )) (((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)))) )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
|--
  “ (retval_3 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth i values 0) need_data 0)))) ”
  &&  “ (retval_2 = (z_min ((Znth (Znth (i - m ) values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth (i - m ) values 0) need_data 0)))) ”
  &&  “ (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0)))) ”
  &&  “ (i < n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= ((@Zlength Z) (b_data))) ”
  &&  “ (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (m = ((@Zlength Z) (b_data))) ”
  &&  “ (m <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= matched) ”
  &&  “ (matched <= m) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= ((i - m ) + 1 )) ”
  &&  “ (FrequencyTable b_data need_data ) ”
  &&  “ (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data ) ”
  &&  “ (TableMatchScore need_data have_data matched ) ”
  &&  “ (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer ) ”
  &&  (((( &( "have" ) ) + ((Znth i values 0) * sizeof(INT)))) # Int  |-> (Znth (Znth i values 0) ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0) + 1 )) (((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)))) 0))
  **  (IntArray.missing_i ( &( "have" ) ) (Znth i values 0) 0 1000001 ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0) + 1 )) (((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)))) )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
.

Definition solver_partial_solve_wit_29 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH2 : (retval_2 = (z_min ((Znth (Znth (i - m ) values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH3 : (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH4 : (i < n)) (PreH5 : (1 <= k)) (PreH6 : (k <= ((@Zlength Z) (b_data)))) (PreH7 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH8 : (((@Zlength Z) (values)) <= 200000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : (m = ((@Zlength Z) (b_data)))) (PreH13 : (m <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= matched)) (PreH16 : (matched <= m)) (PreH17 : (0 <= answer)) (PreH18 : (answer <= ((i - m ) + 1 ))) (PreH19 : (FrequencyTable b_data need_data )) (PreH20 : (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data )) (PreH21 : (TableMatchScore need_data have_data matched )) (PreH22 : (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer )),
  (IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0) + 1 )) (((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)))) )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
|--
  “ (retval_3 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth i values 0) need_data 0)))) ”
  &&  “ (retval_2 = (z_min ((Znth (Znth (i - m ) values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth (i - m ) values 0) need_data 0)))) ”
  &&  “ (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0)))) ”
  &&  “ (i < n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= ((@Zlength Z) (b_data))) ”
  &&  “ (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (m = ((@Zlength Z) (b_data))) ”
  &&  “ (m <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= matched) ”
  &&  “ (matched <= m) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= ((i - m ) + 1 )) ”
  &&  “ (FrequencyTable b_data need_data ) ”
  &&  “ (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data ) ”
  &&  “ (TableMatchScore need_data have_data matched ) ”
  &&  “ (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer ) ”
  &&  (((( &( "need" ) ) + ((Znth i values 0) * sizeof(INT)))) # Int  |-> (Znth (Znth i values 0) need_data 0))
  **  (IntArray.missing_i ( &( "need" ) ) (Znth i values 0) 0 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0) + 1 )) (((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)))) )
  **  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
.

Definition solver_partial_solve_wit_30 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth i values 0) need_data 0))))) (PreH2 : (retval_2 = (z_min ((Znth (Znth (i - m ) values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH3 : (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0))))) (PreH4 : (i < n)) (PreH5 : (1 <= k)) (PreH6 : (k <= ((@Zlength Z) (b_data)))) (PreH7 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH8 : (((@Zlength Z) (values)) <= 200000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : (m = ((@Zlength Z) (b_data)))) (PreH13 : (m <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= matched)) (PreH16 : (matched <= m)) (PreH17 : (0 <= answer)) (PreH18 : (answer <= ((i - m ) + 1 ))) (PreH19 : (FrequencyTable b_data need_data )) (PreH20 : (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data )) (PreH21 : (TableMatchScore need_data have_data matched )) (PreH22 : (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer )),
  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0) + 1 )) (((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)))) )
  **  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
|--
  “ (retval_3 = (z_min ((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth i values 0) need_data 0)))) ”
  &&  “ (retval_2 = (z_min ((Znth (Znth (i - m ) values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0)) ((Znth (Znth (i - m ) values 0) need_data 0)))) ”
  &&  “ (retval = (z_min ((Znth (Znth (i - m ) values 0) have_data 0)) ((Znth (Znth (i - m ) values 0) need_data 0)))) ”
  &&  “ (i < n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= ((@Zlength Z) (b_data))) ”
  &&  “ (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (m = ((@Zlength Z) (b_data))) ”
  &&  “ (m <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= matched) ”
  &&  “ (matched <= m) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= ((i - m ) + 1 )) ”
  &&  “ (FrequencyTable b_data need_data ) ”
  &&  “ (FrequencyTable ((@sublist Z) ((i - m )) (i) (values)) have_data ) ”
  &&  “ (TableMatchScore need_data have_data matched ) ”
  &&  “ (CountedGoodWindows k values b_data ((i - m ) + 1 ) answer ) ”
  &&  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) ((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)) 0) + 1 )) (((@replace_Znth Z) ((Znth (i - m ) values 0)) (((Znth (Znth (i - m ) values 0) have_data 0) - 1 )) (have_data)))) )
  **  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
.

Definition solver_partial_solve_wit_31 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (original_have: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Z) (b_data)))) (PreH4 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (m = ((@Zlength Z) (b_data)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= matched)) (PreH13 : (matched <= m)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= ((n - m ) + 1 ))) (PreH16 : (FrequencyTable b_data need_data )) (PreH17 : (FrequencyTable ((@sublist Z) ((n - m )) (n) (values)) original_have )) (PreH18 : (ClearedByPrefix original_have values i have_data )) (PreH19 : (TableMatchScore need_data original_have matched )) (PreH20 : (CountedGoodWindows k values b_data ((n - m ) + 1 ) answer )),
  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 have_data )
|--
  “ (i < n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= ((@Zlength Z) (b_data))) ”
  &&  “ (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (m = ((@Zlength Z) (b_data))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= matched) ”
  &&  “ (matched <= m) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= ((n - m ) + 1 )) ”
  &&  “ (FrequencyTable b_data need_data ) ”
  &&  “ (FrequencyTable ((@sublist Z) ((n - m )) (n) (values)) original_have ) ”
  &&  “ (ClearedByPrefix original_have values i have_data ) ”
  &&  “ (TableMatchScore need_data original_have matched ) ”
  &&  “ (CountedGoodWindows k values b_data ((n - m ) + 1 ) answer ) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i values 0))
  **  (IntArray.missing_i a i 0 n values )
  **  (IntArray.full b m b_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 have_data )
.

Definition solver_partial_solve_wit_32 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (need_data: (@list Z)) (original_have: (@list Z)) (have_data: (@list Z)) (i: Z) (matched: Z) (answer: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Z) (b_data)))) (PreH4 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (m = ((@Zlength Z) (b_data)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= matched)) (PreH13 : (matched <= m)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= ((n - m ) + 1 ))) (PreH16 : (FrequencyTable b_data need_data )) (PreH17 : (FrequencyTable ((@sublist Z) ((n - m )) (n) (values)) original_have )) (PreH18 : (ClearedByPrefix original_have values i have_data )) (PreH19 : (TableMatchScore need_data original_have matched )) (PreH20 : (CountedGoodWindows k values b_data ((n - m ) + 1 ) answer )),
  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 have_data )
|--
  “ (i < n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= ((@Zlength Z) (b_data))) ”
  &&  “ (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (m = ((@Zlength Z) (b_data))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= matched) ”
  &&  “ (matched <= m) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= ((n - m ) + 1 )) ”
  &&  “ (FrequencyTable b_data need_data ) ”
  &&  “ (FrequencyTable ((@sublist Z) ((n - m )) (n) (values)) original_have ) ”
  &&  “ (ClearedByPrefix original_have values i have_data ) ”
  &&  “ (TableMatchScore need_data original_have matched ) ”
  &&  “ (CountedGoodWindows k values b_data ((n - m ) + 1 ) answer ) ”
  &&  (((( &( "have" ) ) + ((Znth i values 0) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "have" ) ) (Znth i values 0) 0 1000001 have_data )
  **  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
.

Definition solver_partial_solve_wit_33 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (original_need: (@list Z)) (need_data: (@list Z)) (i: Z) (matched: Z) (answer: Z)  (PreH1 : (i < m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Z) (b_data)))) (PreH4 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (m = ((@Zlength Z) (b_data)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (0 <= matched)) (PreH13 : (matched <= m)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= ((n - m ) + 1 ))) (PreH16 : (FrequencyTable b_data original_need )) (PreH17 : (ClearedByPrefix original_need b_data i need_data )) (PreH18 : (CountedGoodWindows k values b_data ((n - m ) + 1 ) answer )),
  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Z) (0) (1000001)) )
|--
  “ (i < m) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= ((@Zlength Z) (b_data))) ”
  &&  “ (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (m = ((@Zlength Z) (b_data))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (0 <= matched) ”
  &&  “ (matched <= m) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= ((n - m ) + 1 )) ”
  &&  “ (FrequencyTable b_data original_need ) ”
  &&  “ (ClearedByPrefix original_need b_data i need_data ) ”
  &&  “ (CountedGoodWindows k values b_data ((n - m ) + 1 ) answer ) ”
  &&  (((b + (i * sizeof(INT)))) # Int  |-> (Znth i b_data 0))
  **  (IntArray.missing_i b i 0 m b_data )
  **  (IntArray.full a n values )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Z) (0) (1000001)) )
.

Definition solver_partial_solve_wit_34 :=
forall (values: (@list Z)) (b_data: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (k: Z) (original_need: (@list Z)) (need_data: (@list Z)) (i: Z) (matched: Z) (answer: Z)  (PreH1 : (i < m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Z) (b_data)))) (PreH4 : (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (m = ((@Zlength Z) (b_data)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (0 <= matched)) (PreH13 : (matched <= m)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= ((n - m ) + 1 ))) (PreH16 : (FrequencyTable b_data original_need )) (PreH17 : (ClearedByPrefix original_need b_data i need_data )) (PreH18 : (CountedGoodWindows k values b_data ((n - m ) + 1 ) answer )),
  (IntArray.full b m b_data )
  **  (IntArray.full a n values )
  **  (IntArray.full ( &( "need" ) ) 1000001 need_data )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Z) (0) (1000001)) )
|--
  “ (i < m) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= ((@Zlength Z) (b_data))) ”
  &&  “ (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (values)))) -> ((1 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth j b_data 0)) /\ ((Znth j b_data 0) <= 1000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (m = ((@Zlength Z) (b_data))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (0 <= matched) ”
  &&  “ (matched <= m) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= ((n - m ) + 1 )) ”
  &&  “ (FrequencyTable b_data original_need ) ”
  &&  “ (ClearedByPrefix original_need b_data i need_data ) ”
  &&  “ (CountedGoodWindows k values b_data ((n - m ) + 1 ) answer ) ”
  &&  (((( &( "need" ) ) + ((Znth i b_data 0) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "need" ) ) (Znth i b_data 0) 0 1000001 need_data )
  **  (IntArray.full b m b_data )
  **  (IntArray.full a n values )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Z) (0) (1000001)) )
.

Module Type VC_Correct.


Axiom proof_of_minimum_return_wit_1 : minimum_return_wit_1.
Axiom proof_of_minimum_return_wit_2 : minimum_return_wit_2.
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
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Axiom proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Axiom proof_of_solver_entail_wit_5_1 : solver_entail_wit_5_1.
Axiom proof_of_solver_entail_wit_5_2 : solver_entail_wit_5_2.
Axiom proof_of_solver_entail_wit_6_1 : solver_entail_wit_6_1.
Axiom proof_of_solver_entail_wit_6_2 : solver_entail_wit_6_2.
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

End VC_Correct.
