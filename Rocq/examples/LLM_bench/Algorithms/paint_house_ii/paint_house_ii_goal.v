From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_lib.
Local Open Scope sac.
From SimpleC.Verification Require Import int_ptr_array2_strategy_goal.
From SimpleC.Verification Require Import int_ptr_array2_strategy_proof.

Module Specs.
Module paint_house_ii.
Definition default : naive_C_Rules.Spec ([ *  * i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (costs_l: (@list (@list Z))),
HoareFun ([ *  * i32; i32; i32], i32)%ctype
  (fun '((_ as costs), ((_ as n), (_ as k))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 1000) ”
  &&  “ ((n * k ) <= 1000000) ”
  &&  “ (((@Zlength (@list Z)) (costs_l)) = n) ”
  &&  “ ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) ) ”
  &&  “ ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l ) ”
  &&  “ ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l ) ”
  &&  (IntPtrArray2.full costs n costs_l )))
  (fun '((_ as costs), ((_ as n), (_ as k))) retval =>
  (“ (PaintHouseIIOptimalCost costs_l n k retval ) ”
  &&  (IntPtrArray2.full costs n costs_l )))
  F.
End paint_house_ii.
End Specs.

Module FnPtrSpec.
Module paint_house_ii.
Definition default : Assertion :=
  func_ptr_spec ( &( "paint_house_ii" ) ) Specs.paint_house_ii.default.
End paint_house_ii.
End FnPtrSpec.

(*----- Function paint_house_ii -----*)

Definition paint_house_ii_safety_wit_1 :=
forall (costs_l: (@list (@list Z))) (costs: Z) (n: Z) (k: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (2 <= k)) (PreH4 : (k <= 1000)) (PreH5 : ((n * k ) <= 1000000)) (PreH6 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH7 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH8 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH9 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )),
  ((( &( "min1" ) )) # Int  |->_)
  **  ((( &( "costs" ) )) # Ptr  |-> costs)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntPtrArray2.full costs n costs_l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition paint_house_ii_safety_wit_2 :=
forall (costs_l: (@list (@list Z))) (costs: Z) (n: Z) (k: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (2 <= k)) (PreH4 : (k <= 1000)) (PreH5 : ((n * k ) <= 1000000)) (PreH6 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH7 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH8 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH9 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )),
  ((( &( "min2" ) )) # Int  |->_)
  **  ((( &( "min1" ) )) # Int  |-> 0)
  **  ((( &( "costs" ) )) # Ptr  |-> costs)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntPtrArray2.full costs n costs_l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition paint_house_ii_safety_wit_3 :=
forall (costs_l: (@list (@list Z))) (costs: Z) (n: Z) (k: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (2 <= k)) (PreH4 : (k <= 1000)) (PreH5 : ((n * k ) <= 1000000)) (PreH6 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH7 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH8 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH9 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )),
  ((( &( "min1_color" ) )) # Int  |->_)
  **  ((( &( "min2" ) )) # Int  |-> 0)
  **  ((( &( "min1" ) )) # Int  |-> 0)
  **  ((( &( "costs" ) )) # Ptr  |-> costs)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntPtrArray2.full costs n costs_l )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition paint_house_ii_safety_wit_4 :=
forall (costs_l: (@list (@list Z))) (costs: Z) (n: Z) (k: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (2 <= k)) (PreH4 : (k <= 1000)) (PreH5 : ((n * k ) <= 1000000)) (PreH6 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH7 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH8 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH9 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )),
  ((( &( "min1_color" ) )) # Int  |->_)
  **  ((( &( "min2" ) )) # Int  |-> 0)
  **  ((( &( "min1" ) )) # Int  |-> 0)
  **  ((( &( "costs" ) )) # Ptr  |-> costs)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntPtrArray2.full costs n costs_l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition paint_house_ii_safety_wit_5 :=
forall (costs_l: (@list (@list Z))) (costs: Z) (n: Z) (k: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (2 <= k)) (PreH4 : (k <= 1000)) (PreH5 : ((n * k ) <= 1000000)) (PreH6 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH7 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH8 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH9 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "min1_color" ) )) # Int  |-> (-1))
  **  ((( &( "min2" ) )) # Int  |-> 0)
  **  ((( &( "min1" ) )) # Int  |-> 0)
  **  ((( &( "costs" ) )) # Ptr  |-> costs)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntPtrArray2.full costs n costs_l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition paint_house_ii_safety_wit_6 :=
forall (costs_l: (@list (@list Z))) (costs: Z) (n: Z) (k: Z) (i: Z) (min1_color: Z) (min1: Z) (min2: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 1000)) (PreH6 : ((n * k ) <= 1000000)) (PreH7 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH8 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH9 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH10 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : ((-1) <= min1_color)) (PreH14 : (min1_color < k)) (PreH15 : (0 <= min1)) (PreH16 : (min1 <= 1000000000)) (PreH17 : (0 <= min2)) (PreH18 : (min2 <= 1000000000)) (PreH19 : (0 <= i)) (PreH20 : (i <= n)) (PreH21 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color )),
  ((( &( "new_min1" ) )) # Int  |->_)
  **  ((( &( "costs" ) )) # Ptr  |-> costs)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "min1_color" ) )) # Int  |-> min1_color)
  **  ((( &( "min1" ) )) # Int  |-> min1)
  **  ((( &( "min2" ) )) # Int  |-> min2)
  **  (IntPtrArray2.full costs n costs_l )
|--
  “ (1000000000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000000000) ”
.

Definition paint_house_ii_safety_wit_7 :=
forall (costs_l: (@list (@list Z))) (costs: Z) (n: Z) (k: Z) (i: Z) (min1_color: Z) (min1: Z) (min2: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 1000)) (PreH6 : ((n * k ) <= 1000000)) (PreH7 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH8 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH9 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH10 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : ((-1) <= min1_color)) (PreH14 : (min1_color < k)) (PreH15 : (0 <= min1)) (PreH16 : (min1 <= 1000000000)) (PreH17 : (0 <= min2)) (PreH18 : (min2 <= 1000000000)) (PreH19 : (0 <= i)) (PreH20 : (i <= n)) (PreH21 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color )),
  ((( &( "new_min2" ) )) # Int  |->_)
  **  ((( &( "new_min1" ) )) # Int  |-> 1000000000)
  **  ((( &( "costs" ) )) # Ptr  |-> costs)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "min1_color" ) )) # Int  |-> min1_color)
  **  ((( &( "min1" ) )) # Int  |-> min1)
  **  ((( &( "min2" ) )) # Int  |-> min2)
  **  (IntPtrArray2.full costs n costs_l )
|--
  “ (1000000000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000000000) ”
.

Definition paint_house_ii_safety_wit_8 :=
forall (costs_l: (@list (@list Z))) (costs: Z) (n: Z) (k: Z) (i: Z) (min1_color: Z) (min1: Z) (min2: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 1000)) (PreH6 : ((n * k ) <= 1000000)) (PreH7 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH8 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH9 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH10 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : ((-1) <= min1_color)) (PreH14 : (min1_color < k)) (PreH15 : (0 <= min1)) (PreH16 : (min1 <= 1000000000)) (PreH17 : (0 <= min2)) (PreH18 : (min2 <= 1000000000)) (PreH19 : (0 <= i)) (PreH20 : (i <= n)) (PreH21 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color )),
  ((( &( "new_min1_color" ) )) # Int  |->_)
  **  ((( &( "new_min2" ) )) # Int  |-> 1000000000)
  **  ((( &( "new_min1" ) )) # Int  |-> 1000000000)
  **  ((( &( "costs" ) )) # Ptr  |-> costs)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "min1_color" ) )) # Int  |-> min1_color)
  **  ((( &( "min1" ) )) # Int  |-> min1)
  **  ((( &( "min2" ) )) # Int  |-> min2)
  **  (IntPtrArray2.full costs n costs_l )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition paint_house_ii_safety_wit_9 :=
forall (costs_l: (@list (@list Z))) (costs: Z) (n: Z) (k: Z) (i: Z) (min1_color: Z) (min1: Z) (min2: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 1000)) (PreH6 : ((n * k ) <= 1000000)) (PreH7 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH8 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH9 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH10 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : ((-1) <= min1_color)) (PreH14 : (min1_color < k)) (PreH15 : (0 <= min1)) (PreH16 : (min1 <= 1000000000)) (PreH17 : (0 <= min2)) (PreH18 : (min2 <= 1000000000)) (PreH19 : (0 <= i)) (PreH20 : (i <= n)) (PreH21 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color )),
  ((( &( "new_min1_color" ) )) # Int  |->_)
  **  ((( &( "new_min2" ) )) # Int  |-> 1000000000)
  **  ((( &( "new_min1" ) )) # Int  |-> 1000000000)
  **  ((( &( "costs" ) )) # Ptr  |-> costs)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "min1_color" ) )) # Int  |-> min1_color)
  **  ((( &( "min1" ) )) # Int  |-> min1)
  **  ((( &( "min2" ) )) # Int  |-> min2)
  **  (IntPtrArray2.full costs n costs_l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition paint_house_ii_safety_wit_10 :=
forall (costs_l: (@list (@list Z))) (costs: Z) (n: Z) (k: Z) (i: Z) (min1_color: Z) (min1: Z) (min2: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 1000)) (PreH6 : ((n * k ) <= 1000000)) (PreH7 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH8 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH9 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH10 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : ((-1) <= min1_color)) (PreH14 : (min1_color < k)) (PreH15 : (0 <= min1)) (PreH16 : (min1 <= 1000000000)) (PreH17 : (0 <= min2)) (PreH18 : (min2 <= 1000000000)) (PreH19 : (0 <= i)) (PreH20 : (i <= n)) (PreH21 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color )),
  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "new_min1_color" ) )) # Int  |-> (-1))
  **  ((( &( "new_min2" ) )) # Int  |-> 1000000000)
  **  ((( &( "new_min1" ) )) # Int  |-> 1000000000)
  **  ((( &( "costs" ) )) # Ptr  |-> costs)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "min1_color" ) )) # Int  |-> min1_color)
  **  ((( &( "min1" ) )) # Int  |-> min1)
  **  ((( &( "min2" ) )) # Int  |-> min2)
  **  (IntPtrArray2.full costs n costs_l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition paint_house_ii_safety_wit_11 :=
forall (costs_l: (@list (@list Z))) (costs: Z) (n: Z) (k: Z) (row_ptr: Z) (i: Z) (c: Z) (prev: Z) (min1_color: Z) (min2: Z) (min1: Z) (new_min1_color: Z) (new_min2: Z) (new_min1: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (2 <= k)) (PreH4 : (k <= 1000)) (PreH5 : ((n * k ) <= 1000000)) (PreH6 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH7 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH8 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH9 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )) (PreH10 : (((@Zlength Z) ((Znth i costs_l inhabitant))) = k)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= c)) (PreH14 : (c < k)) (PreH15 : (0 <= prev)) (PreH16 : (prev <= 1000000000)) (PreH17 : (0 <= (Znth c (Znth i costs_l inhabitant) 0))) (PreH18 : ((Znth c (Znth i costs_l inhabitant) 0) <= 10000)) (PreH19 : ((prev + (Znth c (Znth i costs_l inhabitant) 0) ) <= 1000000000)) (PreH20 : (PaintHouseIIPrevSelection min1 min2 min1_color c prev )) (PreH21 : (0 <= i)) (PreH22 : (i <= n)) (PreH23 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color )) (PreH24 : (0 <= i)) (PreH25 : (i < n)) (PreH26 : (0 <= c)) (PreH27 : (c <= k)) (PreH28 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color )),
  (IntArray.full row_ptr ((@Zlength Z) ((Znth i costs_l inhabitant))) (Znth i costs_l inhabitant) )
  **  ((( &( "total" ) )) # Int  |->_)
  **  ((( &( "costs" ) )) # Ptr  |-> costs)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "prev" ) )) # Int  |-> prev)
  **  ((( &( "min1_color" ) )) # Int  |-> min1_color)
  **  ((( &( "min2" ) )) # Int  |-> min2)
  **  ((( &( "min1" ) )) # Int  |-> min1)
  **  ((( &( "new_min1_color" ) )) # Int  |-> new_min1_color)
  **  ((( &( "new_min2" ) )) # Int  |-> new_min2)
  **  ((( &( "new_min1" ) )) # Int  |-> new_min1)
  **  (IntPtrArray2.missing_i costs n i row_ptr costs_l )
  **  (((costs + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  “ ((prev + (Znth c (Znth i costs_l inhabitant) 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (prev + (Znth c (Znth i costs_l inhabitant) 0) )) ”
.

Definition paint_house_ii_safety_wit_12 :=
forall (costs_l: (@list (@list Z))) (costs: Z) (n: Z) (k: Z) (row_ptr: Z) (i: Z) (c: Z) (prev: Z) (total: Z) (min1_color: Z) (min2: Z) (min1: Z) (new_min1_color: Z) (new_min1: Z) (new_min2: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (2 <= k)) (PreH4 : (k <= 1000)) (PreH5 : ((n * k ) <= 1000000)) (PreH6 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH7 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH8 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH9 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )) (PreH10 : (((@Zlength Z) ((Znth i costs_l inhabitant))) = k)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= c)) (PreH14 : (c < k)) (PreH15 : (0 <= prev)) (PreH16 : (prev <= 1000000000)) (PreH17 : (0 <= total)) (PreH18 : (total <= 1000000000)) (PreH19 : (total = (prev + (Znth c (Znth i costs_l inhabitant) 0) ))) (PreH20 : (PaintHouseIIPrevSelection min1 min2 min1_color c prev )) (PreH21 : ((-1) <= new_min1_color)) (PreH22 : (new_min1_color < k)) (PreH23 : (0 <= new_min1)) (PreH24 : (new_min1 <= 1000000000)) (PreH25 : (0 <= new_min2)) (PreH26 : (new_min2 <= 1000000000)) (PreH27 : (0 <= i)) (PreH28 : (i <= n)) (PreH29 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color )) (PreH30 : (0 <= i)) (PreH31 : (i < n)) (PreH32 : (0 <= (c + 1 ))) (PreH33 : ((c + 1 ) <= k)) (PreH34 : (PaintHouseIIColorMinima costs_l n k i (c + 1 ) min1 min2 min1_color new_min1 new_min2 new_min1_color )),
  ((( &( "costs" ) )) # Ptr  |-> costs)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "min1_color" ) )) # Int  |-> min1_color)
  **  ((( &( "min2" ) )) # Int  |-> min2)
  **  ((( &( "min1" ) )) # Int  |-> min1)
  **  ((( &( "new_min1_color" ) )) # Int  |-> new_min1_color)
  **  ((( &( "new_min1" ) )) # Int  |-> new_min1)
  **  ((( &( "new_min2" ) )) # Int  |-> new_min2)
  **  (IntPtrArray2.missing_i costs n i row_ptr costs_l )
  **  (((costs + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr ((@Zlength Z) ((Znth i costs_l inhabitant))) (Znth i costs_l inhabitant) )
|--
  “ ((c + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (c + 1 )) ”
.

Definition paint_house_ii_safety_wit_13 :=
forall (costs_l: (@list (@list Z))) (costs: Z) (n: Z) (k: Z) (row_ptr: Z) (i: Z) (c: Z) (prev: Z) (total: Z) (min1_color: Z) (min2: Z) (min1: Z) (new_min1_color: Z) (new_min1: Z) (new_min2: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (2 <= k)) (PreH4 : (k <= 1000)) (PreH5 : ((n * k ) <= 1000000)) (PreH6 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH7 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH8 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH9 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )) (PreH10 : (((@Zlength Z) ((Znth i costs_l inhabitant))) = k)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= c)) (PreH14 : (c < k)) (PreH15 : (0 <= prev)) (PreH16 : (prev <= 1000000000)) (PreH17 : (0 <= total)) (PreH18 : (total <= 1000000000)) (PreH19 : (total = (prev + (Znth c (Znth i costs_l inhabitant) 0) ))) (PreH20 : (PaintHouseIIPrevSelection min1 min2 min1_color c prev )) (PreH21 : ((-1) <= new_min1_color)) (PreH22 : (new_min1_color < k)) (PreH23 : (0 <= new_min1)) (PreH24 : (new_min1 <= 1000000000)) (PreH25 : (0 <= new_min2)) (PreH26 : (new_min2 <= 1000000000)) (PreH27 : (0 <= i)) (PreH28 : (i <= n)) (PreH29 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color )) (PreH30 : (0 <= i)) (PreH31 : (i < n)) (PreH32 : (0 <= (c + 1 ))) (PreH33 : ((c + 1 ) <= k)) (PreH34 : (PaintHouseIIColorMinima costs_l n k i (c + 1 ) min1 min2 min1_color new_min1 new_min2 new_min1_color )),
  ((( &( "costs" ) )) # Ptr  |-> costs)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "min1_color" ) )) # Int  |-> min1_color)
  **  ((( &( "min2" ) )) # Int  |-> min2)
  **  ((( &( "min1" ) )) # Int  |-> min1)
  **  ((( &( "new_min1_color" ) )) # Int  |-> new_min1_color)
  **  ((( &( "new_min1" ) )) # Int  |-> new_min1)
  **  ((( &( "new_min2" ) )) # Int  |-> new_min2)
  **  (IntPtrArray2.missing_i costs n i row_ptr costs_l )
  **  (((costs + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr ((@Zlength Z) ((Znth i costs_l inhabitant))) (Znth i costs_l inhabitant) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition paint_house_ii_safety_wit_14 :=
forall (costs_l: (@list (@list Z))) (costs: Z) (n: Z) (k: Z) (row_ptr: Z) (i: Z) (c: Z) (min1_color: Z) (min1: Z) (min2: Z) (new_min1_color: Z) (new_min1: Z) (new_min2: Z)  `(Inhabited (@list Z)) (PreH1 : (c >= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 1000)) (PreH6 : ((n * k ) <= 1000000)) (PreH7 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH8 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH9 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH10 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )) (PreH11 : (((@Zlength Z) ((Znth i costs_l inhabitant))) = k)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= c)) (PreH15 : (c <= k)) (PreH16 : ((-1) <= min1_color)) (PreH17 : (min1_color < k)) (PreH18 : (0 <= min1)) (PreH19 : (min1 <= 1000000000)) (PreH20 : (0 <= min2)) (PreH21 : (min2 <= 1000000000)) (PreH22 : ((-1) <= new_min1_color)) (PreH23 : (new_min1_color < k)) (PreH24 : (0 <= new_min1)) (PreH25 : (new_min1 <= 1000000000)) (PreH26 : (0 <= new_min2)) (PreH27 : (new_min2 <= 1000000000)) (PreH28 : (0 <= i)) (PreH29 : (i <= n)) (PreH30 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color )) (PreH31 : (0 <= i)) (PreH32 : (i < n)) (PreH33 : (0 <= c)) (PreH34 : (c <= k)) (PreH35 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color )),
  ((( &( "costs" ) )) # Ptr  |-> costs)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "min1_color" ) )) # Int  |-> new_min1_color)
  **  ((( &( "min1" ) )) # Int  |-> new_min1)
  **  ((( &( "min2" ) )) # Int  |-> new_min2)
  **  (IntPtrArray2.missing_i costs n i row_ptr costs_l )
  **  (((costs + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr ((@Zlength Z) ((Znth i costs_l inhabitant))) (Znth i costs_l inhabitant) )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition paint_house_ii_safety_wit_15 :=
forall (costs_l: (@list (@list Z))) (costs: Z) (n: Z) (k: Z) (row_ptr: Z) (i: Z) (c: Z) (min1_color: Z) (min1: Z) (min2: Z) (new_min1_color: Z) (new_min1: Z) (new_min2: Z)  `(Inhabited (@list Z)) (PreH1 : (c >= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 1000)) (PreH6 : ((n * k ) <= 1000000)) (PreH7 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH8 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH9 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH10 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )) (PreH11 : (((@Zlength Z) ((Znth i costs_l inhabitant))) = k)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= c)) (PreH15 : (c <= k)) (PreH16 : ((-1) <= min1_color)) (PreH17 : (min1_color < k)) (PreH18 : (0 <= min1)) (PreH19 : (min1 <= 1000000000)) (PreH20 : (0 <= min2)) (PreH21 : (min2 <= 1000000000)) (PreH22 : ((-1) <= new_min1_color)) (PreH23 : (new_min1_color < k)) (PreH24 : (0 <= new_min1)) (PreH25 : (new_min1 <= 1000000000)) (PreH26 : (0 <= new_min2)) (PreH27 : (new_min2 <= 1000000000)) (PreH28 : (0 <= i)) (PreH29 : (i <= n)) (PreH30 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color )) (PreH31 : (0 <= i)) (PreH32 : (i < n)) (PreH33 : (0 <= c)) (PreH34 : (c <= k)) (PreH35 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color )),
  ((( &( "costs" ) )) # Ptr  |-> costs)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "min1_color" ) )) # Int  |-> new_min1_color)
  **  ((( &( "min1" ) )) # Int  |-> new_min1)
  **  ((( &( "min2" ) )) # Int  |-> new_min2)
  **  (IntPtrArray2.missing_i costs n i row_ptr costs_l )
  **  (((costs + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr ((@Zlength Z) ((Znth i costs_l inhabitant))) (Znth i costs_l inhabitant) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition paint_house_ii_entail_wit_1 :=
(
forall (costs_l: (@list (@list Z))) (costs: Z) (n: Z) (k: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (2 <= k)) (PreH4 : (k <= 1000)) (PreH5 : ((n * k ) <= 1000000)) (PreH6 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH7 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH8 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH9 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )),
  (IntPtrArray2.full costs n costs_l )
|--
  “ (1 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 1000) ”
  &&  “ ((n * k ) <= 1000000) ”
  &&  “ (((@Zlength (@list Z)) (costs_l)) = n) ”
  &&  “ ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) ) ”
  &&  “ ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l ) ”
  &&  “ ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ ((-1) <= (-1)) ”
  &&  “ ((-1) < k) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 1000000000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 1000000000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (PaintHouseIIRowMinima costs_l n k 0 0 0 (-1) ) ”
  &&  (IntPtrArray2.full costs n costs_l )
) \/
(
forall (costs_l: (@list (@list Z))) (n: Z) (k: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (2 <= k)) (PreH4 : (k <= 1000)) (PreH5 : ((n * k ) <= 1000000)) (PreH6 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH7 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH8 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH9 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )),
  TT && emp 
|--
  “ (PaintHouseIIRowMinima costs_l n k 0 0 0 (-1) ) ”
  &&  emp
).

Definition paint_house_ii_entail_wit_1_split_goal_1 :=
forall (costs_l: (@list (@list Z))) (n: Z) (k: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (2 <= k)) (PreH4 : (k <= 1000)) (PreH5 : ((n * k ) <= 1000000)) (PreH6 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH7 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH8 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH9 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )),
  (PaintHouseIIRowMinima costs_l n k 0 0 0 (-1) )
.

Definition paint_house_ii_entail_wit_2 :=
(
forall (costs_l: (@list (@list Z))) (costs: Z) (n: Z) (k: Z) (i: Z) (min1_color: Z) (min1: Z) (min2: Z)  `(Inhabited (@list Z)) (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 1000)) (PreH6 : ((n * k ) <= 1000000)) (PreH7 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH8 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH9 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH10 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : ((-1) <= min1_color)) (PreH14 : (min1_color < k)) (PreH15 : (0 <= min1)) (PreH16 : (min1 <= 1000000000)) (PreH17 : (0 <= min2)) (PreH18 : (min2 <= 1000000000)) (PreH19 : (0 <= i)) (PreH20 : (i <= n)) (PreH21 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color )),
  (IntPtrArray2.full costs n costs_l )
|--
  EX (row_ptr: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 1000) ”
  &&  “ ((n * k ) <= 1000000) ”
  &&  “ (((@Zlength (@list Z)) (costs_l)) = n) ”
  &&  “ ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) ) ”
  &&  “ ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l ) ”
  &&  “ ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l ) ”
  &&  “ (((@Zlength Z) ((Znth i costs_l inhabitant))) = k) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= k) ”
  &&  “ ((-1) <= min1_color) ”
  &&  “ (min1_color < k) ”
  &&  “ (0 <= min1) ”
  &&  “ (min1 <= 1000000000) ”
  &&  “ (0 <= min2) ”
  &&  “ (min2 <= 1000000000) ”
  &&  “ ((-1) <= (-1)) ”
  &&  “ ((-1) < k) ”
  &&  “ (0 <= 1000000000) ”
  &&  “ (1000000000 <= 1000000000) ”
  &&  “ (0 <= 1000000000) ”
  &&  “ (1000000000 <= 1000000000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= k) ”
  &&  “ (PaintHouseIIColorMinima costs_l n k i 0 min1 min2 min1_color 1000000000 1000000000 (-1) ) ”
  &&  (IntPtrArray2.missing_i costs n i row_ptr costs_l )
  **  (((costs + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr ((@Zlength Z) ((Znth i costs_l inhabitant))) (Znth i costs_l inhabitant) )
) \/
(
forall (costs_l: (@list (@list Z))) (n: Z) (k: Z) (i: Z) (min1_color: Z) (min1: Z) (min2: Z)  `(Inhabited (@list Z)) (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 1000)) (PreH6 : ((n * k ) <= 1000000)) (PreH7 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH8 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH9 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH10 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : ((-1) <= min1_color)) (PreH14 : (min1_color < k)) (PreH15 : (0 <= min1)) (PreH16 : (min1 <= 1000000000)) (PreH17 : (0 <= min2)) (PreH18 : (min2 <= 1000000000)) (PreH19 : (0 <= i)) (PreH20 : (i <= n)) (PreH21 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color )),
  TT && emp 
|--
  “ (PaintHouseIIColorMinima costs_l n k i 0 min1 min2 min1_color 1000000000 1000000000 (-1) ) ”
  &&  “ (((@Zlength Z) ((Znth i costs_l inhabitant))) = k) ”
  &&  emp
).

Definition paint_house_ii_entail_wit_2_split_goal_1 :=
forall (costs_l: (@list (@list Z))) (n: Z) (k: Z) (i: Z) (min1_color: Z) (min1: Z) (min2: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 1000)) (PreH6 : ((n * k ) <= 1000000)) (PreH7 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH8 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH9 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH10 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : ((-1) <= min1_color)) (PreH14 : (min1_color < k)) (PreH15 : (0 <= min1)) (PreH16 : (min1 <= 1000000000)) (PreH17 : (0 <= min2)) (PreH18 : (min2 <= 1000000000)) (PreH19 : (0 <= i)) (PreH20 : (i <= n)) (PreH21 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color )),
  (PaintHouseIIColorMinima costs_l n k i 0 min1 min2 min1_color 1000000000 1000000000 (-1) )
.

Definition paint_house_ii_entail_wit_2_split_goal_2 :=
forall (costs_l: (@list (@list Z))) (n: Z) (k: Z) (i: Z) (min1_color: Z) (min1: Z) (min2: Z)  `(Inhabited (@list Z)) (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 1000)) (PreH6 : ((n * k ) <= 1000000)) (PreH7 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH8 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH9 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH10 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : ((-1) <= min1_color)) (PreH14 : (min1_color < k)) (PreH15 : (0 <= min1)) (PreH16 : (min1 <= 1000000000)) (PreH17 : (0 <= min2)) (PreH18 : (min2 <= 1000000000)) (PreH19 : (0 <= i)) (PreH20 : (i <= n)) (PreH21 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color )),
  (((@Zlength Z) ((Znth i costs_l inhabitant))) = k)
.

Definition paint_house_ii_entail_wit_3_1 :=
(
forall (costs_l: (@list (@list Z))) (costs: Z) (n: Z) (k: Z) (row_ptr: Z) (i: Z) (c: Z) (min1_color: Z) (min1: Z) (min2: Z) (new_min1_color: Z) (new_min1: Z) (new_min2: Z)  `(Inhabited (@list Z)) (PreH1 : (c = min1_color)) (PreH2 : (c < k)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 1000)) (PreH7 : ((n * k ) <= 1000000)) (PreH8 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH9 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH10 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH11 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )) (PreH12 : (((@Zlength Z) ((Znth i costs_l inhabitant))) = k)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= c)) (PreH16 : (c <= k)) (PreH17 : ((-1) <= min1_color)) (PreH18 : (min1_color < k)) (PreH19 : (0 <= min1)) (PreH20 : (min1 <= 1000000000)) (PreH21 : (0 <= min2)) (PreH22 : (min2 <= 1000000000)) (PreH23 : ((-1) <= new_min1_color)) (PreH24 : (new_min1_color < k)) (PreH25 : (0 <= new_min1)) (PreH26 : (new_min1 <= 1000000000)) (PreH27 : (0 <= new_min2)) (PreH28 : (new_min2 <= 1000000000)) (PreH29 : (0 <= i)) (PreH30 : (i <= n)) (PreH31 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color )) (PreH32 : (0 <= i)) (PreH33 : (i < n)) (PreH34 : (0 <= c)) (PreH35 : (c <= k)) (PreH36 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color )),
  (IntPtrArray2.missing_i costs n i row_ptr costs_l )
  **  (((costs + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr ((@Zlength Z) ((Znth i costs_l inhabitant))) (Znth i costs_l inhabitant) )
|--
  EX (row_ptr_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 1000) ”
  &&  “ ((n * k ) <= 1000000) ”
  &&  “ (((@Zlength (@list Z)) (costs_l)) = n) ”
  &&  “ ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) ) ”
  &&  “ ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l ) ”
  &&  “ ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l ) ”
  &&  “ (((@Zlength Z) ((Znth i costs_l inhabitant))) = k) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= c) ”
  &&  “ (c < k) ”
  &&  “ (0 <= min2) ”
  &&  “ (min2 <= 1000000000) ”
  &&  “ (0 <= (Znth c (Znth i costs_l inhabitant) 0)) ”
  &&  “ ((Znth c (Znth i costs_l inhabitant) 0) <= 10000) ”
  &&  “ ((min2 + (Znth c (Znth i costs_l inhabitant) 0) ) <= 1000000000) ”
  &&  “ (PaintHouseIIPrevSelection min1 min2 min1_color c min2 ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= k) ”
  &&  “ (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color ) ”
  &&  (IntPtrArray2.missing_i costs n i row_ptr_2 costs_l )
  **  (((costs + (i * sizeof(PTR)))) # Ptr  |-> row_ptr_2)
  **  (IntArray.full row_ptr_2 ((@Zlength Z) ((Znth i costs_l inhabitant))) (Znth i costs_l inhabitant) )
) \/
(
forall (costs_l: (@list (@list Z))) (n: Z) (k: Z) (i: Z) (c: Z) (min1_color: Z) (min1: Z) (min2: Z) (new_min1_color: Z) (new_min1: Z) (new_min2: Z)  `(Inhabited (@list Z)) (PreH1 : (c = min1_color)) (PreH2 : (c < k)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 1000)) (PreH7 : ((n * k ) <= 1000000)) (PreH8 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH9 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH10 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH11 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )) (PreH12 : (((@Zlength Z) ((Znth i costs_l inhabitant))) = k)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= c)) (PreH16 : (c <= k)) (PreH17 : ((-1) <= min1_color)) (PreH18 : (min1_color < k)) (PreH19 : (0 <= min1)) (PreH20 : (min1 <= 1000000000)) (PreH21 : (0 <= min2)) (PreH22 : (min2 <= 1000000000)) (PreH23 : ((-1) <= new_min1_color)) (PreH24 : (new_min1_color < k)) (PreH25 : (0 <= new_min1)) (PreH26 : (new_min1 <= 1000000000)) (PreH27 : (0 <= new_min2)) (PreH28 : (new_min2 <= 1000000000)) (PreH29 : (0 <= i)) (PreH30 : (i <= n)) (PreH31 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color )) (PreH32 : (0 <= i)) (PreH33 : (i < n)) (PreH34 : (0 <= c)) (PreH35 : (c <= k)) (PreH36 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color )),
  TT && emp 
|--
  “ (PaintHouseIIPrevSelection min1 min2 c c min2 ) ”
  &&  “ ((min2 + (Znth c (Znth i costs_l inhabitant) 0) ) <= 1000000000) ”
  &&  “ ((Znth c (Znth i costs_l inhabitant) 0) <= 10000) ”
  &&  “ (0 <= (Znth c (Znth i costs_l inhabitant) 0)) ”
  &&  emp
).

Definition paint_house_ii_entail_wit_3_1_split_goal_1 :=
forall (costs_l: (@list (@list Z))) (n: Z) (k: Z) (i: Z) (c: Z) (min1_color: Z) (min1: Z) (min2: Z) (new_min1_color: Z) (new_min1: Z) (new_min2: Z)  `(Inhabited (@list Z)) (PreH1 : (c = min1_color)) (PreH2 : (c < k)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 1000)) (PreH7 : ((n * k ) <= 1000000)) (PreH8 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH9 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH10 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH11 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )) (PreH12 : (((@Zlength Z) ((Znth i costs_l inhabitant))) = k)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= c)) (PreH16 : (c <= k)) (PreH17 : ((-1) <= min1_color)) (PreH18 : (min1_color < k)) (PreH19 : (0 <= min1)) (PreH20 : (min1 <= 1000000000)) (PreH21 : (0 <= min2)) (PreH22 : (min2 <= 1000000000)) (PreH23 : ((-1) <= new_min1_color)) (PreH24 : (new_min1_color < k)) (PreH25 : (0 <= new_min1)) (PreH26 : (new_min1 <= 1000000000)) (PreH27 : (0 <= new_min2)) (PreH28 : (new_min2 <= 1000000000)) (PreH29 : (0 <= i)) (PreH30 : (i <= n)) (PreH31 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color )) (PreH32 : (0 <= i)) (PreH33 : (i < n)) (PreH34 : (0 <= c)) (PreH35 : (c <= k)) (PreH36 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color )),
  (PaintHouseIIPrevSelection min1 min2 c c min2 )
.

Definition paint_house_ii_entail_wit_3_1_split_goal_2 :=
forall (costs_l: (@list (@list Z))) (n: Z) (k: Z) (i: Z) (c: Z) (min1_color: Z) (min1: Z) (min2: Z) (new_min1_color: Z) (new_min1: Z) (new_min2: Z)  `(Inhabited (@list Z)) (PreH1 : (c = min1_color)) (PreH2 : (c < k)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 1000)) (PreH7 : ((n * k ) <= 1000000)) (PreH8 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH9 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH10 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH11 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )) (PreH12 : (((@Zlength Z) ((Znth i costs_l inhabitant))) = k)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= c)) (PreH16 : (c <= k)) (PreH17 : ((-1) <= min1_color)) (PreH18 : (min1_color < k)) (PreH19 : (0 <= min1)) (PreH20 : (min1 <= 1000000000)) (PreH21 : (0 <= min2)) (PreH22 : (min2 <= 1000000000)) (PreH23 : ((-1) <= new_min1_color)) (PreH24 : (new_min1_color < k)) (PreH25 : (0 <= new_min1)) (PreH26 : (new_min1 <= 1000000000)) (PreH27 : (0 <= new_min2)) (PreH28 : (new_min2 <= 1000000000)) (PreH29 : (0 <= i)) (PreH30 : (i <= n)) (PreH31 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color )) (PreH32 : (0 <= i)) (PreH33 : (i < n)) (PreH34 : (0 <= c)) (PreH35 : (c <= k)) (PreH36 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color )),
  ((min2 + (Znth c (Znth i costs_l inhabitant) 0) ) <= 1000000000)
.

Definition paint_house_ii_entail_wit_3_1_split_goal_3 :=
forall (costs_l: (@list (@list Z))) (n: Z) (k: Z) (i: Z) (c: Z) (min1_color: Z) (min1: Z) (min2: Z) (new_min1_color: Z) (new_min1: Z) (new_min2: Z)  `(Inhabited (@list Z)) (PreH1 : (c = min1_color)) (PreH2 : (c < k)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 1000)) (PreH7 : ((n * k ) <= 1000000)) (PreH8 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH9 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH10 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH11 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )) (PreH12 : (((@Zlength Z) ((Znth i costs_l inhabitant))) = k)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= c)) (PreH16 : (c <= k)) (PreH17 : ((-1) <= min1_color)) (PreH18 : (min1_color < k)) (PreH19 : (0 <= min1)) (PreH20 : (min1 <= 1000000000)) (PreH21 : (0 <= min2)) (PreH22 : (min2 <= 1000000000)) (PreH23 : ((-1) <= new_min1_color)) (PreH24 : (new_min1_color < k)) (PreH25 : (0 <= new_min1)) (PreH26 : (new_min1 <= 1000000000)) (PreH27 : (0 <= new_min2)) (PreH28 : (new_min2 <= 1000000000)) (PreH29 : (0 <= i)) (PreH30 : (i <= n)) (PreH31 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color )) (PreH32 : (0 <= i)) (PreH33 : (i < n)) (PreH34 : (0 <= c)) (PreH35 : (c <= k)) (PreH36 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color )),
  ((Znth c (Znth i costs_l inhabitant) 0) <= 10000)
.

Definition paint_house_ii_entail_wit_3_1_split_goal_4 :=
forall (costs_l: (@list (@list Z))) (n: Z) (k: Z) (i: Z) (c: Z) (min1_color: Z) (min1: Z) (min2: Z) (new_min1_color: Z) (new_min1: Z) (new_min2: Z)  `(Inhabited (@list Z)) (PreH1 : (c = min1_color)) (PreH2 : (c < k)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 1000)) (PreH7 : ((n * k ) <= 1000000)) (PreH8 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH9 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH10 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH11 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )) (PreH12 : (((@Zlength Z) ((Znth i costs_l inhabitant))) = k)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= c)) (PreH16 : (c <= k)) (PreH17 : ((-1) <= min1_color)) (PreH18 : (min1_color < k)) (PreH19 : (0 <= min1)) (PreH20 : (min1 <= 1000000000)) (PreH21 : (0 <= min2)) (PreH22 : (min2 <= 1000000000)) (PreH23 : ((-1) <= new_min1_color)) (PreH24 : (new_min1_color < k)) (PreH25 : (0 <= new_min1)) (PreH26 : (new_min1 <= 1000000000)) (PreH27 : (0 <= new_min2)) (PreH28 : (new_min2 <= 1000000000)) (PreH29 : (0 <= i)) (PreH30 : (i <= n)) (PreH31 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color )) (PreH32 : (0 <= i)) (PreH33 : (i < n)) (PreH34 : (0 <= c)) (PreH35 : (c <= k)) (PreH36 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color )),
  (0 <= (Znth c (Znth i costs_l inhabitant) 0))
.

Definition paint_house_ii_entail_wit_3_2 :=
(
forall (costs_l: (@list (@list Z))) (costs: Z) (n: Z) (k: Z) (row_ptr: Z) (i: Z) (c: Z) (min1_color: Z) (min1: Z) (min2: Z) (new_min1_color: Z) (new_min1: Z) (new_min2: Z)  `(Inhabited (@list Z)) (PreH1 : (c <> min1_color)) (PreH2 : (c < k)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 1000)) (PreH7 : ((n * k ) <= 1000000)) (PreH8 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH9 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH10 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH11 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )) (PreH12 : (((@Zlength Z) ((Znth i costs_l inhabitant))) = k)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= c)) (PreH16 : (c <= k)) (PreH17 : ((-1) <= min1_color)) (PreH18 : (min1_color < k)) (PreH19 : (0 <= min1)) (PreH20 : (min1 <= 1000000000)) (PreH21 : (0 <= min2)) (PreH22 : (min2 <= 1000000000)) (PreH23 : ((-1) <= new_min1_color)) (PreH24 : (new_min1_color < k)) (PreH25 : (0 <= new_min1)) (PreH26 : (new_min1 <= 1000000000)) (PreH27 : (0 <= new_min2)) (PreH28 : (new_min2 <= 1000000000)) (PreH29 : (0 <= i)) (PreH30 : (i <= n)) (PreH31 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color )) (PreH32 : (0 <= i)) (PreH33 : (i < n)) (PreH34 : (0 <= c)) (PreH35 : (c <= k)) (PreH36 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color )),
  (IntPtrArray2.missing_i costs n i row_ptr costs_l )
  **  (((costs + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr ((@Zlength Z) ((Znth i costs_l inhabitant))) (Znth i costs_l inhabitant) )
|--
  EX (row_ptr_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 1000) ”
  &&  “ ((n * k ) <= 1000000) ”
  &&  “ (((@Zlength (@list Z)) (costs_l)) = n) ”
  &&  “ ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) ) ”
  &&  “ ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l ) ”
  &&  “ ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l ) ”
  &&  “ (((@Zlength Z) ((Znth i costs_l inhabitant))) = k) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= c) ”
  &&  “ (c < k) ”
  &&  “ (0 <= min1) ”
  &&  “ (min1 <= 1000000000) ”
  &&  “ (0 <= (Znth c (Znth i costs_l inhabitant) 0)) ”
  &&  “ ((Znth c (Znth i costs_l inhabitant) 0) <= 10000) ”
  &&  “ ((min1 + (Znth c (Znth i costs_l inhabitant) 0) ) <= 1000000000) ”
  &&  “ (PaintHouseIIPrevSelection min1 min2 min1_color c min1 ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= k) ”
  &&  “ (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color ) ”
  &&  (IntPtrArray2.missing_i costs n i row_ptr_2 costs_l )
  **  (((costs + (i * sizeof(PTR)))) # Ptr  |-> row_ptr_2)
  **  (IntArray.full row_ptr_2 ((@Zlength Z) ((Znth i costs_l inhabitant))) (Znth i costs_l inhabitant) )
) \/
(
forall (costs_l: (@list (@list Z))) (n: Z) (k: Z) (i: Z) (c: Z) (min1_color: Z) (min1: Z) (min2: Z) (new_min1_color: Z) (new_min1: Z) (new_min2: Z)  `(Inhabited (@list Z)) (PreH1 : (c <> min1_color)) (PreH2 : (c < k)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 1000)) (PreH7 : ((n * k ) <= 1000000)) (PreH8 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH9 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH10 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH11 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )) (PreH12 : (((@Zlength Z) ((Znth i costs_l inhabitant))) = k)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= c)) (PreH16 : (c <= k)) (PreH17 : ((-1) <= min1_color)) (PreH18 : (min1_color < k)) (PreH19 : (0 <= min1)) (PreH20 : (min1 <= 1000000000)) (PreH21 : (0 <= min2)) (PreH22 : (min2 <= 1000000000)) (PreH23 : ((-1) <= new_min1_color)) (PreH24 : (new_min1_color < k)) (PreH25 : (0 <= new_min1)) (PreH26 : (new_min1 <= 1000000000)) (PreH27 : (0 <= new_min2)) (PreH28 : (new_min2 <= 1000000000)) (PreH29 : (0 <= i)) (PreH30 : (i <= n)) (PreH31 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color )) (PreH32 : (0 <= i)) (PreH33 : (i < n)) (PreH34 : (0 <= c)) (PreH35 : (c <= k)) (PreH36 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color )),
  TT && emp 
|--
  “ (PaintHouseIIPrevSelection min1 min2 min1_color c min1 ) ”
  &&  “ ((min1 + (Znth c (Znth i costs_l inhabitant) 0) ) <= 1000000000) ”
  &&  “ ((Znth c (Znth i costs_l inhabitant) 0) <= 10000) ”
  &&  “ (0 <= (Znth c (Znth i costs_l inhabitant) 0)) ”
  &&  emp
).

Definition paint_house_ii_entail_wit_3_2_split_goal_1 :=
forall (costs_l: (@list (@list Z))) (n: Z) (k: Z) (i: Z) (c: Z) (min1_color: Z) (min1: Z) (min2: Z) (new_min1_color: Z) (new_min1: Z) (new_min2: Z)  `(Inhabited (@list Z)) (PreH1 : (c <> min1_color)) (PreH2 : (c < k)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 1000)) (PreH7 : ((n * k ) <= 1000000)) (PreH8 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH9 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH10 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH11 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )) (PreH12 : (((@Zlength Z) ((Znth i costs_l inhabitant))) = k)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= c)) (PreH16 : (c <= k)) (PreH17 : ((-1) <= min1_color)) (PreH18 : (min1_color < k)) (PreH19 : (0 <= min1)) (PreH20 : (min1 <= 1000000000)) (PreH21 : (0 <= min2)) (PreH22 : (min2 <= 1000000000)) (PreH23 : ((-1) <= new_min1_color)) (PreH24 : (new_min1_color < k)) (PreH25 : (0 <= new_min1)) (PreH26 : (new_min1 <= 1000000000)) (PreH27 : (0 <= new_min2)) (PreH28 : (new_min2 <= 1000000000)) (PreH29 : (0 <= i)) (PreH30 : (i <= n)) (PreH31 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color )) (PreH32 : (0 <= i)) (PreH33 : (i < n)) (PreH34 : (0 <= c)) (PreH35 : (c <= k)) (PreH36 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color )),
  (PaintHouseIIPrevSelection min1 min2 min1_color c min1 )
.

Definition paint_house_ii_entail_wit_3_2_split_goal_2 :=
forall (costs_l: (@list (@list Z))) (n: Z) (k: Z) (i: Z) (c: Z) (min1_color: Z) (min1: Z) (min2: Z) (new_min1_color: Z) (new_min1: Z) (new_min2: Z)  `(Inhabited (@list Z)) (PreH1 : (c <> min1_color)) (PreH2 : (c < k)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 1000)) (PreH7 : ((n * k ) <= 1000000)) (PreH8 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH9 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH10 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH11 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )) (PreH12 : (((@Zlength Z) ((Znth i costs_l inhabitant))) = k)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= c)) (PreH16 : (c <= k)) (PreH17 : ((-1) <= min1_color)) (PreH18 : (min1_color < k)) (PreH19 : (0 <= min1)) (PreH20 : (min1 <= 1000000000)) (PreH21 : (0 <= min2)) (PreH22 : (min2 <= 1000000000)) (PreH23 : ((-1) <= new_min1_color)) (PreH24 : (new_min1_color < k)) (PreH25 : (0 <= new_min1)) (PreH26 : (new_min1 <= 1000000000)) (PreH27 : (0 <= new_min2)) (PreH28 : (new_min2 <= 1000000000)) (PreH29 : (0 <= i)) (PreH30 : (i <= n)) (PreH31 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color )) (PreH32 : (0 <= i)) (PreH33 : (i < n)) (PreH34 : (0 <= c)) (PreH35 : (c <= k)) (PreH36 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color )),
  ((min1 + (Znth c (Znth i costs_l inhabitant) 0) ) <= 1000000000)
.

Definition paint_house_ii_entail_wit_3_2_split_goal_3 :=
forall (costs_l: (@list (@list Z))) (n: Z) (k: Z) (i: Z) (c: Z) (min1_color: Z) (min1: Z) (min2: Z) (new_min1_color: Z) (new_min1: Z) (new_min2: Z)  `(Inhabited (@list Z)) (PreH1 : (c <> min1_color)) (PreH2 : (c < k)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 1000)) (PreH7 : ((n * k ) <= 1000000)) (PreH8 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH9 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH10 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH11 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )) (PreH12 : (((@Zlength Z) ((Znth i costs_l inhabitant))) = k)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= c)) (PreH16 : (c <= k)) (PreH17 : ((-1) <= min1_color)) (PreH18 : (min1_color < k)) (PreH19 : (0 <= min1)) (PreH20 : (min1 <= 1000000000)) (PreH21 : (0 <= min2)) (PreH22 : (min2 <= 1000000000)) (PreH23 : ((-1) <= new_min1_color)) (PreH24 : (new_min1_color < k)) (PreH25 : (0 <= new_min1)) (PreH26 : (new_min1 <= 1000000000)) (PreH27 : (0 <= new_min2)) (PreH28 : (new_min2 <= 1000000000)) (PreH29 : (0 <= i)) (PreH30 : (i <= n)) (PreH31 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color )) (PreH32 : (0 <= i)) (PreH33 : (i < n)) (PreH34 : (0 <= c)) (PreH35 : (c <= k)) (PreH36 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color )),
  ((Znth c (Znth i costs_l inhabitant) 0) <= 10000)
.

Definition paint_house_ii_entail_wit_3_2_split_goal_4 :=
forall (costs_l: (@list (@list Z))) (n: Z) (k: Z) (i: Z) (c: Z) (min1_color: Z) (min1: Z) (min2: Z) (new_min1_color: Z) (new_min1: Z) (new_min2: Z)  `(Inhabited (@list Z)) (PreH1 : (c <> min1_color)) (PreH2 : (c < k)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 1000)) (PreH7 : ((n * k ) <= 1000000)) (PreH8 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH9 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH10 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH11 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )) (PreH12 : (((@Zlength Z) ((Znth i costs_l inhabitant))) = k)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= c)) (PreH16 : (c <= k)) (PreH17 : ((-1) <= min1_color)) (PreH18 : (min1_color < k)) (PreH19 : (0 <= min1)) (PreH20 : (min1 <= 1000000000)) (PreH21 : (0 <= min2)) (PreH22 : (min2 <= 1000000000)) (PreH23 : ((-1) <= new_min1_color)) (PreH24 : (new_min1_color < k)) (PreH25 : (0 <= new_min1)) (PreH26 : (new_min1 <= 1000000000)) (PreH27 : (0 <= new_min2)) (PreH28 : (new_min2 <= 1000000000)) (PreH29 : (0 <= i)) (PreH30 : (i <= n)) (PreH31 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color )) (PreH32 : (0 <= i)) (PreH33 : (i < n)) (PreH34 : (0 <= c)) (PreH35 : (c <= k)) (PreH36 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color )),
  (0 <= (Znth c (Znth i costs_l inhabitant) 0))
.

Definition paint_house_ii_entail_wit_4_1 :=
(
forall (costs_l: (@list (@list Z))) (costs: Z) (n: Z) (k: Z) (row_ptr: Z) (i: Z) (c: Z) (prev: Z) (min1_color: Z) (min2: Z) (min1: Z) (new_min1_color: Z) (new_min2: Z) (new_min1: Z)  `(Inhabited (@list Z)) (PreH1 : ((prev + (Znth c (Znth i costs_l inhabitant) 0) ) < new_min1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 1000)) (PreH6 : ((n * k ) <= 1000000)) (PreH7 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH8 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH9 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH10 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )) (PreH11 : (((@Zlength Z) ((Znth i costs_l inhabitant))) = k)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= c)) (PreH15 : (c < k)) (PreH16 : (0 <= prev)) (PreH17 : (prev <= 1000000000)) (PreH18 : (0 <= (Znth c (Znth i costs_l inhabitant) 0))) (PreH19 : ((Znth c (Znth i costs_l inhabitant) 0) <= 10000)) (PreH20 : ((prev + (Znth c (Znth i costs_l inhabitant) 0) ) <= 1000000000)) (PreH21 : (PaintHouseIIPrevSelection min1 min2 min1_color c prev )) (PreH22 : (0 <= i)) (PreH23 : (i <= n)) (PreH24 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color )) (PreH25 : (0 <= i)) (PreH26 : (i < n)) (PreH27 : (0 <= c)) (PreH28 : (c <= k)) (PreH29 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color )),
  (IntArray.full row_ptr ((@Zlength Z) ((Znth i costs_l inhabitant))) (Znth i costs_l inhabitant) )
  **  (IntPtrArray2.missing_i costs n i row_ptr costs_l )
  **  (((costs + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  EX (row_ptr_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 1000) ”
  &&  “ ((n * k ) <= 1000000) ”
  &&  “ (((@Zlength (@list Z)) (costs_l)) = n) ”
  &&  “ ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) ) ”
  &&  “ ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l ) ”
  &&  “ ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l ) ”
  &&  “ (((@Zlength Z) ((Znth i costs_l inhabitant))) = k) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= c) ”
  &&  “ (c < k) ”
  &&  “ (0 <= prev) ”
  &&  “ (prev <= 1000000000) ”
  &&  “ (0 <= (prev + (Znth c (Znth i costs_l inhabitant) 0) )) ”
  &&  “ ((prev + (Znth c (Znth i costs_l inhabitant) 0) ) <= 1000000000) ”
  &&  “ ((prev + (Znth c (Znth i costs_l inhabitant) 0) ) = (prev + (Znth c (Znth i costs_l inhabitant) 0) )) ”
  &&  “ (PaintHouseIIPrevSelection min1 min2 min1_color c prev ) ”
  &&  “ ((-1) <= c) ”
  &&  “ (c < k) ”
  &&  “ (0 <= (prev + (Znth c (Znth i costs_l inhabitant) 0) )) ”
  &&  “ ((prev + (Znth c (Znth i costs_l inhabitant) 0) ) <= 1000000000) ”
  &&  “ (0 <= new_min1) ”
  &&  “ (new_min1 <= 1000000000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= (c + 1 )) ”
  &&  “ ((c + 1 ) <= k) ”
  &&  “ (PaintHouseIIColorMinima costs_l n k i (c + 1 ) min1 min2 min1_color (prev + (Znth c (Znth i costs_l inhabitant) 0) ) new_min1 c ) ”
  &&  (IntPtrArray2.missing_i costs n i row_ptr_2 costs_l )
  **  (((costs + (i * sizeof(PTR)))) # Ptr  |-> row_ptr_2)
  **  (IntArray.full row_ptr_2 ((@Zlength Z) ((Znth i costs_l inhabitant))) (Znth i costs_l inhabitant) )
) \/
(
forall (costs_l: (@list (@list Z))) (n: Z) (k: Z) (i: Z) (c: Z) (prev: Z) (min1_color: Z) (min2: Z) (min1: Z) (new_min1_color: Z) (new_min2: Z) (new_min1: Z)  `(Inhabited (@list Z)) (PreH1 : ((prev + (Znth c (Znth i costs_l inhabitant) 0) ) < new_min1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 1000)) (PreH6 : ((n * k ) <= 1000000)) (PreH7 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH8 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH9 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH10 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )) (PreH11 : (((@Zlength Z) ((Znth i costs_l inhabitant))) = k)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= c)) (PreH15 : (c < k)) (PreH16 : (0 <= prev)) (PreH17 : (prev <= 1000000000)) (PreH18 : (0 <= (Znth c (Znth i costs_l inhabitant) 0))) (PreH19 : ((Znth c (Znth i costs_l inhabitant) 0) <= 10000)) (PreH20 : ((prev + (Znth c (Znth i costs_l inhabitant) 0) ) <= 1000000000)) (PreH21 : (PaintHouseIIPrevSelection min1 min2 min1_color c prev )) (PreH22 : (0 <= i)) (PreH23 : (i <= n)) (PreH24 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color )) (PreH25 : (0 <= i)) (PreH26 : (i < n)) (PreH27 : (0 <= c)) (PreH28 : (c <= k)) (PreH29 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color )),
  TT && emp 
|--
  “ (PaintHouseIIColorMinima costs_l n k i (c + 1 ) min1 min2 min1_color (prev + (Znth c (Znth i costs_l inhabitant) 0) ) new_min1 c ) ”
  &&  “ (new_min1 <= 1000000000) ”
  &&  emp
).

Definition paint_house_ii_entail_wit_4_1_split_goal_1 :=
forall (costs_l: (@list (@list Z))) (n: Z) (k: Z) (i: Z) (c: Z) (prev: Z) (min1_color: Z) (min2: Z) (min1: Z) (new_min1_color: Z) (new_min2: Z) (new_min1: Z)  `(Inhabited (@list Z)) (PreH1 : ((prev + (Znth c (Znth i costs_l inhabitant) 0) ) < new_min1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 1000)) (PreH6 : ((n * k ) <= 1000000)) (PreH7 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH8 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH9 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH10 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )) (PreH11 : (((@Zlength Z) ((Znth i costs_l inhabitant))) = k)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= c)) (PreH15 : (c < k)) (PreH16 : (0 <= prev)) (PreH17 : (prev <= 1000000000)) (PreH18 : (0 <= (Znth c (Znth i costs_l inhabitant) 0))) (PreH19 : ((Znth c (Znth i costs_l inhabitant) 0) <= 10000)) (PreH20 : ((prev + (Znth c (Znth i costs_l inhabitant) 0) ) <= 1000000000)) (PreH21 : (PaintHouseIIPrevSelection min1 min2 min1_color c prev )) (PreH22 : (0 <= i)) (PreH23 : (i <= n)) (PreH24 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color )) (PreH25 : (0 <= i)) (PreH26 : (i < n)) (PreH27 : (0 <= c)) (PreH28 : (c <= k)) (PreH29 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color )),
  (PaintHouseIIColorMinima costs_l n k i (c + 1 ) min1 min2 min1_color (prev + (Znth c (Znth i costs_l inhabitant) 0) ) new_min1 c )
.

Definition paint_house_ii_entail_wit_4_1_split_goal_2 :=
forall (costs_l: (@list (@list Z))) (n: Z) (k: Z) (i: Z) (c: Z) (prev: Z) (min1_color: Z) (min2: Z) (min1: Z) (new_min1_color: Z) (new_min2: Z) (new_min1: Z)  `(Inhabited (@list Z)) (PreH1 : ((prev + (Znth c (Znth i costs_l inhabitant) 0) ) < new_min1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 1000)) (PreH6 : ((n * k ) <= 1000000)) (PreH7 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH8 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH9 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH10 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )) (PreH11 : (((@Zlength Z) ((Znth i costs_l inhabitant))) = k)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= c)) (PreH15 : (c < k)) (PreH16 : (0 <= prev)) (PreH17 : (prev <= 1000000000)) (PreH18 : (0 <= (Znth c (Znth i costs_l inhabitant) 0))) (PreH19 : ((Znth c (Znth i costs_l inhabitant) 0) <= 10000)) (PreH20 : ((prev + (Znth c (Znth i costs_l inhabitant) 0) ) <= 1000000000)) (PreH21 : (PaintHouseIIPrevSelection min1 min2 min1_color c prev )) (PreH22 : (0 <= i)) (PreH23 : (i <= n)) (PreH24 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color )) (PreH25 : (0 <= i)) (PreH26 : (i < n)) (PreH27 : (0 <= c)) (PreH28 : (c <= k)) (PreH29 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color )),
  (new_min1 <= 1000000000)
.

Definition paint_house_ii_entail_wit_4_2 :=
(
forall (costs_l: (@list (@list Z))) (costs: Z) (n: Z) (k: Z) (row_ptr: Z) (i: Z) (c: Z) (prev: Z) (min1_color: Z) (min2: Z) (min1: Z) (new_min1_color: Z) (new_min2: Z) (new_min1: Z)  `(Inhabited (@list Z)) (PreH1 : ((prev + (Znth c (Znth i costs_l inhabitant) 0) ) < new_min2)) (PreH2 : ((prev + (Znth c (Znth i costs_l inhabitant) 0) ) >= new_min1)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 1000)) (PreH7 : ((n * k ) <= 1000000)) (PreH8 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH9 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH10 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH11 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )) (PreH12 : (((@Zlength Z) ((Znth i costs_l inhabitant))) = k)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= c)) (PreH16 : (c < k)) (PreH17 : (0 <= prev)) (PreH18 : (prev <= 1000000000)) (PreH19 : (0 <= (Znth c (Znth i costs_l inhabitant) 0))) (PreH20 : ((Znth c (Znth i costs_l inhabitant) 0) <= 10000)) (PreH21 : ((prev + (Znth c (Znth i costs_l inhabitant) 0) ) <= 1000000000)) (PreH22 : (PaintHouseIIPrevSelection min1 min2 min1_color c prev )) (PreH23 : (0 <= i)) (PreH24 : (i <= n)) (PreH25 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color )) (PreH26 : (0 <= i)) (PreH27 : (i < n)) (PreH28 : (0 <= c)) (PreH29 : (c <= k)) (PreH30 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color )),
  (IntArray.full row_ptr ((@Zlength Z) ((Znth i costs_l inhabitant))) (Znth i costs_l inhabitant) )
  **  (IntPtrArray2.missing_i costs n i row_ptr costs_l )
  **  (((costs + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  EX (row_ptr_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 1000) ”
  &&  “ ((n * k ) <= 1000000) ”
  &&  “ (((@Zlength (@list Z)) (costs_l)) = n) ”
  &&  “ ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) ) ”
  &&  “ ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l ) ”
  &&  “ ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l ) ”
  &&  “ (((@Zlength Z) ((Znth i costs_l inhabitant))) = k) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= c) ”
  &&  “ (c < k) ”
  &&  “ (0 <= prev) ”
  &&  “ (prev <= 1000000000) ”
  &&  “ (0 <= (prev + (Znth c (Znth i costs_l inhabitant) 0) )) ”
  &&  “ ((prev + (Znth c (Znth i costs_l inhabitant) 0) ) <= 1000000000) ”
  &&  “ ((prev + (Znth c (Znth i costs_l inhabitant) 0) ) = (prev + (Znth c (Znth i costs_l inhabitant) 0) )) ”
  &&  “ (PaintHouseIIPrevSelection min1 min2 min1_color c prev ) ”
  &&  “ ((-1) <= new_min1_color) ”
  &&  “ (new_min1_color < k) ”
  &&  “ (0 <= new_min1) ”
  &&  “ (new_min1 <= 1000000000) ”
  &&  “ (0 <= (prev + (Znth c (Znth i costs_l inhabitant) 0) )) ”
  &&  “ ((prev + (Znth c (Znth i costs_l inhabitant) 0) ) <= 1000000000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= (c + 1 )) ”
  &&  “ ((c + 1 ) <= k) ”
  &&  “ (PaintHouseIIColorMinima costs_l n k i (c + 1 ) min1 min2 min1_color new_min1 (prev + (Znth c (Znth i costs_l inhabitant) 0) ) new_min1_color ) ”
  &&  (IntPtrArray2.missing_i costs n i row_ptr_2 costs_l )
  **  (((costs + (i * sizeof(PTR)))) # Ptr  |-> row_ptr_2)
  **  (IntArray.full row_ptr_2 ((@Zlength Z) ((Znth i costs_l inhabitant))) (Znth i costs_l inhabitant) )
) \/
(
forall (costs_l: (@list (@list Z))) (n: Z) (k: Z) (i: Z) (c: Z) (prev: Z) (min1_color: Z) (min2: Z) (min1: Z) (new_min1_color: Z) (new_min2: Z) (new_min1: Z)  `(Inhabited (@list Z)) (PreH1 : ((prev + (Znth c (Znth i costs_l inhabitant) 0) ) < new_min2)) (PreH2 : ((prev + (Znth c (Znth i costs_l inhabitant) 0) ) >= new_min1)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 1000)) (PreH7 : ((n * k ) <= 1000000)) (PreH8 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH9 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH10 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH11 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )) (PreH12 : (((@Zlength Z) ((Znth i costs_l inhabitant))) = k)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= c)) (PreH16 : (c < k)) (PreH17 : (0 <= prev)) (PreH18 : (prev <= 1000000000)) (PreH19 : (0 <= (Znth c (Znth i costs_l inhabitant) 0))) (PreH20 : ((Znth c (Znth i costs_l inhabitant) 0) <= 10000)) (PreH21 : ((prev + (Znth c (Znth i costs_l inhabitant) 0) ) <= 1000000000)) (PreH22 : (PaintHouseIIPrevSelection min1 min2 min1_color c prev )) (PreH23 : (0 <= i)) (PreH24 : (i <= n)) (PreH25 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color )) (PreH26 : (0 <= i)) (PreH27 : (i < n)) (PreH28 : (0 <= c)) (PreH29 : (c <= k)) (PreH30 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color )),
  TT && emp 
|--
  “ (PaintHouseIIColorMinima costs_l n k i (c + 1 ) min1 min2 min1_color new_min1 (prev + (Znth c (Znth i costs_l inhabitant) 0) ) new_min1_color ) ”
  &&  “ (0 <= new_min1) ”
  &&  “ (new_min1_color < k) ”
  &&  “ ((-1) <= new_min1_color) ”
  &&  emp
).

Definition paint_house_ii_entail_wit_4_2_split_goal_1 :=
forall (costs_l: (@list (@list Z))) (n: Z) (k: Z) (i: Z) (c: Z) (prev: Z) (min1_color: Z) (min2: Z) (min1: Z) (new_min1_color: Z) (new_min2: Z) (new_min1: Z)  `(Inhabited (@list Z)) (PreH1 : ((prev + (Znth c (Znth i costs_l inhabitant) 0) ) < new_min2)) (PreH2 : ((prev + (Znth c (Znth i costs_l inhabitant) 0) ) >= new_min1)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 1000)) (PreH7 : ((n * k ) <= 1000000)) (PreH8 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH9 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH10 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH11 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )) (PreH12 : (((@Zlength Z) ((Znth i costs_l inhabitant))) = k)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= c)) (PreH16 : (c < k)) (PreH17 : (0 <= prev)) (PreH18 : (prev <= 1000000000)) (PreH19 : (0 <= (Znth c (Znth i costs_l inhabitant) 0))) (PreH20 : ((Znth c (Znth i costs_l inhabitant) 0) <= 10000)) (PreH21 : ((prev + (Znth c (Znth i costs_l inhabitant) 0) ) <= 1000000000)) (PreH22 : (PaintHouseIIPrevSelection min1 min2 min1_color c prev )) (PreH23 : (0 <= i)) (PreH24 : (i <= n)) (PreH25 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color )) (PreH26 : (0 <= i)) (PreH27 : (i < n)) (PreH28 : (0 <= c)) (PreH29 : (c <= k)) (PreH30 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color )),
  (PaintHouseIIColorMinima costs_l n k i (c + 1 ) min1 min2 min1_color new_min1 (prev + (Znth c (Znth i costs_l inhabitant) 0) ) new_min1_color )
.

Definition paint_house_ii_entail_wit_4_2_split_goal_2 :=
forall (costs_l: (@list (@list Z))) (n: Z) (k: Z) (i: Z) (c: Z) (prev: Z) (min1_color: Z) (min2: Z) (min1: Z) (new_min1_color: Z) (new_min2: Z) (new_min1: Z)  `(Inhabited (@list Z)) (PreH1 : ((prev + (Znth c (Znth i costs_l inhabitant) 0) ) < new_min2)) (PreH2 : ((prev + (Znth c (Znth i costs_l inhabitant) 0) ) >= new_min1)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 1000)) (PreH7 : ((n * k ) <= 1000000)) (PreH8 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH9 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH10 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH11 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )) (PreH12 : (((@Zlength Z) ((Znth i costs_l inhabitant))) = k)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= c)) (PreH16 : (c < k)) (PreH17 : (0 <= prev)) (PreH18 : (prev <= 1000000000)) (PreH19 : (0 <= (Znth c (Znth i costs_l inhabitant) 0))) (PreH20 : ((Znth c (Znth i costs_l inhabitant) 0) <= 10000)) (PreH21 : ((prev + (Znth c (Znth i costs_l inhabitant) 0) ) <= 1000000000)) (PreH22 : (PaintHouseIIPrevSelection min1 min2 min1_color c prev )) (PreH23 : (0 <= i)) (PreH24 : (i <= n)) (PreH25 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color )) (PreH26 : (0 <= i)) (PreH27 : (i < n)) (PreH28 : (0 <= c)) (PreH29 : (c <= k)) (PreH30 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color )),
  (0 <= new_min1)
.

Definition paint_house_ii_entail_wit_4_2_split_goal_3 :=
forall (costs_l: (@list (@list Z))) (n: Z) (k: Z) (i: Z) (c: Z) (prev: Z) (min1_color: Z) (min2: Z) (min1: Z) (new_min1_color: Z) (new_min2: Z) (new_min1: Z)  `(Inhabited (@list Z)) (PreH1 : ((prev + (Znth c (Znth i costs_l inhabitant) 0) ) < new_min2)) (PreH2 : ((prev + (Znth c (Znth i costs_l inhabitant) 0) ) >= new_min1)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 1000)) (PreH7 : ((n * k ) <= 1000000)) (PreH8 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH9 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH10 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH11 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )) (PreH12 : (((@Zlength Z) ((Znth i costs_l inhabitant))) = k)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= c)) (PreH16 : (c < k)) (PreH17 : (0 <= prev)) (PreH18 : (prev <= 1000000000)) (PreH19 : (0 <= (Znth c (Znth i costs_l inhabitant) 0))) (PreH20 : ((Znth c (Znth i costs_l inhabitant) 0) <= 10000)) (PreH21 : ((prev + (Znth c (Znth i costs_l inhabitant) 0) ) <= 1000000000)) (PreH22 : (PaintHouseIIPrevSelection min1 min2 min1_color c prev )) (PreH23 : (0 <= i)) (PreH24 : (i <= n)) (PreH25 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color )) (PreH26 : (0 <= i)) (PreH27 : (i < n)) (PreH28 : (0 <= c)) (PreH29 : (c <= k)) (PreH30 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color )),
  (new_min1_color < k)
.

Definition paint_house_ii_entail_wit_4_2_split_goal_4 :=
forall (costs_l: (@list (@list Z))) (n: Z) (k: Z) (i: Z) (c: Z) (prev: Z) (min1_color: Z) (min2: Z) (min1: Z) (new_min1_color: Z) (new_min2: Z) (new_min1: Z)  `(Inhabited (@list Z)) (PreH1 : ((prev + (Znth c (Znth i costs_l inhabitant) 0) ) < new_min2)) (PreH2 : ((prev + (Znth c (Znth i costs_l inhabitant) 0) ) >= new_min1)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 1000)) (PreH7 : ((n * k ) <= 1000000)) (PreH8 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH9 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH10 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH11 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )) (PreH12 : (((@Zlength Z) ((Znth i costs_l inhabitant))) = k)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= c)) (PreH16 : (c < k)) (PreH17 : (0 <= prev)) (PreH18 : (prev <= 1000000000)) (PreH19 : (0 <= (Znth c (Znth i costs_l inhabitant) 0))) (PreH20 : ((Znth c (Znth i costs_l inhabitant) 0) <= 10000)) (PreH21 : ((prev + (Znth c (Znth i costs_l inhabitant) 0) ) <= 1000000000)) (PreH22 : (PaintHouseIIPrevSelection min1 min2 min1_color c prev )) (PreH23 : (0 <= i)) (PreH24 : (i <= n)) (PreH25 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color )) (PreH26 : (0 <= i)) (PreH27 : (i < n)) (PreH28 : (0 <= c)) (PreH29 : (c <= k)) (PreH30 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color )),
  ((-1) <= new_min1_color)
.

Definition paint_house_ii_entail_wit_4_3 :=
(
forall (costs_l: (@list (@list Z))) (costs: Z) (n: Z) (k: Z) (row_ptr: Z) (i: Z) (c: Z) (prev: Z) (min1_color: Z) (min2: Z) (min1: Z) (new_min1_color: Z) (new_min2: Z) (new_min1: Z)  `(Inhabited (@list Z)) (PreH1 : ((prev + (Znth c (Znth i costs_l inhabitant) 0) ) >= new_min2)) (PreH2 : ((prev + (Znth c (Znth i costs_l inhabitant) 0) ) >= new_min1)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 1000)) (PreH7 : ((n * k ) <= 1000000)) (PreH8 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH9 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH10 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH11 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )) (PreH12 : (((@Zlength Z) ((Znth i costs_l inhabitant))) = k)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= c)) (PreH16 : (c < k)) (PreH17 : (0 <= prev)) (PreH18 : (prev <= 1000000000)) (PreH19 : (0 <= (Znth c (Znth i costs_l inhabitant) 0))) (PreH20 : ((Znth c (Znth i costs_l inhabitant) 0) <= 10000)) (PreH21 : ((prev + (Znth c (Znth i costs_l inhabitant) 0) ) <= 1000000000)) (PreH22 : (PaintHouseIIPrevSelection min1 min2 min1_color c prev )) (PreH23 : (0 <= i)) (PreH24 : (i <= n)) (PreH25 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color )) (PreH26 : (0 <= i)) (PreH27 : (i < n)) (PreH28 : (0 <= c)) (PreH29 : (c <= k)) (PreH30 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color )),
  (IntArray.full row_ptr ((@Zlength Z) ((Znth i costs_l inhabitant))) (Znth i costs_l inhabitant) )
  **  (IntPtrArray2.missing_i costs n i row_ptr costs_l )
  **  (((costs + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  EX (row_ptr_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 1000) ”
  &&  “ ((n * k ) <= 1000000) ”
  &&  “ (((@Zlength (@list Z)) (costs_l)) = n) ”
  &&  “ ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) ) ”
  &&  “ ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l ) ”
  &&  “ ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l ) ”
  &&  “ (((@Zlength Z) ((Znth i costs_l inhabitant))) = k) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= c) ”
  &&  “ (c < k) ”
  &&  “ (0 <= prev) ”
  &&  “ (prev <= 1000000000) ”
  &&  “ (0 <= (prev + (Znth c (Znth i costs_l inhabitant) 0) )) ”
  &&  “ ((prev + (Znth c (Znth i costs_l inhabitant) 0) ) <= 1000000000) ”
  &&  “ ((prev + (Znth c (Znth i costs_l inhabitant) 0) ) = (prev + (Znth c (Znth i costs_l inhabitant) 0) )) ”
  &&  “ (PaintHouseIIPrevSelection min1 min2 min1_color c prev ) ”
  &&  “ ((-1) <= new_min1_color) ”
  &&  “ (new_min1_color < k) ”
  &&  “ (0 <= new_min1) ”
  &&  “ (new_min1 <= 1000000000) ”
  &&  “ (0 <= new_min2) ”
  &&  “ (new_min2 <= 1000000000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= (c + 1 )) ”
  &&  “ ((c + 1 ) <= k) ”
  &&  “ (PaintHouseIIColorMinima costs_l n k i (c + 1 ) min1 min2 min1_color new_min1 new_min2 new_min1_color ) ”
  &&  (IntPtrArray2.missing_i costs n i row_ptr_2 costs_l )
  **  (((costs + (i * sizeof(PTR)))) # Ptr  |-> row_ptr_2)
  **  (IntArray.full row_ptr_2 ((@Zlength Z) ((Znth i costs_l inhabitant))) (Znth i costs_l inhabitant) )
) \/
(
forall (costs_l: (@list (@list Z))) (n: Z) (k: Z) (i: Z) (c: Z) (prev: Z) (min1_color: Z) (min2: Z) (min1: Z) (new_min1_color: Z) (new_min2: Z) (new_min1: Z)  `(Inhabited (@list Z)) (PreH1 : ((prev + (Znth c (Znth i costs_l inhabitant) 0) ) >= new_min2)) (PreH2 : ((prev + (Znth c (Znth i costs_l inhabitant) 0) ) >= new_min1)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 1000)) (PreH7 : ((n * k ) <= 1000000)) (PreH8 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH9 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH10 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH11 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )) (PreH12 : (((@Zlength Z) ((Znth i costs_l inhabitant))) = k)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= c)) (PreH16 : (c < k)) (PreH17 : (0 <= prev)) (PreH18 : (prev <= 1000000000)) (PreH19 : (0 <= (Znth c (Znth i costs_l inhabitant) 0))) (PreH20 : ((Znth c (Znth i costs_l inhabitant) 0) <= 10000)) (PreH21 : ((prev + (Znth c (Znth i costs_l inhabitant) 0) ) <= 1000000000)) (PreH22 : (PaintHouseIIPrevSelection min1 min2 min1_color c prev )) (PreH23 : (0 <= i)) (PreH24 : (i <= n)) (PreH25 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color )) (PreH26 : (0 <= i)) (PreH27 : (i < n)) (PreH28 : (0 <= c)) (PreH29 : (c <= k)) (PreH30 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color )),
  TT && emp 
|--
  “ (PaintHouseIIColorMinima costs_l n k i (c + 1 ) min1 min2 min1_color new_min1 new_min2 new_min1_color ) ”
  &&  “ (0 <= new_min2) ”
  &&  “ (0 <= new_min1) ”
  &&  “ (new_min1_color < k) ”
  &&  “ ((-1) <= new_min1_color) ”
  &&  emp
).

Definition paint_house_ii_entail_wit_4_3_split_goal_1 :=
forall (costs_l: (@list (@list Z))) (n: Z) (k: Z) (i: Z) (c: Z) (prev: Z) (min1_color: Z) (min2: Z) (min1: Z) (new_min1_color: Z) (new_min2: Z) (new_min1: Z)  `(Inhabited (@list Z)) (PreH1 : ((prev + (Znth c (Znth i costs_l inhabitant) 0) ) >= new_min2)) (PreH2 : ((prev + (Znth c (Znth i costs_l inhabitant) 0) ) >= new_min1)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 1000)) (PreH7 : ((n * k ) <= 1000000)) (PreH8 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH9 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH10 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH11 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )) (PreH12 : (((@Zlength Z) ((Znth i costs_l inhabitant))) = k)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= c)) (PreH16 : (c < k)) (PreH17 : (0 <= prev)) (PreH18 : (prev <= 1000000000)) (PreH19 : (0 <= (Znth c (Znth i costs_l inhabitant) 0))) (PreH20 : ((Znth c (Znth i costs_l inhabitant) 0) <= 10000)) (PreH21 : ((prev + (Znth c (Znth i costs_l inhabitant) 0) ) <= 1000000000)) (PreH22 : (PaintHouseIIPrevSelection min1 min2 min1_color c prev )) (PreH23 : (0 <= i)) (PreH24 : (i <= n)) (PreH25 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color )) (PreH26 : (0 <= i)) (PreH27 : (i < n)) (PreH28 : (0 <= c)) (PreH29 : (c <= k)) (PreH30 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color )),
  (PaintHouseIIColorMinima costs_l n k i (c + 1 ) min1 min2 min1_color new_min1 new_min2 new_min1_color )
.

Definition paint_house_ii_entail_wit_4_3_split_goal_2 :=
forall (costs_l: (@list (@list Z))) (n: Z) (k: Z) (i: Z) (c: Z) (prev: Z) (min1_color: Z) (min2: Z) (min1: Z) (new_min1_color: Z) (new_min2: Z) (new_min1: Z)  `(Inhabited (@list Z)) (PreH1 : ((prev + (Znth c (Znth i costs_l inhabitant) 0) ) >= new_min2)) (PreH2 : ((prev + (Znth c (Znth i costs_l inhabitant) 0) ) >= new_min1)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 1000)) (PreH7 : ((n * k ) <= 1000000)) (PreH8 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH9 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH10 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH11 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )) (PreH12 : (((@Zlength Z) ((Znth i costs_l inhabitant))) = k)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= c)) (PreH16 : (c < k)) (PreH17 : (0 <= prev)) (PreH18 : (prev <= 1000000000)) (PreH19 : (0 <= (Znth c (Znth i costs_l inhabitant) 0))) (PreH20 : ((Znth c (Znth i costs_l inhabitant) 0) <= 10000)) (PreH21 : ((prev + (Znth c (Znth i costs_l inhabitant) 0) ) <= 1000000000)) (PreH22 : (PaintHouseIIPrevSelection min1 min2 min1_color c prev )) (PreH23 : (0 <= i)) (PreH24 : (i <= n)) (PreH25 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color )) (PreH26 : (0 <= i)) (PreH27 : (i < n)) (PreH28 : (0 <= c)) (PreH29 : (c <= k)) (PreH30 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color )),
  (0 <= new_min2)
.

Definition paint_house_ii_entail_wit_4_3_split_goal_3 :=
forall (costs_l: (@list (@list Z))) (n: Z) (k: Z) (i: Z) (c: Z) (prev: Z) (min1_color: Z) (min2: Z) (min1: Z) (new_min1_color: Z) (new_min2: Z) (new_min1: Z)  `(Inhabited (@list Z)) (PreH1 : ((prev + (Znth c (Znth i costs_l inhabitant) 0) ) >= new_min2)) (PreH2 : ((prev + (Znth c (Znth i costs_l inhabitant) 0) ) >= new_min1)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 1000)) (PreH7 : ((n * k ) <= 1000000)) (PreH8 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH9 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH10 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH11 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )) (PreH12 : (((@Zlength Z) ((Znth i costs_l inhabitant))) = k)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= c)) (PreH16 : (c < k)) (PreH17 : (0 <= prev)) (PreH18 : (prev <= 1000000000)) (PreH19 : (0 <= (Znth c (Znth i costs_l inhabitant) 0))) (PreH20 : ((Znth c (Znth i costs_l inhabitant) 0) <= 10000)) (PreH21 : ((prev + (Znth c (Znth i costs_l inhabitant) 0) ) <= 1000000000)) (PreH22 : (PaintHouseIIPrevSelection min1 min2 min1_color c prev )) (PreH23 : (0 <= i)) (PreH24 : (i <= n)) (PreH25 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color )) (PreH26 : (0 <= i)) (PreH27 : (i < n)) (PreH28 : (0 <= c)) (PreH29 : (c <= k)) (PreH30 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color )),
  (0 <= new_min1)
.

Definition paint_house_ii_entail_wit_4_3_split_goal_4 :=
forall (costs_l: (@list (@list Z))) (n: Z) (k: Z) (i: Z) (c: Z) (prev: Z) (min1_color: Z) (min2: Z) (min1: Z) (new_min1_color: Z) (new_min2: Z) (new_min1: Z)  `(Inhabited (@list Z)) (PreH1 : ((prev + (Znth c (Znth i costs_l inhabitant) 0) ) >= new_min2)) (PreH2 : ((prev + (Znth c (Znth i costs_l inhabitant) 0) ) >= new_min1)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 1000)) (PreH7 : ((n * k ) <= 1000000)) (PreH8 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH9 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH10 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH11 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )) (PreH12 : (((@Zlength Z) ((Znth i costs_l inhabitant))) = k)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= c)) (PreH16 : (c < k)) (PreH17 : (0 <= prev)) (PreH18 : (prev <= 1000000000)) (PreH19 : (0 <= (Znth c (Znth i costs_l inhabitant) 0))) (PreH20 : ((Znth c (Znth i costs_l inhabitant) 0) <= 10000)) (PreH21 : ((prev + (Znth c (Znth i costs_l inhabitant) 0) ) <= 1000000000)) (PreH22 : (PaintHouseIIPrevSelection min1 min2 min1_color c prev )) (PreH23 : (0 <= i)) (PreH24 : (i <= n)) (PreH25 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color )) (PreH26 : (0 <= i)) (PreH27 : (i < n)) (PreH28 : (0 <= c)) (PreH29 : (c <= k)) (PreH30 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color )),
  (new_min1_color < k)
.

Definition paint_house_ii_entail_wit_4_3_split_goal_5 :=
forall (costs_l: (@list (@list Z))) (n: Z) (k: Z) (i: Z) (c: Z) (prev: Z) (min1_color: Z) (min2: Z) (min1: Z) (new_min1_color: Z) (new_min2: Z) (new_min1: Z)  `(Inhabited (@list Z)) (PreH1 : ((prev + (Znth c (Znth i costs_l inhabitant) 0) ) >= new_min2)) (PreH2 : ((prev + (Znth c (Znth i costs_l inhabitant) 0) ) >= new_min1)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 1000)) (PreH7 : ((n * k ) <= 1000000)) (PreH8 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH9 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH10 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH11 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )) (PreH12 : (((@Zlength Z) ((Znth i costs_l inhabitant))) = k)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= c)) (PreH16 : (c < k)) (PreH17 : (0 <= prev)) (PreH18 : (prev <= 1000000000)) (PreH19 : (0 <= (Znth c (Znth i costs_l inhabitant) 0))) (PreH20 : ((Znth c (Znth i costs_l inhabitant) 0) <= 10000)) (PreH21 : ((prev + (Znth c (Znth i costs_l inhabitant) 0) ) <= 1000000000)) (PreH22 : (PaintHouseIIPrevSelection min1 min2 min1_color c prev )) (PreH23 : (0 <= i)) (PreH24 : (i <= n)) (PreH25 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color )) (PreH26 : (0 <= i)) (PreH27 : (i < n)) (PreH28 : (0 <= c)) (PreH29 : (c <= k)) (PreH30 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color )),
  ((-1) <= new_min1_color)
.

Definition paint_house_ii_entail_wit_5 :=
(
forall (costs_l: (@list (@list Z))) (costs: Z) (n: Z) (k: Z) (row_ptr: Z) (i: Z) (c: Z) (prev: Z) (total: Z) (min1_color: Z) (min2: Z) (min1: Z) (new_min1_color: Z) (new_min1: Z) (new_min2: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (2 <= k)) (PreH4 : (k <= 1000)) (PreH5 : ((n * k ) <= 1000000)) (PreH6 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH7 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH8 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH9 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )) (PreH10 : (((@Zlength Z) ((Znth i costs_l inhabitant))) = k)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= c)) (PreH14 : (c < k)) (PreH15 : (0 <= prev)) (PreH16 : (prev <= 1000000000)) (PreH17 : (0 <= total)) (PreH18 : (total <= 1000000000)) (PreH19 : (total = (prev + (Znth c (Znth i costs_l inhabitant) 0) ))) (PreH20 : (PaintHouseIIPrevSelection min1 min2 min1_color c prev )) (PreH21 : ((-1) <= new_min1_color)) (PreH22 : (new_min1_color < k)) (PreH23 : (0 <= new_min1)) (PreH24 : (new_min1 <= 1000000000)) (PreH25 : (0 <= new_min2)) (PreH26 : (new_min2 <= 1000000000)) (PreH27 : (0 <= i)) (PreH28 : (i <= n)) (PreH29 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color )) (PreH30 : (0 <= i)) (PreH31 : (i < n)) (PreH32 : (0 <= (c + 1 ))) (PreH33 : ((c + 1 ) <= k)) (PreH34 : (PaintHouseIIColorMinima costs_l n k i (c + 1 ) min1 min2 min1_color new_min1 new_min2 new_min1_color )),
  (IntPtrArray2.missing_i costs n i row_ptr costs_l )
  **  (((costs + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr ((@Zlength Z) ((Znth i costs_l inhabitant))) (Znth i costs_l inhabitant) )
|--
  EX (row_ptr_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 1000) ”
  &&  “ ((n * k ) <= 1000000) ”
  &&  “ (((@Zlength (@list Z)) (costs_l)) = n) ”
  &&  “ ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) ) ”
  &&  “ ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l ) ”
  &&  “ ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l ) ”
  &&  “ (((@Zlength Z) ((Znth i costs_l inhabitant))) = k) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= (c + 1 )) ”
  &&  “ ((c + 1 ) <= k) ”
  &&  “ ((-1) <= min1_color) ”
  &&  “ (min1_color < k) ”
  &&  “ (0 <= min1) ”
  &&  “ (min1 <= 1000000000) ”
  &&  “ (0 <= min2) ”
  &&  “ (min2 <= 1000000000) ”
  &&  “ ((-1) <= new_min1_color) ”
  &&  “ (new_min1_color < k) ”
  &&  “ (0 <= new_min1) ”
  &&  “ (new_min1 <= 1000000000) ”
  &&  “ (0 <= new_min2) ”
  &&  “ (new_min2 <= 1000000000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= (c + 1 )) ”
  &&  “ ((c + 1 ) <= k) ”
  &&  “ (PaintHouseIIColorMinima costs_l n k i (c + 1 ) min1 min2 min1_color new_min1 new_min2 new_min1_color ) ”
  &&  (IntPtrArray2.missing_i costs n i row_ptr_2 costs_l )
  **  (((costs + (i * sizeof(PTR)))) # Ptr  |-> row_ptr_2)
  **  (IntArray.full row_ptr_2 ((@Zlength Z) ((Znth i costs_l inhabitant))) (Znth i costs_l inhabitant) )
) \/
(
forall (costs_l: (@list (@list Z))) (n: Z) (k: Z) (i: Z) (c: Z) (prev: Z) (total: Z) (min1_color: Z) (min2: Z) (min1: Z) (new_min1_color: Z) (new_min1: Z) (new_min2: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (2 <= k)) (PreH4 : (k <= 1000)) (PreH5 : ((n * k ) <= 1000000)) (PreH6 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH7 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH8 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH9 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )) (PreH10 : (((@Zlength Z) ((Znth i costs_l inhabitant))) = k)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= c)) (PreH14 : (c < k)) (PreH15 : (0 <= prev)) (PreH16 : (prev <= 1000000000)) (PreH17 : (0 <= total)) (PreH18 : (total <= 1000000000)) (PreH19 : (total = (prev + (Znth c (Znth i costs_l inhabitant) 0) ))) (PreH20 : (PaintHouseIIPrevSelection min1 min2 min1_color c prev )) (PreH21 : ((-1) <= new_min1_color)) (PreH22 : (new_min1_color < k)) (PreH23 : (0 <= new_min1)) (PreH24 : (new_min1 <= 1000000000)) (PreH25 : (0 <= new_min2)) (PreH26 : (new_min2 <= 1000000000)) (PreH27 : (0 <= i)) (PreH28 : (i <= n)) (PreH29 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color )) (PreH30 : (0 <= i)) (PreH31 : (i < n)) (PreH32 : (0 <= (c + 1 ))) (PreH33 : ((c + 1 ) <= k)) (PreH34 : (PaintHouseIIColorMinima costs_l n k i (c + 1 ) min1 min2 min1_color new_min1 new_min2 new_min1_color )),
  TT && emp 
|--
  “ (min2 <= 1000000000) ”
  &&  “ (0 <= min2) ”
  &&  “ (min1 <= 1000000000) ”
  &&  “ (0 <= min1) ”
  &&  “ (min1_color < k) ”
  &&  “ ((-1) <= min1_color) ”
  &&  emp
).

Definition paint_house_ii_entail_wit_5_split_goal_1 :=
forall (costs_l: (@list (@list Z))) (n: Z) (k: Z) (i: Z) (c: Z) (prev: Z) (total: Z) (min1_color: Z) (min2: Z) (min1: Z) (new_min1_color: Z) (new_min1: Z) (new_min2: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (2 <= k)) (PreH4 : (k <= 1000)) (PreH5 : ((n * k ) <= 1000000)) (PreH6 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH7 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH8 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH9 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )) (PreH10 : (((@Zlength Z) ((Znth i costs_l inhabitant))) = k)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= c)) (PreH14 : (c < k)) (PreH15 : (0 <= prev)) (PreH16 : (prev <= 1000000000)) (PreH17 : (0 <= total)) (PreH18 : (total <= 1000000000)) (PreH19 : (total = (prev + (Znth c (Znth i costs_l inhabitant) 0) ))) (PreH20 : (PaintHouseIIPrevSelection min1 min2 min1_color c prev )) (PreH21 : ((-1) <= new_min1_color)) (PreH22 : (new_min1_color < k)) (PreH23 : (0 <= new_min1)) (PreH24 : (new_min1 <= 1000000000)) (PreH25 : (0 <= new_min2)) (PreH26 : (new_min2 <= 1000000000)) (PreH27 : (0 <= i)) (PreH28 : (i <= n)) (PreH29 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color )) (PreH30 : (0 <= i)) (PreH31 : (i < n)) (PreH32 : (0 <= (c + 1 ))) (PreH33 : ((c + 1 ) <= k)) (PreH34 : (PaintHouseIIColorMinima costs_l n k i (c + 1 ) min1 min2 min1_color new_min1 new_min2 new_min1_color )),
  (min2 <= 1000000000)
.

Definition paint_house_ii_entail_wit_5_split_goal_2 :=
forall (costs_l: (@list (@list Z))) (n: Z) (k: Z) (i: Z) (c: Z) (prev: Z) (total: Z) (min1_color: Z) (min2: Z) (min1: Z) (new_min1_color: Z) (new_min1: Z) (new_min2: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (2 <= k)) (PreH4 : (k <= 1000)) (PreH5 : ((n * k ) <= 1000000)) (PreH6 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH7 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH8 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH9 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )) (PreH10 : (((@Zlength Z) ((Znth i costs_l inhabitant))) = k)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= c)) (PreH14 : (c < k)) (PreH15 : (0 <= prev)) (PreH16 : (prev <= 1000000000)) (PreH17 : (0 <= total)) (PreH18 : (total <= 1000000000)) (PreH19 : (total = (prev + (Znth c (Znth i costs_l inhabitant) 0) ))) (PreH20 : (PaintHouseIIPrevSelection min1 min2 min1_color c prev )) (PreH21 : ((-1) <= new_min1_color)) (PreH22 : (new_min1_color < k)) (PreH23 : (0 <= new_min1)) (PreH24 : (new_min1 <= 1000000000)) (PreH25 : (0 <= new_min2)) (PreH26 : (new_min2 <= 1000000000)) (PreH27 : (0 <= i)) (PreH28 : (i <= n)) (PreH29 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color )) (PreH30 : (0 <= i)) (PreH31 : (i < n)) (PreH32 : (0 <= (c + 1 ))) (PreH33 : ((c + 1 ) <= k)) (PreH34 : (PaintHouseIIColorMinima costs_l n k i (c + 1 ) min1 min2 min1_color new_min1 new_min2 new_min1_color )),
  (0 <= min2)
.

Definition paint_house_ii_entail_wit_5_split_goal_3 :=
forall (costs_l: (@list (@list Z))) (n: Z) (k: Z) (i: Z) (c: Z) (prev: Z) (total: Z) (min1_color: Z) (min2: Z) (min1: Z) (new_min1_color: Z) (new_min1: Z) (new_min2: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (2 <= k)) (PreH4 : (k <= 1000)) (PreH5 : ((n * k ) <= 1000000)) (PreH6 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH7 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH8 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH9 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )) (PreH10 : (((@Zlength Z) ((Znth i costs_l inhabitant))) = k)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= c)) (PreH14 : (c < k)) (PreH15 : (0 <= prev)) (PreH16 : (prev <= 1000000000)) (PreH17 : (0 <= total)) (PreH18 : (total <= 1000000000)) (PreH19 : (total = (prev + (Znth c (Znth i costs_l inhabitant) 0) ))) (PreH20 : (PaintHouseIIPrevSelection min1 min2 min1_color c prev )) (PreH21 : ((-1) <= new_min1_color)) (PreH22 : (new_min1_color < k)) (PreH23 : (0 <= new_min1)) (PreH24 : (new_min1 <= 1000000000)) (PreH25 : (0 <= new_min2)) (PreH26 : (new_min2 <= 1000000000)) (PreH27 : (0 <= i)) (PreH28 : (i <= n)) (PreH29 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color )) (PreH30 : (0 <= i)) (PreH31 : (i < n)) (PreH32 : (0 <= (c + 1 ))) (PreH33 : ((c + 1 ) <= k)) (PreH34 : (PaintHouseIIColorMinima costs_l n k i (c + 1 ) min1 min2 min1_color new_min1 new_min2 new_min1_color )),
  (min1 <= 1000000000)
.

Definition paint_house_ii_entail_wit_5_split_goal_4 :=
forall (costs_l: (@list (@list Z))) (n: Z) (k: Z) (i: Z) (c: Z) (prev: Z) (total: Z) (min1_color: Z) (min2: Z) (min1: Z) (new_min1_color: Z) (new_min1: Z) (new_min2: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (2 <= k)) (PreH4 : (k <= 1000)) (PreH5 : ((n * k ) <= 1000000)) (PreH6 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH7 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH8 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH9 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )) (PreH10 : (((@Zlength Z) ((Znth i costs_l inhabitant))) = k)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= c)) (PreH14 : (c < k)) (PreH15 : (0 <= prev)) (PreH16 : (prev <= 1000000000)) (PreH17 : (0 <= total)) (PreH18 : (total <= 1000000000)) (PreH19 : (total = (prev + (Znth c (Znth i costs_l inhabitant) 0) ))) (PreH20 : (PaintHouseIIPrevSelection min1 min2 min1_color c prev )) (PreH21 : ((-1) <= new_min1_color)) (PreH22 : (new_min1_color < k)) (PreH23 : (0 <= new_min1)) (PreH24 : (new_min1 <= 1000000000)) (PreH25 : (0 <= new_min2)) (PreH26 : (new_min2 <= 1000000000)) (PreH27 : (0 <= i)) (PreH28 : (i <= n)) (PreH29 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color )) (PreH30 : (0 <= i)) (PreH31 : (i < n)) (PreH32 : (0 <= (c + 1 ))) (PreH33 : ((c + 1 ) <= k)) (PreH34 : (PaintHouseIIColorMinima costs_l n k i (c + 1 ) min1 min2 min1_color new_min1 new_min2 new_min1_color )),
  (0 <= min1)
.

Definition paint_house_ii_entail_wit_5_split_goal_5 :=
forall (costs_l: (@list (@list Z))) (n: Z) (k: Z) (i: Z) (c: Z) (prev: Z) (total: Z) (min1_color: Z) (min2: Z) (min1: Z) (new_min1_color: Z) (new_min1: Z) (new_min2: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (2 <= k)) (PreH4 : (k <= 1000)) (PreH5 : ((n * k ) <= 1000000)) (PreH6 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH7 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH8 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH9 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )) (PreH10 : (((@Zlength Z) ((Znth i costs_l inhabitant))) = k)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= c)) (PreH14 : (c < k)) (PreH15 : (0 <= prev)) (PreH16 : (prev <= 1000000000)) (PreH17 : (0 <= total)) (PreH18 : (total <= 1000000000)) (PreH19 : (total = (prev + (Znth c (Znth i costs_l inhabitant) 0) ))) (PreH20 : (PaintHouseIIPrevSelection min1 min2 min1_color c prev )) (PreH21 : ((-1) <= new_min1_color)) (PreH22 : (new_min1_color < k)) (PreH23 : (0 <= new_min1)) (PreH24 : (new_min1 <= 1000000000)) (PreH25 : (0 <= new_min2)) (PreH26 : (new_min2 <= 1000000000)) (PreH27 : (0 <= i)) (PreH28 : (i <= n)) (PreH29 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color )) (PreH30 : (0 <= i)) (PreH31 : (i < n)) (PreH32 : (0 <= (c + 1 ))) (PreH33 : ((c + 1 ) <= k)) (PreH34 : (PaintHouseIIColorMinima costs_l n k i (c + 1 ) min1 min2 min1_color new_min1 new_min2 new_min1_color )),
  (min1_color < k)
.

Definition paint_house_ii_entail_wit_5_split_goal_6 :=
forall (costs_l: (@list (@list Z))) (n: Z) (k: Z) (i: Z) (c: Z) (prev: Z) (total: Z) (min1_color: Z) (min2: Z) (min1: Z) (new_min1_color: Z) (new_min1: Z) (new_min2: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (2 <= k)) (PreH4 : (k <= 1000)) (PreH5 : ((n * k ) <= 1000000)) (PreH6 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH7 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH8 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH9 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )) (PreH10 : (((@Zlength Z) ((Znth i costs_l inhabitant))) = k)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= c)) (PreH14 : (c < k)) (PreH15 : (0 <= prev)) (PreH16 : (prev <= 1000000000)) (PreH17 : (0 <= total)) (PreH18 : (total <= 1000000000)) (PreH19 : (total = (prev + (Znth c (Znth i costs_l inhabitant) 0) ))) (PreH20 : (PaintHouseIIPrevSelection min1 min2 min1_color c prev )) (PreH21 : ((-1) <= new_min1_color)) (PreH22 : (new_min1_color < k)) (PreH23 : (0 <= new_min1)) (PreH24 : (new_min1 <= 1000000000)) (PreH25 : (0 <= new_min2)) (PreH26 : (new_min2 <= 1000000000)) (PreH27 : (0 <= i)) (PreH28 : (i <= n)) (PreH29 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color )) (PreH30 : (0 <= i)) (PreH31 : (i < n)) (PreH32 : (0 <= (c + 1 ))) (PreH33 : ((c + 1 ) <= k)) (PreH34 : (PaintHouseIIColorMinima costs_l n k i (c + 1 ) min1 min2 min1_color new_min1 new_min2 new_min1_color )),
  ((-1) <= min1_color)
.

Definition paint_house_ii_entail_wit_6 :=
(
forall (costs_l: (@list (@list Z))) (costs: Z) (n: Z) (k: Z) (row_ptr: Z) (i: Z) (c: Z) (min1_color: Z) (min1: Z) (min2: Z) (new_min1_color: Z) (new_min1: Z) (new_min2: Z)  `(Inhabited (@list Z)) (PreH1 : (c >= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 1000)) (PreH6 : ((n * k ) <= 1000000)) (PreH7 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH8 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH9 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH10 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )) (PreH11 : (((@Zlength Z) ((Znth i costs_l inhabitant))) = k)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= c)) (PreH15 : (c <= k)) (PreH16 : ((-1) <= min1_color)) (PreH17 : (min1_color < k)) (PreH18 : (0 <= min1)) (PreH19 : (min1 <= 1000000000)) (PreH20 : (0 <= min2)) (PreH21 : (min2 <= 1000000000)) (PreH22 : ((-1) <= new_min1_color)) (PreH23 : (new_min1_color < k)) (PreH24 : (0 <= new_min1)) (PreH25 : (new_min1 <= 1000000000)) (PreH26 : (0 <= new_min2)) (PreH27 : (new_min2 <= 1000000000)) (PreH28 : (0 <= i)) (PreH29 : (i <= n)) (PreH30 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color )) (PreH31 : (0 <= i)) (PreH32 : (i < n)) (PreH33 : (0 <= c)) (PreH34 : (c <= k)) (PreH35 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color )),
  (IntPtrArray2.missing_i costs n i row_ptr costs_l )
  **  (((costs + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr ((@Zlength Z) ((Znth i costs_l inhabitant))) (Znth i costs_l inhabitant) )
|--
  “ (1 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 1000) ”
  &&  “ ((n * k ) <= 1000000) ”
  &&  “ (((@Zlength (@list Z)) (costs_l)) = n) ”
  &&  “ ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) ) ”
  &&  “ ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l ) ”
  &&  “ ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ ((-1) <= new_min1_color) ”
  &&  “ (new_min1_color < k) ”
  &&  “ (0 <= new_min1) ”
  &&  “ (new_min1 <= 1000000000) ”
  &&  “ (0 <= new_min2) ”
  &&  “ (new_min2 <= 1000000000) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (PaintHouseIIRowMinima costs_l n k (i + 1 ) new_min1 new_min2 new_min1_color ) ”
  &&  (IntPtrArray2.full costs n costs_l )
) \/
(
forall (costs_l: (@list (@list Z))) (costs: Z) (n: Z) (k: Z) (row_ptr: Z) (i: Z) (c: Z) (min1_color: Z) (min1: Z) (min2: Z) (new_min1_color: Z) (new_min1: Z) (new_min2: Z)  `(Inhabited (@list Z)) (PreH1 : (c >= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 1000)) (PreH6 : ((n * k ) <= 1000000)) (PreH7 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH8 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH9 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH10 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )) (PreH11 : (((@Zlength Z) ((Znth i costs_l inhabitant))) = k)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= c)) (PreH15 : (c <= k)) (PreH16 : ((-1) <= min1_color)) (PreH17 : (min1_color < k)) (PreH18 : (0 <= min1)) (PreH19 : (min1 <= 1000000000)) (PreH20 : (0 <= min2)) (PreH21 : (min2 <= 1000000000)) (PreH22 : ((-1) <= new_min1_color)) (PreH23 : (new_min1_color < k)) (PreH24 : (0 <= new_min1)) (PreH25 : (new_min1 <= 1000000000)) (PreH26 : (0 <= new_min2)) (PreH27 : (new_min2 <= 1000000000)) (PreH28 : (0 <= i)) (PreH29 : (i <= n)) (PreH30 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color )) (PreH31 : (0 <= i)) (PreH32 : (i < n)) (PreH33 : (0 <= c)) (PreH34 : (c <= k)) (PreH35 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color )),
  (IntPtrArray2.missing_i costs n i row_ptr costs_l )
  **  (((costs + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr ((@Zlength Z) ((Znth i costs_l inhabitant))) (Znth i costs_l inhabitant) )
|--
  “ (PaintHouseIIRowMinima costs_l n k (i + 1 ) new_min1 new_min2 new_min1_color ) ”
  &&  (IntPtrArray2.full costs n costs_l )
).

Definition paint_house_ii_entail_wit_6_split_goal_1 :=
forall (costs_l: (@list (@list Z))) (costs: Z) (n: Z) (k: Z) (row_ptr: Z) (i: Z) (c: Z) (min1_color: Z) (min1: Z) (min2: Z) (new_min1_color: Z) (new_min1: Z) (new_min2: Z)  `(Inhabited (@list Z)) (PreH1 : (c >= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 1000)) (PreH6 : ((n * k ) <= 1000000)) (PreH7 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH8 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH9 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH10 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )) (PreH11 : (((@Zlength Z) ((Znth i costs_l inhabitant))) = k)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= c)) (PreH15 : (c <= k)) (PreH16 : ((-1) <= min1_color)) (PreH17 : (min1_color < k)) (PreH18 : (0 <= min1)) (PreH19 : (min1 <= 1000000000)) (PreH20 : (0 <= min2)) (PreH21 : (min2 <= 1000000000)) (PreH22 : ((-1) <= new_min1_color)) (PreH23 : (new_min1_color < k)) (PreH24 : (0 <= new_min1)) (PreH25 : (new_min1 <= 1000000000)) (PreH26 : (0 <= new_min2)) (PreH27 : (new_min2 <= 1000000000)) (PreH28 : (0 <= i)) (PreH29 : (i <= n)) (PreH30 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color )) (PreH31 : (0 <= i)) (PreH32 : (i < n)) (PreH33 : (0 <= c)) (PreH34 : (c <= k)) (PreH35 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color )),
  (IntPtrArray2.missing_i costs n i row_ptr costs_l )
  **  (((costs + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr ((@Zlength Z) ((Znth i costs_l inhabitant))) (Znth i costs_l inhabitant) )
|--
  “ (PaintHouseIIRowMinima costs_l n k (i + 1 ) new_min1 new_min2 new_min1_color ) ”
.

Definition paint_house_ii_entail_wit_6_split_goal_spatial :=
forall (costs_l: (@list (@list Z))) (costs: Z) (n: Z) (k: Z) (row_ptr: Z) (i: Z) (c: Z) (min1_color: Z) (min1: Z) (min2: Z) (new_min1_color: Z) (new_min1: Z) (new_min2: Z)  `(Inhabited (@list Z)) (PreH1 : (c >= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 1000)) (PreH6 : ((n * k ) <= 1000000)) (PreH7 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH8 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH9 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH10 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )) (PreH11 : (((@Zlength Z) ((Znth i costs_l inhabitant))) = k)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= c)) (PreH15 : (c <= k)) (PreH16 : ((-1) <= min1_color)) (PreH17 : (min1_color < k)) (PreH18 : (0 <= min1)) (PreH19 : (min1 <= 1000000000)) (PreH20 : (0 <= min2)) (PreH21 : (min2 <= 1000000000)) (PreH22 : ((-1) <= new_min1_color)) (PreH23 : (new_min1_color < k)) (PreH24 : (0 <= new_min1)) (PreH25 : (new_min1 <= 1000000000)) (PreH26 : (0 <= new_min2)) (PreH27 : (new_min2 <= 1000000000)) (PreH28 : (0 <= i)) (PreH29 : (i <= n)) (PreH30 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color )) (PreH31 : (0 <= i)) (PreH32 : (i < n)) (PreH33 : (0 <= c)) (PreH34 : (c <= k)) (PreH35 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color )),
  (IntPtrArray2.missing_i costs n i row_ptr costs_l )
  **  (((costs + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr ((@Zlength Z) ((Znth i costs_l inhabitant))) (Znth i costs_l inhabitant) )
|--
  (IntPtrArray2.full costs n costs_l )
.

Definition paint_house_ii_return_wit_1 :=
(
forall (costs_l: (@list (@list Z))) (costs: Z) (n: Z) (k: Z) (i: Z) (min1_color: Z) (min1: Z) (min2: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 1000)) (PreH6 : ((n * k ) <= 1000000)) (PreH7 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH8 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH9 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH10 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : ((-1) <= min1_color)) (PreH14 : (min1_color < k)) (PreH15 : (0 <= min1)) (PreH16 : (min1 <= 1000000000)) (PreH17 : (0 <= min2)) (PreH18 : (min2 <= 1000000000)) (PreH19 : (0 <= i)) (PreH20 : (i <= n)) (PreH21 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color )),
  (IntPtrArray2.full costs n costs_l )
|--
  “ (PaintHouseIIOptimalCost costs_l n k min1 ) ”
  &&  (IntPtrArray2.full costs n costs_l )
) \/
(
forall (costs_l: (@list (@list Z))) (n: Z) (k: Z) (i: Z) (min1_color: Z) (min1: Z) (min2: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 1000)) (PreH6 : ((n * k ) <= 1000000)) (PreH7 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH8 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH9 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH10 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : ((-1) <= min1_color)) (PreH14 : (min1_color < k)) (PreH15 : (0 <= min1)) (PreH16 : (min1 <= 1000000000)) (PreH17 : (0 <= min2)) (PreH18 : (min2 <= 1000000000)) (PreH19 : (0 <= i)) (PreH20 : (i <= n)) (PreH21 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color )),
  TT && emp 
|--
  “ (PaintHouseIIOptimalCost costs_l n k min1 ) ”
  &&  emp
).

Definition paint_house_ii_return_wit_1_split_goal_1 :=
forall (costs_l: (@list (@list Z))) (n: Z) (k: Z) (i: Z) (min1_color: Z) (min1: Z) (min2: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 1000)) (PreH6 : ((n * k ) <= 1000000)) (PreH7 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH8 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH9 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH10 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : ((-1) <= min1_color)) (PreH14 : (min1_color < k)) (PreH15 : (0 <= min1)) (PreH16 : (min1 <= 1000000000)) (PreH17 : (0 <= min2)) (PreH18 : (min2 <= 1000000000)) (PreH19 : (0 <= i)) (PreH20 : (i <= n)) (PreH21 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color )),
  (PaintHouseIIOptimalCost costs_l n k min1 )
.

Definition paint_house_ii_partial_solve_wit_1 :=
forall (costs_l: (@list (@list Z))) (costs: Z) (n: Z) (k: Z) (row_ptr: Z) (i: Z) (c: Z) (prev: Z) (min1_color: Z) (min2: Z) (min1: Z) (new_min1_color: Z) (new_min2: Z) (new_min1: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (2 <= k)) (PreH4 : (k <= 1000)) (PreH5 : ((n * k ) <= 1000000)) (PreH6 : (((@Zlength (@list Z)) (costs_l)) = n)) (PreH7 : ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) )) (PreH8 : ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l )) (PreH9 : ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l )) (PreH10 : (((@Zlength Z) ((Znth i costs_l inhabitant))) = k)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= c)) (PreH14 : (c < k)) (PreH15 : (0 <= prev)) (PreH16 : (prev <= 1000000000)) (PreH17 : (0 <= (Znth c (Znth i costs_l inhabitant) 0))) (PreH18 : ((Znth c (Znth i costs_l inhabitant) 0) <= 10000)) (PreH19 : ((prev + (Znth c (Znth i costs_l inhabitant) 0) ) <= 1000000000)) (PreH20 : (PaintHouseIIPrevSelection min1 min2 min1_color c prev )) (PreH21 : (0 <= i)) (PreH22 : (i <= n)) (PreH23 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color )) (PreH24 : (0 <= i)) (PreH25 : (i < n)) (PreH26 : (0 <= c)) (PreH27 : (c <= k)) (PreH28 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color )),
  (IntPtrArray2.missing_i costs n i row_ptr costs_l )
  **  (((costs + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr ((@Zlength Z) ((Znth i costs_l inhabitant))) (Znth i costs_l inhabitant) )
|--
  “ (1 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 1000) ”
  &&  “ ((n * k ) <= 1000000) ”
  &&  “ (((@Zlength (@list Z)) (costs_l)) = n) ”
  &&  “ ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) ) ”
  &&  “ ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l ) ”
  &&  “ ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l ) ”
  &&  “ (((@Zlength Z) ((Znth i costs_l inhabitant))) = k) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= c) ”
  &&  “ (c < k) ”
  &&  “ (0 <= prev) ”
  &&  “ (prev <= 1000000000) ”
  &&  “ (0 <= (Znth c (Znth i costs_l inhabitant) 0)) ”
  &&  “ ((Znth c (Znth i costs_l inhabitant) 0) <= 10000) ”
  &&  “ ((prev + (Znth c (Znth i costs_l inhabitant) 0) ) <= 1000000000) ”
  &&  “ (PaintHouseIIPrevSelection min1 min2 min1_color c prev ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= k) ”
  &&  “ (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color ) ”
  &&  (((row_ptr + (c * sizeof(INT)))) # Int  |-> (Znth c (Znth i costs_l inhabitant) 0))
  **  (IntArray.missing_i row_ptr c 0 ((@Zlength Z) ((Znth i costs_l inhabitant))) (Znth i costs_l inhabitant) )
  **  (IntPtrArray2.missing_i costs n i row_ptr costs_l )
  **  (((costs + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
.

Module Type VC_Correct.

Include int_ptr_array2_Strategy_Correct.

Axiom proof_of_paint_house_ii_safety_wit_1 : paint_house_ii_safety_wit_1.
Axiom proof_of_paint_house_ii_safety_wit_2 : paint_house_ii_safety_wit_2.
Axiom proof_of_paint_house_ii_safety_wit_3 : paint_house_ii_safety_wit_3.
Axiom proof_of_paint_house_ii_safety_wit_4 : paint_house_ii_safety_wit_4.
Axiom proof_of_paint_house_ii_safety_wit_5 : paint_house_ii_safety_wit_5.
Axiom proof_of_paint_house_ii_safety_wit_6 : paint_house_ii_safety_wit_6.
Axiom proof_of_paint_house_ii_safety_wit_7 : paint_house_ii_safety_wit_7.
Axiom proof_of_paint_house_ii_safety_wit_8 : paint_house_ii_safety_wit_8.
Axiom proof_of_paint_house_ii_safety_wit_9 : paint_house_ii_safety_wit_9.
Axiom proof_of_paint_house_ii_safety_wit_10 : paint_house_ii_safety_wit_10.
Axiom proof_of_paint_house_ii_safety_wit_11 : paint_house_ii_safety_wit_11.
Axiom proof_of_paint_house_ii_safety_wit_12 : paint_house_ii_safety_wit_12.
Axiom proof_of_paint_house_ii_safety_wit_13 : paint_house_ii_safety_wit_13.
Axiom proof_of_paint_house_ii_safety_wit_14 : paint_house_ii_safety_wit_14.
Axiom proof_of_paint_house_ii_safety_wit_15 : paint_house_ii_safety_wit_15.
Axiom proof_of_paint_house_ii_entail_wit_1 : paint_house_ii_entail_wit_1.
Axiom proof_of_paint_house_ii_entail_wit_2 : paint_house_ii_entail_wit_2.
Axiom proof_of_paint_house_ii_entail_wit_3_1 : paint_house_ii_entail_wit_3_1.
Axiom proof_of_paint_house_ii_entail_wit_3_2 : paint_house_ii_entail_wit_3_2.
Axiom proof_of_paint_house_ii_entail_wit_4_1 : paint_house_ii_entail_wit_4_1.
Axiom proof_of_paint_house_ii_entail_wit_4_2 : paint_house_ii_entail_wit_4_2.
Axiom proof_of_paint_house_ii_entail_wit_4_3 : paint_house_ii_entail_wit_4_3.
Axiom proof_of_paint_house_ii_entail_wit_5 : paint_house_ii_entail_wit_5.
Axiom proof_of_paint_house_ii_entail_wit_6 : paint_house_ii_entail_wit_6.
Axiom proof_of_paint_house_ii_return_wit_1 : paint_house_ii_return_wit_1.
Axiom proof_of_paint_house_ii_partial_solve_wit_1 : paint_house_ii_partial_solve_wit_1.

End VC_Correct.
