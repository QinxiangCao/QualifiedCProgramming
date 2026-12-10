From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_lib.
Local Open Scope sac.

Module Specs.
Module zeroOneKnapsack.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (weights_l: (@list Z)),
ALL (values_l: (@list Z)),
HoareFun ([ * i32;  * i32; i32; i32], i32)%ctype
  (fun '((_ as weights), ((_ as values), ((_ as n), (_ as capacity)))) =>
  (“ (0 <= n) ”
  &&  “ (n <= 300) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 300) ”
  &&  “ (((@Zlength Z) (weights_l)) = n) ”
  &&  “ (((@Zlength Z) (values_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) weights_l ) ”
  &&  “ ((@Forall Z) (Z.ge ((capacity + 1 ))) weights_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) values_l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) values_l ) ”
  &&  (IntArray.full weights n weights_l )
  **  (IntArray.full values n values_l )))
  (fun '((_ as weights), ((_ as values), ((_ as n), (_ as capacity)))) retval =>
  (“ (KnapsackMaxValue weights_l values_l n capacity retval ) ”
  &&  (IntArray.full weights n weights_l )
  **  (IntArray.full values n values_l )))
  F.
End zeroOneKnapsack.
End Specs.

Module FnPtrSpec.
Module zeroOneKnapsack.
Definition default : Assertion :=
  func_ptr_spec ( &( "zeroOneKnapsack" ) ) Specs.zeroOneKnapsack.default.
End zeroOneKnapsack.
End FnPtrSpec.

(*----- Function zeroOneKnapsack -----*)

Definition zeroOneKnapsack_safety_wit_1 :=
forall (weights_l: (@list Z)) (values_l: (@list Z)) (weights: Z) (values: Z) (n: Z) (capacity: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= 300)) (PreH3 : (0 <= capacity)) (PreH4 : (capacity <= 300)) (PreH5 : (((@Zlength Z) (weights_l)) = n)) (PreH6 : (((@Zlength Z) (values_l)) = n)) (PreH7 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH8 : ((@Forall Z) (Z.ge ((capacity + 1 ))) weights_l )) (PreH9 : ((@Forall Z) (Z.le (0)) values_l )) (PreH10 : ((@Forall Z) (Z.ge (10000)) values_l )),
  ((( &( "width" ) )) # Int  |->_)
  **  (IntArray.undef_full ( &( "dp" ) ) 90601 )
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  (IntArray.full weights n weights_l )
  **  (IntArray.full values n values_l )
|--
  “ ((capacity + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (capacity + 1 )) ”
.

Definition zeroOneKnapsack_safety_wit_2 :=
forall (weights_l: (@list Z)) (values_l: (@list Z)) (weights: Z) (values: Z) (n: Z) (capacity: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= 300)) (PreH3 : (0 <= capacity)) (PreH4 : (capacity <= 300)) (PreH5 : (((@Zlength Z) (weights_l)) = n)) (PreH6 : (((@Zlength Z) (values_l)) = n)) (PreH7 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH8 : ((@Forall Z) (Z.ge ((capacity + 1 ))) weights_l )) (PreH9 : ((@Forall Z) (Z.le (0)) values_l )) (PreH10 : ((@Forall Z) (Z.ge (10000)) values_l )),
  ((( &( "width" ) )) # Int  |->_)
  **  (IntArray.undef_full ( &( "dp" ) ) 90601 )
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  (IntArray.full weights n weights_l )
  **  (IntArray.full values n values_l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition zeroOneKnapsack_safety_wit_3 :=
forall (weights_l: (@list Z)) (values_l: (@list Z)) (weights: Z) (values: Z) (n: Z) (capacity: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= 300)) (PreH3 : (0 <= capacity)) (PreH4 : (capacity <= 300)) (PreH5 : (((@Zlength Z) (weights_l)) = n)) (PreH6 : (((@Zlength Z) (values_l)) = n)) (PreH7 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH8 : ((@Forall Z) (Z.ge ((capacity + 1 ))) weights_l )) (PreH9 : ((@Forall Z) (Z.le (0)) values_l )) (PreH10 : ((@Forall Z) (Z.ge (10000)) values_l )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "width" ) )) # Int  |-> (capacity + 1 ))
  **  (IntArray.undef_full ( &( "dp" ) ) 90601 )
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  (IntArray.full weights n weights_l )
  **  (IntArray.full values n values_l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition zeroOneKnapsack_safety_wit_4 :=
forall (weights_l: (@list Z)) (values_l: (@list Z)) (weights: Z) (values: Z) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z)  (PreH1 : (i <= n)) (PreH2 : (width = (capacity + 1 ))) (PreH3 : (0 <= n)) (PreH4 : (n <= 300)) (PreH5 : (0 <= capacity)) (PreH6 : (capacity <= 300)) (PreH7 : (0 <= i)) (PreH8 : (i <= (n + 1 ))) (PreH9 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH10 : ((@Forall Z) (Z.le (0)) values_l )) (PreH11 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH12 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH13 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH14 : (KnapsackRowsDone weights_l values_l capacity dp_l i )),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full weights n weights_l )
  **  (IntArray.full values n values_l )
  **  (IntArray.seg ( &( "dp" ) ) 0 (i * width ) dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i * width ) ((n + 1 ) * (capacity + 1 ) ) )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition zeroOneKnapsack_safety_wit_5 :=
forall (weights_l: (@list Z)) (values_l: (@list Z)) (weights: Z) (values: Z) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <= capacity)) (PreH2 : (width = (capacity + 1 ))) (PreH3 : (0 <= n)) (PreH4 : (n <= 300)) (PreH5 : (0 <= capacity)) (PreH6 : (capacity <= 300)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= j)) (PreH10 : (j <= (capacity + 1 ))) (PreH11 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH12 : ((@Forall Z) (Z.le (0)) values_l )) (PreH13 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH14 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH15 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH16 : (KnapsackRowProgress weights_l values_l capacity dp_l i j )),
  ((( &( "idx" ) )) # Int  |->_)
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full weights n weights_l )
  **  (IntArray.full values n values_l )
  **  (IntArray.seg ( &( "dp" ) ) 0 ((i * width ) + j ) dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((i * width ) + j ) ((n + 1 ) * (capacity + 1 ) ) )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
|--
  “ (((i * width ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i * width ) + j )) ”
.

Definition zeroOneKnapsack_safety_wit_6 :=
forall (weights_l: (@list Z)) (values_l: (@list Z)) (weights: Z) (values: Z) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <= capacity)) (PreH2 : (width = (capacity + 1 ))) (PreH3 : (0 <= n)) (PreH4 : (n <= 300)) (PreH5 : (0 <= capacity)) (PreH6 : (capacity <= 300)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= j)) (PreH10 : (j <= (capacity + 1 ))) (PreH11 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH12 : ((@Forall Z) (Z.le (0)) values_l )) (PreH13 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH14 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH15 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH16 : (KnapsackRowProgress weights_l values_l capacity dp_l i j )),
  ((( &( "idx" ) )) # Int  |->_)
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full weights n weights_l )
  **  (IntArray.full values n values_l )
  **  (IntArray.seg ( &( "dp" ) ) 0 ((i * width ) + j ) dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((i * width ) + j ) ((n + 1 ) * (capacity + 1 ) ) )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
|--
  “ ((i * width ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i * width )) ”
.

Definition zeroOneKnapsack_safety_wit_7 :=
forall (weights_l: (@list Z)) (values_l: (@list Z)) (weights: Z) (values: Z) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (0 <= ((i * width ) + j ))) (PreH2 : (((i * width ) + j ) < ((n + 1 ) * (capacity + 1 ) ))) (PreH3 : (j <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (width <= INT_MAX)) (PreH6 : (capacity <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (j >= INT_MIN)) (PreH9 : (i >= INT_MIN)) (PreH10 : (width >= INT_MIN)) (PreH11 : (capacity >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (j <= capacity)) (PreH14 : (width = (capacity + 1 ))) (PreH15 : (0 <= n)) (PreH16 : (n <= 300)) (PreH17 : (0 <= capacity)) (PreH18 : (capacity <= 300)) (PreH19 : (0 <= i)) (PreH20 : (i <= n)) (PreH21 : (0 <= j)) (PreH22 : (j <= (capacity + 1 ))) (PreH23 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH24 : ((@Forall Z) (Z.le (0)) values_l )) (PreH25 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH26 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH27 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH28 : (KnapsackRowProgress weights_l values_l capacity dp_l i j )),
  ((( &( "idx" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full weights n weights_l )
  **  (IntArray.full values n values_l )
  **  (IntArray.seg ( &( "dp" ) ) 0 ((i * width ) + j ) dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((i * width ) + j ) ((n + 1 ) * (capacity + 1 ) ) )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition zeroOneKnapsack_safety_wit_8 :=
forall (weights_l: (@list Z)) (values_l: (@list Z)) (weights: Z) (values: Z) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i = 0)) (PreH2 : (0 <= ((i * width ) + j ))) (PreH3 : (((i * width ) + j ) < ((n + 1 ) * (capacity + 1 ) ))) (PreH4 : (j <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (width <= INT_MAX)) (PreH7 : (capacity <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (j >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (width >= INT_MIN)) (PreH12 : (capacity >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (j <= capacity)) (PreH15 : (width = (capacity + 1 ))) (PreH16 : (0 <= n)) (PreH17 : (n <= 300)) (PreH18 : (0 <= capacity)) (PreH19 : (capacity <= 300)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (0 <= j)) (PreH23 : (j <= (capacity + 1 ))) (PreH24 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH25 : ((@Forall Z) (Z.le (0)) values_l )) (PreH26 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH27 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH28 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH29 : (KnapsackRowProgress weights_l values_l capacity dp_l i j )),
  ((( &( "idx" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full weights n weights_l )
  **  (IntArray.full values n values_l )
  **  (IntArray.seg ( &( "dp" ) ) 0 ((i * width ) + j ) dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((i * width ) + j ) ((n + 1 ) * (capacity + 1 ) ) )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition zeroOneKnapsack_safety_wit_9 :=
forall (weights_l: (@list Z)) (values_l: (@list Z)) (weights: Z) (values: Z) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i <> 0)) (PreH2 : (0 <= ((i * width ) + j ))) (PreH3 : (((i * width ) + j ) < ((n + 1 ) * (capacity + 1 ) ))) (PreH4 : (j <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (width <= INT_MAX)) (PreH7 : (capacity <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (j >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (width >= INT_MIN)) (PreH12 : (capacity >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (j <= capacity)) (PreH15 : (width = (capacity + 1 ))) (PreH16 : (0 <= n)) (PreH17 : (n <= 300)) (PreH18 : (0 <= capacity)) (PreH19 : (capacity <= 300)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (0 <= j)) (PreH23 : (j <= (capacity + 1 ))) (PreH24 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH25 : ((@Forall Z) (Z.le (0)) values_l )) (PreH26 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH27 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH28 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH29 : (KnapsackRowProgress weights_l values_l capacity dp_l i j )),
  ((( &( "idx" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full weights n weights_l )
  **  (IntArray.full values n values_l )
  **  (IntArray.seg ( &( "dp" ) ) 0 ((i * width ) + j ) dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((i * width ) + j ) ((n + 1 ) * (capacity + 1 ) ) )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition zeroOneKnapsack_safety_wit_10 :=
forall (weights_l: (@list Z)) (values_l: (@list Z)) (weights: Z) (values: Z) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j = 0)) (PreH2 : (i <> 0)) (PreH3 : (0 <= ((i * width ) + j ))) (PreH4 : (((i * width ) + j ) < ((n + 1 ) * (capacity + 1 ) ))) (PreH5 : (j <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (width <= INT_MAX)) (PreH8 : (capacity <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (j >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (width >= INT_MIN)) (PreH13 : (capacity >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (j <= capacity)) (PreH16 : (width = (capacity + 1 ))) (PreH17 : (0 <= n)) (PreH18 : (n <= 300)) (PreH19 : (0 <= capacity)) (PreH20 : (capacity <= 300)) (PreH21 : (0 <= i)) (PreH22 : (i <= n)) (PreH23 : (0 <= j)) (PreH24 : (j <= (capacity + 1 ))) (PreH25 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH26 : ((@Forall Z) (Z.le (0)) values_l )) (PreH27 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH28 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH29 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH30 : (KnapsackRowProgress weights_l values_l capacity dp_l i j )),
  ((( &( "idx" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full weights n weights_l )
  **  (IntArray.full values n values_l )
  **  (IntArray.seg ( &( "dp" ) ) 0 ((i * width ) + j ) dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((i * width ) + j ) ((n + 1 ) * (capacity + 1 ) ) )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition zeroOneKnapsack_safety_wit_11 :=
forall (weights_l: (@list Z)) (values_l: (@list Z)) (weights: Z) (values: Z) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <> 0)) (PreH2 : (i <> 0)) (PreH3 : (0 <= ((i * width ) + j ))) (PreH4 : (((i * width ) + j ) < ((n + 1 ) * (capacity + 1 ) ))) (PreH5 : (j <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (width <= INT_MAX)) (PreH8 : (capacity <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (j >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (width >= INT_MIN)) (PreH13 : (capacity >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (j <= capacity)) (PreH16 : (width = (capacity + 1 ))) (PreH17 : (0 <= n)) (PreH18 : (n <= 300)) (PreH19 : (0 <= capacity)) (PreH20 : (capacity <= 300)) (PreH21 : (0 <= i)) (PreH22 : (i <= n)) (PreH23 : (0 <= j)) (PreH24 : (j <= (capacity + 1 ))) (PreH25 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH26 : ((@Forall Z) (Z.le (0)) values_l )) (PreH27 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH28 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH29 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH30 : (KnapsackRowProgress weights_l values_l capacity dp_l i j )),
  ((( &( "item" ) )) # Int  |->_)
  **  ((( &( "idx" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full weights n weights_l )
  **  (IntArray.full values n values_l )
  **  (IntArray.seg ( &( "dp" ) ) 0 ((i * width ) + j ) dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((i * width ) + j ) ((n + 1 ) * (capacity + 1 ) ) )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition zeroOneKnapsack_safety_wit_12 :=
forall (weights_l: (@list Z)) (values_l: (@list Z)) (weights: Z) (values: Z) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <> 0)) (PreH2 : (i <> 0)) (PreH3 : (0 <= ((i * width ) + j ))) (PreH4 : (((i * width ) + j ) < ((n + 1 ) * (capacity + 1 ) ))) (PreH5 : (j <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (width <= INT_MAX)) (PreH8 : (capacity <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (j >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (width >= INT_MIN)) (PreH13 : (capacity >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (j <= capacity)) (PreH16 : (width = (capacity + 1 ))) (PreH17 : (0 <= n)) (PreH18 : (n <= 300)) (PreH19 : (0 <= capacity)) (PreH20 : (capacity <= 300)) (PreH21 : (0 <= i)) (PreH22 : (i <= n)) (PreH23 : (0 <= j)) (PreH24 : (j <= (capacity + 1 ))) (PreH25 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH26 : ((@Forall Z) (Z.le (0)) values_l )) (PreH27 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH28 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH29 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH30 : (KnapsackRowProgress weights_l values_l capacity dp_l i j )),
  ((( &( "item" ) )) # Int  |->_)
  **  ((( &( "idx" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full weights n weights_l )
  **  (IntArray.full values n values_l )
  **  (IntArray.seg ( &( "dp" ) ) 0 ((i * width ) + j ) dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((i * width ) + j ) ((n + 1 ) * (capacity + 1 ) ) )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition zeroOneKnapsack_safety_wit_13 :=
forall (weights_l: (@list Z)) (values_l: (@list Z)) (weights: Z) (values: Z) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (0 <= (((i - 1 ) * width ) + j ))) (PreH2 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH3 : (((i * width ) + j ) <= INT_MAX)) (PreH4 : ((i - 1 ) <= INT_MAX)) (PreH5 : ((Znth (i - 1 ) weights_l 0) <= INT_MAX)) (PreH6 : ((Znth (i - 1 ) values_l 0) <= INT_MAX)) (PreH7 : (((i * width ) + j ) >= INT_MIN)) (PreH8 : ((i - 1 ) >= INT_MIN)) (PreH9 : ((Znth (i - 1 ) weights_l 0) >= INT_MIN)) (PreH10 : ((Znth (i - 1 ) values_l 0) >= INT_MIN)) (PreH11 : (j <> 0)) (PreH12 : (i <> 0)) (PreH13 : (0 <= ((i * width ) + j ))) (PreH14 : (((i * width ) + j ) < ((n + 1 ) * (capacity + 1 ) ))) (PreH15 : (j <= INT_MAX)) (PreH16 : (i <= INT_MAX)) (PreH17 : (width <= INT_MAX)) (PreH18 : (capacity <= INT_MAX)) (PreH19 : (n <= INT_MAX)) (PreH20 : (j >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (width >= INT_MIN)) (PreH23 : (capacity >= INT_MIN)) (PreH24 : (n >= INT_MIN)) (PreH25 : (j <= capacity)) (PreH26 : (width = (capacity + 1 ))) (PreH27 : (0 <= n)) (PreH28 : (n <= 300)) (PreH29 : (0 <= capacity)) (PreH30 : (capacity <= 300)) (PreH31 : (0 <= i)) (PreH32 : (i <= n)) (PreH33 : (0 <= j)) (PreH34 : (j <= (capacity + 1 ))) (PreH35 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH36 : ((@Forall Z) (Z.le (0)) values_l )) (PreH37 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH38 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH39 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH40 : (KnapsackRowProgress weights_l values_l capacity dp_l i j )),
  ((( &( "without" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full values n values_l )
  **  ((( &( "v" ) )) # Int  |-> (Znth (i - 1 ) values_l 0))
  **  (IntArray.full weights n weights_l )
  **  ((( &( "w" ) )) # Int  |-> (Znth (i - 1 ) weights_l 0))
  **  ((( &( "item" ) )) # Int  |-> (i - 1 ))
  **  ((( &( "idx" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  (IntArray.seg ( &( "dp" ) ) 0 ((i * width ) + j ) dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((i * width ) + j ) ((n + 1 ) * (capacity + 1 ) ) )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
|--
  “ ((((i - 1 ) * width ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((i - 1 ) * width ) + j )) ”
.

Definition zeroOneKnapsack_safety_wit_14 :=
forall (weights_l: (@list Z)) (values_l: (@list Z)) (weights: Z) (values: Z) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (0 <= (((i - 1 ) * width ) + j ))) (PreH2 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH3 : (((i * width ) + j ) <= INT_MAX)) (PreH4 : ((i - 1 ) <= INT_MAX)) (PreH5 : ((Znth (i - 1 ) weights_l 0) <= INT_MAX)) (PreH6 : ((Znth (i - 1 ) values_l 0) <= INT_MAX)) (PreH7 : (((i * width ) + j ) >= INT_MIN)) (PreH8 : ((i - 1 ) >= INT_MIN)) (PreH9 : ((Znth (i - 1 ) weights_l 0) >= INT_MIN)) (PreH10 : ((Znth (i - 1 ) values_l 0) >= INT_MIN)) (PreH11 : (j <> 0)) (PreH12 : (i <> 0)) (PreH13 : (0 <= ((i * width ) + j ))) (PreH14 : (((i * width ) + j ) < ((n + 1 ) * (capacity + 1 ) ))) (PreH15 : (j <= INT_MAX)) (PreH16 : (i <= INT_MAX)) (PreH17 : (width <= INT_MAX)) (PreH18 : (capacity <= INT_MAX)) (PreH19 : (n <= INT_MAX)) (PreH20 : (j >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (width >= INT_MIN)) (PreH23 : (capacity >= INT_MIN)) (PreH24 : (n >= INT_MIN)) (PreH25 : (j <= capacity)) (PreH26 : (width = (capacity + 1 ))) (PreH27 : (0 <= n)) (PreH28 : (n <= 300)) (PreH29 : (0 <= capacity)) (PreH30 : (capacity <= 300)) (PreH31 : (0 <= i)) (PreH32 : (i <= n)) (PreH33 : (0 <= j)) (PreH34 : (j <= (capacity + 1 ))) (PreH35 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH36 : ((@Forall Z) (Z.le (0)) values_l )) (PreH37 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH38 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH39 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH40 : (KnapsackRowProgress weights_l values_l capacity dp_l i j )),
  ((( &( "without" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full values n values_l )
  **  ((( &( "v" ) )) # Int  |-> (Znth (i - 1 ) values_l 0))
  **  (IntArray.full weights n weights_l )
  **  ((( &( "w" ) )) # Int  |-> (Znth (i - 1 ) weights_l 0))
  **  ((( &( "item" ) )) # Int  |-> (i - 1 ))
  **  ((( &( "idx" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  (IntArray.seg ( &( "dp" ) ) 0 ((i * width ) + j ) dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((i * width ) + j ) ((n + 1 ) * (capacity + 1 ) ) )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
|--
  “ (((i - 1 ) * width ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i - 1 ) * width )) ”
.

Definition zeroOneKnapsack_safety_wit_15 :=
forall (weights_l: (@list Z)) (values_l: (@list Z)) (weights: Z) (values: Z) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (0 <= (((i - 1 ) * width ) + j ))) (PreH2 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH3 : (((i * width ) + j ) <= INT_MAX)) (PreH4 : ((i - 1 ) <= INT_MAX)) (PreH5 : ((Znth (i - 1 ) weights_l 0) <= INT_MAX)) (PreH6 : ((Znth (i - 1 ) values_l 0) <= INT_MAX)) (PreH7 : (((i * width ) + j ) >= INT_MIN)) (PreH8 : ((i - 1 ) >= INT_MIN)) (PreH9 : ((Znth (i - 1 ) weights_l 0) >= INT_MIN)) (PreH10 : ((Znth (i - 1 ) values_l 0) >= INT_MIN)) (PreH11 : (j <> 0)) (PreH12 : (i <> 0)) (PreH13 : (0 <= ((i * width ) + j ))) (PreH14 : (((i * width ) + j ) < ((n + 1 ) * (capacity + 1 ) ))) (PreH15 : (j <= INT_MAX)) (PreH16 : (i <= INT_MAX)) (PreH17 : (width <= INT_MAX)) (PreH18 : (capacity <= INT_MAX)) (PreH19 : (n <= INT_MAX)) (PreH20 : (j >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (width >= INT_MIN)) (PreH23 : (capacity >= INT_MIN)) (PreH24 : (n >= INT_MIN)) (PreH25 : (j <= capacity)) (PreH26 : (width = (capacity + 1 ))) (PreH27 : (0 <= n)) (PreH28 : (n <= 300)) (PreH29 : (0 <= capacity)) (PreH30 : (capacity <= 300)) (PreH31 : (0 <= i)) (PreH32 : (i <= n)) (PreH33 : (0 <= j)) (PreH34 : (j <= (capacity + 1 ))) (PreH35 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH36 : ((@Forall Z) (Z.le (0)) values_l )) (PreH37 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH38 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH39 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH40 : (KnapsackRowProgress weights_l values_l capacity dp_l i j )),
  ((( &( "without" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full values n values_l )
  **  ((( &( "v" ) )) # Int  |-> (Znth (i - 1 ) values_l 0))
  **  (IntArray.full weights n weights_l )
  **  ((( &( "w" ) )) # Int  |-> (Znth (i - 1 ) weights_l 0))
  **  ((( &( "item" ) )) # Int  |-> (i - 1 ))
  **  ((( &( "idx" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  (IntArray.seg ( &( "dp" ) ) 0 ((i * width ) + j ) dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((i * width ) + j ) ((n + 1 ) * (capacity + 1 ) ) )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition zeroOneKnapsack_safety_wit_16 :=
forall (weights_l: (@list Z)) (values_l: (@list Z)) (weights: Z) (values: Z) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (0 <= (((i - 1 ) * width ) + j ))) (PreH2 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH3 : (((i * width ) + j ) <= INT_MAX)) (PreH4 : ((i - 1 ) <= INT_MAX)) (PreH5 : ((Znth (i - 1 ) weights_l 0) <= INT_MAX)) (PreH6 : ((Znth (i - 1 ) values_l 0) <= INT_MAX)) (PreH7 : (((i * width ) + j ) >= INT_MIN)) (PreH8 : ((i - 1 ) >= INT_MIN)) (PreH9 : ((Znth (i - 1 ) weights_l 0) >= INT_MIN)) (PreH10 : ((Znth (i - 1 ) values_l 0) >= INT_MIN)) (PreH11 : (j <> 0)) (PreH12 : (i <> 0)) (PreH13 : (0 <= ((i * width ) + j ))) (PreH14 : (((i * width ) + j ) < ((n + 1 ) * (capacity + 1 ) ))) (PreH15 : (j <= INT_MAX)) (PreH16 : (i <= INT_MAX)) (PreH17 : (width <= INT_MAX)) (PreH18 : (capacity <= INT_MAX)) (PreH19 : (n <= INT_MAX)) (PreH20 : (j >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (width >= INT_MIN)) (PreH23 : (capacity >= INT_MIN)) (PreH24 : (n >= INT_MIN)) (PreH25 : (j <= capacity)) (PreH26 : (width = (capacity + 1 ))) (PreH27 : (0 <= n)) (PreH28 : (n <= 300)) (PreH29 : (0 <= capacity)) (PreH30 : (capacity <= 300)) (PreH31 : (0 <= i)) (PreH32 : (i <= n)) (PreH33 : (0 <= j)) (PreH34 : (j <= (capacity + 1 ))) (PreH35 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH36 : ((@Forall Z) (Z.le (0)) values_l )) (PreH37 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH38 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH39 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH40 : (KnapsackRowProgress weights_l values_l capacity dp_l i j )),
  ((( &( "without" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full values n values_l )
  **  ((( &( "v" ) )) # Int  |-> (Znth (i - 1 ) values_l 0))
  **  (IntArray.full weights n weights_l )
  **  ((( &( "w" ) )) # Int  |-> (Znth (i - 1 ) weights_l 0))
  **  ((( &( "item" ) )) # Int  |-> (i - 1 ))
  **  ((( &( "idx" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  (IntArray.seg ( &( "dp" ) ) 0 ((i * width ) + j ) dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((i * width ) + j ) ((n + 1 ) * (capacity + 1 ) ) )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition zeroOneKnapsack_safety_wit_17 :=
forall (weights_l: (@list Z)) (values_l: (@list Z)) (weights: Z) (values: Z) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (0 <= (((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ))) (PreH2 : ((((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ) < ((i * width ) + j ))) (PreH3 : ((Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0) <= INT_MAX)) (PreH4 : ((Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0) >= INT_MIN)) (PreH5 : ((Znth (i - 1 ) weights_l 0) <= j)) (PreH6 : (0 <= (((i - 1 ) * width ) + j ))) (PreH7 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH8 : (((i * width ) + j ) <= INT_MAX)) (PreH9 : ((i - 1 ) <= INT_MAX)) (PreH10 : ((Znth (i - 1 ) weights_l 0) <= INT_MAX)) (PreH11 : ((Znth (i - 1 ) values_l 0) <= INT_MAX)) (PreH12 : (((i * width ) + j ) >= INT_MIN)) (PreH13 : ((i - 1 ) >= INT_MIN)) (PreH14 : ((Znth (i - 1 ) weights_l 0) >= INT_MIN)) (PreH15 : ((Znth (i - 1 ) values_l 0) >= INT_MIN)) (PreH16 : (j <> 0)) (PreH17 : (i <> 0)) (PreH18 : (0 <= ((i * width ) + j ))) (PreH19 : (((i * width ) + j ) < ((n + 1 ) * (capacity + 1 ) ))) (PreH20 : (j <= INT_MAX)) (PreH21 : (i <= INT_MAX)) (PreH22 : (width <= INT_MAX)) (PreH23 : (capacity <= INT_MAX)) (PreH24 : (n <= INT_MAX)) (PreH25 : (j >= INT_MIN)) (PreH26 : (i >= INT_MIN)) (PreH27 : (width >= INT_MIN)) (PreH28 : (capacity >= INT_MIN)) (PreH29 : (n >= INT_MIN)) (PreH30 : (j <= capacity)) (PreH31 : (width = (capacity + 1 ))) (PreH32 : (0 <= n)) (PreH33 : (n <= 300)) (PreH34 : (0 <= capacity)) (PreH35 : (capacity <= 300)) (PreH36 : (0 <= i)) (PreH37 : (i <= n)) (PreH38 : (0 <= j)) (PreH39 : (j <= (capacity + 1 ))) (PreH40 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH41 : ((@Forall Z) (Z.le (0)) values_l )) (PreH42 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH43 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH44 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH45 : (KnapsackRowProgress weights_l values_l capacity dp_l i j )),
  ((( &( "prev" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "w" ) )) # Int  |-> (Znth (i - 1 ) weights_l 0))
  **  (IntArray.seg ( &( "dp" ) ) 0 ((i * width ) + j ) dp_l )
  **  ((( &( "without" ) )) # Int  |-> (Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0))
  **  (IntArray.full values n values_l )
  **  ((( &( "v" ) )) # Int  |-> (Znth (i - 1 ) values_l 0))
  **  (IntArray.full weights n weights_l )
  **  ((( &( "item" ) )) # Int  |-> (i - 1 ))
  **  ((( &( "idx" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  (IntArray.undef_seg ( &( "dp" ) ) ((i * width ) + j ) ((n + 1 ) * (capacity + 1 ) ) )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
|--
  “ ((((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) )) ”
.

Definition zeroOneKnapsack_safety_wit_18 :=
forall (weights_l: (@list Z)) (values_l: (@list Z)) (weights: Z) (values: Z) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (0 <= (((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ))) (PreH2 : ((((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ) < ((i * width ) + j ))) (PreH3 : ((Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0) <= INT_MAX)) (PreH4 : ((Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0) >= INT_MIN)) (PreH5 : ((Znth (i - 1 ) weights_l 0) <= j)) (PreH6 : (0 <= (((i - 1 ) * width ) + j ))) (PreH7 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH8 : (((i * width ) + j ) <= INT_MAX)) (PreH9 : ((i - 1 ) <= INT_MAX)) (PreH10 : ((Znth (i - 1 ) weights_l 0) <= INT_MAX)) (PreH11 : ((Znth (i - 1 ) values_l 0) <= INT_MAX)) (PreH12 : (((i * width ) + j ) >= INT_MIN)) (PreH13 : ((i - 1 ) >= INT_MIN)) (PreH14 : ((Znth (i - 1 ) weights_l 0) >= INT_MIN)) (PreH15 : ((Znth (i - 1 ) values_l 0) >= INT_MIN)) (PreH16 : (j <> 0)) (PreH17 : (i <> 0)) (PreH18 : (0 <= ((i * width ) + j ))) (PreH19 : (((i * width ) + j ) < ((n + 1 ) * (capacity + 1 ) ))) (PreH20 : (j <= INT_MAX)) (PreH21 : (i <= INT_MAX)) (PreH22 : (width <= INT_MAX)) (PreH23 : (capacity <= INT_MAX)) (PreH24 : (n <= INT_MAX)) (PreH25 : (j >= INT_MIN)) (PreH26 : (i >= INT_MIN)) (PreH27 : (width >= INT_MIN)) (PreH28 : (capacity >= INT_MIN)) (PreH29 : (n >= INT_MIN)) (PreH30 : (j <= capacity)) (PreH31 : (width = (capacity + 1 ))) (PreH32 : (0 <= n)) (PreH33 : (n <= 300)) (PreH34 : (0 <= capacity)) (PreH35 : (capacity <= 300)) (PreH36 : (0 <= i)) (PreH37 : (i <= n)) (PreH38 : (0 <= j)) (PreH39 : (j <= (capacity + 1 ))) (PreH40 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH41 : ((@Forall Z) (Z.le (0)) values_l )) (PreH42 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH43 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH44 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH45 : (KnapsackRowProgress weights_l values_l capacity dp_l i j )),
  ((( &( "prev" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "w" ) )) # Int  |-> (Znth (i - 1 ) weights_l 0))
  **  (IntArray.seg ( &( "dp" ) ) 0 ((i * width ) + j ) dp_l )
  **  ((( &( "without" ) )) # Int  |-> (Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0))
  **  (IntArray.full values n values_l )
  **  ((( &( "v" ) )) # Int  |-> (Znth (i - 1 ) values_l 0))
  **  (IntArray.full weights n weights_l )
  **  ((( &( "item" ) )) # Int  |-> (i - 1 ))
  **  ((( &( "idx" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  (IntArray.undef_seg ( &( "dp" ) ) ((i * width ) + j ) ((n + 1 ) * (capacity + 1 ) ) )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
|--
  “ ((j - (Znth (i - 1 ) weights_l 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j - (Znth (i - 1 ) weights_l 0) )) ”
.

Definition zeroOneKnapsack_safety_wit_19 :=
forall (weights_l: (@list Z)) (values_l: (@list Z)) (weights: Z) (values: Z) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (0 <= (((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ))) (PreH2 : ((((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ) < ((i * width ) + j ))) (PreH3 : ((Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0) <= INT_MAX)) (PreH4 : ((Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0) >= INT_MIN)) (PreH5 : ((Znth (i - 1 ) weights_l 0) <= j)) (PreH6 : (0 <= (((i - 1 ) * width ) + j ))) (PreH7 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH8 : (((i * width ) + j ) <= INT_MAX)) (PreH9 : ((i - 1 ) <= INT_MAX)) (PreH10 : ((Znth (i - 1 ) weights_l 0) <= INT_MAX)) (PreH11 : ((Znth (i - 1 ) values_l 0) <= INT_MAX)) (PreH12 : (((i * width ) + j ) >= INT_MIN)) (PreH13 : ((i - 1 ) >= INT_MIN)) (PreH14 : ((Znth (i - 1 ) weights_l 0) >= INT_MIN)) (PreH15 : ((Znth (i - 1 ) values_l 0) >= INT_MIN)) (PreH16 : (j <> 0)) (PreH17 : (i <> 0)) (PreH18 : (0 <= ((i * width ) + j ))) (PreH19 : (((i * width ) + j ) < ((n + 1 ) * (capacity + 1 ) ))) (PreH20 : (j <= INT_MAX)) (PreH21 : (i <= INT_MAX)) (PreH22 : (width <= INT_MAX)) (PreH23 : (capacity <= INT_MAX)) (PreH24 : (n <= INT_MAX)) (PreH25 : (j >= INT_MIN)) (PreH26 : (i >= INT_MIN)) (PreH27 : (width >= INT_MIN)) (PreH28 : (capacity >= INT_MIN)) (PreH29 : (n >= INT_MIN)) (PreH30 : (j <= capacity)) (PreH31 : (width = (capacity + 1 ))) (PreH32 : (0 <= n)) (PreH33 : (n <= 300)) (PreH34 : (0 <= capacity)) (PreH35 : (capacity <= 300)) (PreH36 : (0 <= i)) (PreH37 : (i <= n)) (PreH38 : (0 <= j)) (PreH39 : (j <= (capacity + 1 ))) (PreH40 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH41 : ((@Forall Z) (Z.le (0)) values_l )) (PreH42 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH43 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH44 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH45 : (KnapsackRowProgress weights_l values_l capacity dp_l i j )),
  ((( &( "prev" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "w" ) )) # Int  |-> (Znth (i - 1 ) weights_l 0))
  **  (IntArray.seg ( &( "dp" ) ) 0 ((i * width ) + j ) dp_l )
  **  ((( &( "without" ) )) # Int  |-> (Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0))
  **  (IntArray.full values n values_l )
  **  ((( &( "v" ) )) # Int  |-> (Znth (i - 1 ) values_l 0))
  **  (IntArray.full weights n weights_l )
  **  ((( &( "item" ) )) # Int  |-> (i - 1 ))
  **  ((( &( "idx" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  (IntArray.undef_seg ( &( "dp" ) ) ((i * width ) + j ) ((n + 1 ) * (capacity + 1 ) ) )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
|--
  “ (((i - 1 ) * width ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i - 1 ) * width )) ”
.

Definition zeroOneKnapsack_safety_wit_20 :=
forall (weights_l: (@list Z)) (values_l: (@list Z)) (weights: Z) (values: Z) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (0 <= (((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ))) (PreH2 : ((((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ) < ((i * width ) + j ))) (PreH3 : ((Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0) <= INT_MAX)) (PreH4 : ((Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0) >= INT_MIN)) (PreH5 : ((Znth (i - 1 ) weights_l 0) <= j)) (PreH6 : (0 <= (((i - 1 ) * width ) + j ))) (PreH7 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH8 : (((i * width ) + j ) <= INT_MAX)) (PreH9 : ((i - 1 ) <= INT_MAX)) (PreH10 : ((Znth (i - 1 ) weights_l 0) <= INT_MAX)) (PreH11 : ((Znth (i - 1 ) values_l 0) <= INT_MAX)) (PreH12 : (((i * width ) + j ) >= INT_MIN)) (PreH13 : ((i - 1 ) >= INT_MIN)) (PreH14 : ((Znth (i - 1 ) weights_l 0) >= INT_MIN)) (PreH15 : ((Znth (i - 1 ) values_l 0) >= INT_MIN)) (PreH16 : (j <> 0)) (PreH17 : (i <> 0)) (PreH18 : (0 <= ((i * width ) + j ))) (PreH19 : (((i * width ) + j ) < ((n + 1 ) * (capacity + 1 ) ))) (PreH20 : (j <= INT_MAX)) (PreH21 : (i <= INT_MAX)) (PreH22 : (width <= INT_MAX)) (PreH23 : (capacity <= INT_MAX)) (PreH24 : (n <= INT_MAX)) (PreH25 : (j >= INT_MIN)) (PreH26 : (i >= INT_MIN)) (PreH27 : (width >= INT_MIN)) (PreH28 : (capacity >= INT_MIN)) (PreH29 : (n >= INT_MIN)) (PreH30 : (j <= capacity)) (PreH31 : (width = (capacity + 1 ))) (PreH32 : (0 <= n)) (PreH33 : (n <= 300)) (PreH34 : (0 <= capacity)) (PreH35 : (capacity <= 300)) (PreH36 : (0 <= i)) (PreH37 : (i <= n)) (PreH38 : (0 <= j)) (PreH39 : (j <= (capacity + 1 ))) (PreH40 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH41 : ((@Forall Z) (Z.le (0)) values_l )) (PreH42 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH43 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH44 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH45 : (KnapsackRowProgress weights_l values_l capacity dp_l i j )),
  ((( &( "prev" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "w" ) )) # Int  |-> (Znth (i - 1 ) weights_l 0))
  **  (IntArray.seg ( &( "dp" ) ) 0 ((i * width ) + j ) dp_l )
  **  ((( &( "without" ) )) # Int  |-> (Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0))
  **  (IntArray.full values n values_l )
  **  ((( &( "v" ) )) # Int  |-> (Znth (i - 1 ) values_l 0))
  **  (IntArray.full weights n weights_l )
  **  ((( &( "item" ) )) # Int  |-> (i - 1 ))
  **  ((( &( "idx" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  (IntArray.undef_seg ( &( "dp" ) ) ((i * width ) + j ) ((n + 1 ) * (capacity + 1 ) ) )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition zeroOneKnapsack_safety_wit_21 :=
forall (weights_l: (@list Z)) (values_l: (@list Z)) (weights: Z) (values: Z) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (0 <= (((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ))) (PreH2 : ((((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ) < ((i * width ) + j ))) (PreH3 : ((Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0) <= INT_MAX)) (PreH4 : ((Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0) >= INT_MIN)) (PreH5 : ((Znth (i - 1 ) weights_l 0) <= j)) (PreH6 : (0 <= (((i - 1 ) * width ) + j ))) (PreH7 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH8 : (((i * width ) + j ) <= INT_MAX)) (PreH9 : ((i - 1 ) <= INT_MAX)) (PreH10 : ((Znth (i - 1 ) weights_l 0) <= INT_MAX)) (PreH11 : ((Znth (i - 1 ) values_l 0) <= INT_MAX)) (PreH12 : (((i * width ) + j ) >= INT_MIN)) (PreH13 : ((i - 1 ) >= INT_MIN)) (PreH14 : ((Znth (i - 1 ) weights_l 0) >= INT_MIN)) (PreH15 : ((Znth (i - 1 ) values_l 0) >= INT_MIN)) (PreH16 : (j <> 0)) (PreH17 : (i <> 0)) (PreH18 : (0 <= ((i * width ) + j ))) (PreH19 : (((i * width ) + j ) < ((n + 1 ) * (capacity + 1 ) ))) (PreH20 : (j <= INT_MAX)) (PreH21 : (i <= INT_MAX)) (PreH22 : (width <= INT_MAX)) (PreH23 : (capacity <= INT_MAX)) (PreH24 : (n <= INT_MAX)) (PreH25 : (j >= INT_MIN)) (PreH26 : (i >= INT_MIN)) (PreH27 : (width >= INT_MIN)) (PreH28 : (capacity >= INT_MIN)) (PreH29 : (n >= INT_MIN)) (PreH30 : (j <= capacity)) (PreH31 : (width = (capacity + 1 ))) (PreH32 : (0 <= n)) (PreH33 : (n <= 300)) (PreH34 : (0 <= capacity)) (PreH35 : (capacity <= 300)) (PreH36 : (0 <= i)) (PreH37 : (i <= n)) (PreH38 : (0 <= j)) (PreH39 : (j <= (capacity + 1 ))) (PreH40 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH41 : ((@Forall Z) (Z.le (0)) values_l )) (PreH42 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH43 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH44 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH45 : (KnapsackRowProgress weights_l values_l capacity dp_l i j )),
  ((( &( "prev" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "w" ) )) # Int  |-> (Znth (i - 1 ) weights_l 0))
  **  (IntArray.seg ( &( "dp" ) ) 0 ((i * width ) + j ) dp_l )
  **  ((( &( "without" ) )) # Int  |-> (Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0))
  **  (IntArray.full values n values_l )
  **  ((( &( "v" ) )) # Int  |-> (Znth (i - 1 ) values_l 0))
  **  (IntArray.full weights n weights_l )
  **  ((( &( "item" ) )) # Int  |-> (i - 1 ))
  **  ((( &( "idx" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  (IntArray.undef_seg ( &( "dp" ) ) ((i * width ) + j ) ((n + 1 ) * (capacity + 1 ) ) )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition zeroOneKnapsack_safety_wit_22 :=
(
forall (weights_l: (@list Z)) (values_l: (@list Z)) (weights: Z) (values: Z) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (0 <= (((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ))) (PreH2 : ((((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ) < ((i * width ) + j ))) (PreH3 : ((Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0) <= INT_MAX)) (PreH4 : ((Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0) >= INT_MIN)) (PreH5 : ((Znth (i - 1 ) weights_l 0) <= j)) (PreH6 : (0 <= (((i - 1 ) * width ) + j ))) (PreH7 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH8 : (((i * width ) + j ) <= INT_MAX)) (PreH9 : ((i - 1 ) <= INT_MAX)) (PreH10 : ((Znth (i - 1 ) weights_l 0) <= INT_MAX)) (PreH11 : ((Znth (i - 1 ) values_l 0) <= INT_MAX)) (PreH12 : (((i * width ) + j ) >= INT_MIN)) (PreH13 : ((i - 1 ) >= INT_MIN)) (PreH14 : ((Znth (i - 1 ) weights_l 0) >= INT_MIN)) (PreH15 : ((Znth (i - 1 ) values_l 0) >= INT_MIN)) (PreH16 : (j <> 0)) (PreH17 : (i <> 0)) (PreH18 : (0 <= ((i * width ) + j ))) (PreH19 : (((i * width ) + j ) < ((n + 1 ) * (capacity + 1 ) ))) (PreH20 : (j <= INT_MAX)) (PreH21 : (i <= INT_MAX)) (PreH22 : (width <= INT_MAX)) (PreH23 : (capacity <= INT_MAX)) (PreH24 : (n <= INT_MAX)) (PreH25 : (j >= INT_MIN)) (PreH26 : (i >= INT_MIN)) (PreH27 : (width >= INT_MIN)) (PreH28 : (capacity >= INT_MIN)) (PreH29 : (n >= INT_MIN)) (PreH30 : (j <= capacity)) (PreH31 : (width = (capacity + 1 ))) (PreH32 : (0 <= n)) (PreH33 : (n <= 300)) (PreH34 : (0 <= capacity)) (PreH35 : (capacity <= 300)) (PreH36 : (0 <= i)) (PreH37 : (i <= n)) (PreH38 : (0 <= j)) (PreH39 : (j <= (capacity + 1 ))) (PreH40 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH41 : ((@Forall Z) (Z.le (0)) values_l )) (PreH42 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH43 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH44 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH45 : (KnapsackRowProgress weights_l values_l capacity dp_l i j )),
  ((( &( "with_val" ) )) # Int  |->_)
  **  (IntArray.seg ( &( "dp" ) ) 0 ((i * width ) + j ) dp_l )
  **  ((( &( "prev" ) )) # Int  |-> (Znth ((((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ) - 0 ) dp_l 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "w" ) )) # Int  |-> (Znth (i - 1 ) weights_l 0))
  **  ((( &( "without" ) )) # Int  |-> (Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0))
  **  (IntArray.full values n values_l )
  **  ((( &( "v" ) )) # Int  |-> (Znth (i - 1 ) values_l 0))
  **  (IntArray.full weights n weights_l )
  **  ((( &( "item" ) )) # Int  |-> (i - 1 ))
  **  ((( &( "idx" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  (IntArray.undef_seg ( &( "dp" ) ) ((i * width ) + j ) ((n + 1 ) * (capacity + 1 ) ) )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
|--
  “ (((Znth ((((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ) - 0 ) dp_l 0) + (Znth (i - 1 ) values_l 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth ((((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ) - 0 ) dp_l 0) + (Znth (i - 1 ) values_l 0) )) ”
) \/
(
forall (weights_l: (@list Z)) (values_l: (@list Z)) (weights: Z) (values: Z) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (0 <= (((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ))) (PreH2 : ((((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ) < ((i * width ) + j ))) (PreH3 : ((Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0) <= INT_MAX)) (PreH4 : ((Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0) >= INT_MIN)) (PreH5 : ((Znth (i - 1 ) weights_l 0) <= j)) (PreH6 : (0 <= (((i - 1 ) * width ) + j ))) (PreH7 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH8 : (((i * width ) + j ) <= INT_MAX)) (PreH9 : ((i - 1 ) <= INT_MAX)) (PreH10 : ((Znth (i - 1 ) weights_l 0) <= INT_MAX)) (PreH11 : ((Znth (i - 1 ) values_l 0) <= INT_MAX)) (PreH12 : (((i * width ) + j ) >= INT_MIN)) (PreH13 : ((i - 1 ) >= INT_MIN)) (PreH14 : ((Znth (i - 1 ) weights_l 0) >= INT_MIN)) (PreH15 : ((Znth (i - 1 ) values_l 0) >= INT_MIN)) (PreH16 : (j <> 0)) (PreH17 : (i <> 0)) (PreH18 : (0 <= ((i * width ) + j ))) (PreH19 : (((i * width ) + j ) < ((n + 1 ) * (capacity + 1 ) ))) (PreH20 : (j <= INT_MAX)) (PreH21 : (i <= INT_MAX)) (PreH22 : (width <= INT_MAX)) (PreH23 : (capacity <= INT_MAX)) (PreH24 : (n <= INT_MAX)) (PreH25 : (j >= INT_MIN)) (PreH26 : (i >= INT_MIN)) (PreH27 : (width >= INT_MIN)) (PreH28 : (capacity >= INT_MIN)) (PreH29 : (n >= INT_MIN)) (PreH30 : (j <= capacity)) (PreH31 : (width = (capacity + 1 ))) (PreH32 : (0 <= n)) (PreH33 : (n <= 300)) (PreH34 : (0 <= capacity)) (PreH35 : (capacity <= 300)) (PreH36 : (0 <= i)) (PreH37 : (i <= n)) (PreH38 : (0 <= j)) (PreH39 : (j <= (capacity + 1 ))) (PreH40 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH41 : ((@Forall Z) (Z.le (0)) values_l )) (PreH42 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH43 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH44 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH45 : (KnapsackRowProgress weights_l values_l capacity dp_l i j )),
  ((( &( "with_val" ) )) # Int  |->_)
  **  (IntArray.seg ( &( "dp" ) ) 0 ((i * width ) + j ) dp_l )
  **  ((( &( "prev" ) )) # Int  |-> (Znth ((((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ) - 0 ) dp_l 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "w" ) )) # Int  |-> (Znth (i - 1 ) weights_l 0))
  **  ((( &( "without" ) )) # Int  |-> (Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0))
  **  (IntArray.full values n values_l )
  **  ((( &( "v" ) )) # Int  |-> (Znth (i - 1 ) values_l 0))
  **  (IntArray.full weights n weights_l )
  **  ((( &( "item" ) )) # Int  |-> (i - 1 ))
  **  ((( &( "idx" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  (IntArray.undef_seg ( &( "dp" ) ) ((i * width ) + j ) ((n + 1 ) * (capacity + 1 ) ) )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
|--
  “ (((Znth ((((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ) - 0 ) dp_l 0) + (Znth (i - 1 ) values_l 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth ((((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ) - 0 ) dp_l 0) + (Znth (i - 1 ) values_l 0) )) ”
).

Definition zeroOneKnapsack_safety_wit_22_split_goal_1 :=
forall (weights_l: (@list Z)) (values_l: (@list Z)) (weights: Z) (values: Z) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (0 <= (((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ))) (PreH2 : ((((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ) < ((i * width ) + j ))) (PreH3 : ((Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0) <= INT_MAX)) (PreH4 : ((Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0) >= INT_MIN)) (PreH5 : ((Znth (i - 1 ) weights_l 0) <= j)) (PreH6 : (0 <= (((i - 1 ) * width ) + j ))) (PreH7 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH8 : (((i * width ) + j ) <= INT_MAX)) (PreH9 : ((i - 1 ) <= INT_MAX)) (PreH10 : ((Znth (i - 1 ) weights_l 0) <= INT_MAX)) (PreH11 : ((Znth (i - 1 ) values_l 0) <= INT_MAX)) (PreH12 : (((i * width ) + j ) >= INT_MIN)) (PreH13 : ((i - 1 ) >= INT_MIN)) (PreH14 : ((Znth (i - 1 ) weights_l 0) >= INT_MIN)) (PreH15 : ((Znth (i - 1 ) values_l 0) >= INT_MIN)) (PreH16 : (j <> 0)) (PreH17 : (i <> 0)) (PreH18 : (0 <= ((i * width ) + j ))) (PreH19 : (((i * width ) + j ) < ((n + 1 ) * (capacity + 1 ) ))) (PreH20 : (j <= INT_MAX)) (PreH21 : (i <= INT_MAX)) (PreH22 : (width <= INT_MAX)) (PreH23 : (capacity <= INT_MAX)) (PreH24 : (n <= INT_MAX)) (PreH25 : (j >= INT_MIN)) (PreH26 : (i >= INT_MIN)) (PreH27 : (width >= INT_MIN)) (PreH28 : (capacity >= INT_MIN)) (PreH29 : (n >= INT_MIN)) (PreH30 : (j <= capacity)) (PreH31 : (width = (capacity + 1 ))) (PreH32 : (0 <= n)) (PreH33 : (n <= 300)) (PreH34 : (0 <= capacity)) (PreH35 : (capacity <= 300)) (PreH36 : (0 <= i)) (PreH37 : (i <= n)) (PreH38 : (0 <= j)) (PreH39 : (j <= (capacity + 1 ))) (PreH40 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH41 : ((@Forall Z) (Z.le (0)) values_l )) (PreH42 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH43 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH44 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH45 : (KnapsackRowProgress weights_l values_l capacity dp_l i j )),
  ((( &( "with_val" ) )) # Int  |->_)
  **  (IntArray.seg ( &( "dp" ) ) 0 ((i * width ) + j ) dp_l )
  **  ((( &( "prev" ) )) # Int  |-> (Znth ((((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ) - 0 ) dp_l 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "w" ) )) # Int  |-> (Znth (i - 1 ) weights_l 0))
  **  ((( &( "without" ) )) # Int  |-> (Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0))
  **  (IntArray.full values n values_l )
  **  ((( &( "v" ) )) # Int  |-> (Znth (i - 1 ) values_l 0))
  **  (IntArray.full weights n weights_l )
  **  ((( &( "item" ) )) # Int  |-> (i - 1 ))
  **  ((( &( "idx" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  (IntArray.undef_seg ( &( "dp" ) ) ((i * width ) + j ) ((n + 1 ) * (capacity + 1 ) ) )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
|--
  “ (((Znth ((((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ) - 0 ) dp_l 0) + (Znth (i - 1 ) values_l 0) ) <= INT_MAX) ”
.

Definition zeroOneKnapsack_safety_wit_22_split_goal_2 :=
forall (weights_l: (@list Z)) (values_l: (@list Z)) (weights: Z) (values: Z) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (0 <= (((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ))) (PreH2 : ((((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ) < ((i * width ) + j ))) (PreH3 : ((Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0) <= INT_MAX)) (PreH4 : ((Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0) >= INT_MIN)) (PreH5 : ((Znth (i - 1 ) weights_l 0) <= j)) (PreH6 : (0 <= (((i - 1 ) * width ) + j ))) (PreH7 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH8 : (((i * width ) + j ) <= INT_MAX)) (PreH9 : ((i - 1 ) <= INT_MAX)) (PreH10 : ((Znth (i - 1 ) weights_l 0) <= INT_MAX)) (PreH11 : ((Znth (i - 1 ) values_l 0) <= INT_MAX)) (PreH12 : (((i * width ) + j ) >= INT_MIN)) (PreH13 : ((i - 1 ) >= INT_MIN)) (PreH14 : ((Znth (i - 1 ) weights_l 0) >= INT_MIN)) (PreH15 : ((Znth (i - 1 ) values_l 0) >= INT_MIN)) (PreH16 : (j <> 0)) (PreH17 : (i <> 0)) (PreH18 : (0 <= ((i * width ) + j ))) (PreH19 : (((i * width ) + j ) < ((n + 1 ) * (capacity + 1 ) ))) (PreH20 : (j <= INT_MAX)) (PreH21 : (i <= INT_MAX)) (PreH22 : (width <= INT_MAX)) (PreH23 : (capacity <= INT_MAX)) (PreH24 : (n <= INT_MAX)) (PreH25 : (j >= INT_MIN)) (PreH26 : (i >= INT_MIN)) (PreH27 : (width >= INT_MIN)) (PreH28 : (capacity >= INT_MIN)) (PreH29 : (n >= INT_MIN)) (PreH30 : (j <= capacity)) (PreH31 : (width = (capacity + 1 ))) (PreH32 : (0 <= n)) (PreH33 : (n <= 300)) (PreH34 : (0 <= capacity)) (PreH35 : (capacity <= 300)) (PreH36 : (0 <= i)) (PreH37 : (i <= n)) (PreH38 : (0 <= j)) (PreH39 : (j <= (capacity + 1 ))) (PreH40 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH41 : ((@Forall Z) (Z.le (0)) values_l )) (PreH42 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH43 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH44 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH45 : (KnapsackRowProgress weights_l values_l capacity dp_l i j )),
  ((( &( "with_val" ) )) # Int  |->_)
  **  (IntArray.seg ( &( "dp" ) ) 0 ((i * width ) + j ) dp_l )
  **  ((( &( "prev" ) )) # Int  |-> (Znth ((((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ) - 0 ) dp_l 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "w" ) )) # Int  |-> (Znth (i - 1 ) weights_l 0))
  **  ((( &( "without" ) )) # Int  |-> (Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0))
  **  (IntArray.full values n values_l )
  **  ((( &( "v" ) )) # Int  |-> (Znth (i - 1 ) values_l 0))
  **  (IntArray.full weights n weights_l )
  **  ((( &( "item" ) )) # Int  |-> (i - 1 ))
  **  ((( &( "idx" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  (IntArray.undef_seg ( &( "dp" ) ) ((i * width ) + j ) ((n + 1 ) * (capacity + 1 ) ) )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
|--
  “ ((INT_MIN) <= ((Znth ((((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ) - 0 ) dp_l 0) + (Znth (i - 1 ) values_l 0) )) ”
.

Definition zeroOneKnapsack_safety_wit_23 :=
forall (weights_l: (@list Z)) (values_l: (@list Z)) (weights: Z) (values: Z) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i = 0)) (PreH2 : (0 <= ((i * width ) + j ))) (PreH3 : (((i * width ) + j ) < ((n + 1 ) * (capacity + 1 ) ))) (PreH4 : (j <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (width <= INT_MAX)) (PreH7 : (capacity <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (j >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (width >= INT_MIN)) (PreH12 : (capacity >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (j <= capacity)) (PreH15 : (width = (capacity + 1 ))) (PreH16 : (0 <= n)) (PreH17 : (n <= 300)) (PreH18 : (0 <= capacity)) (PreH19 : (capacity <= 300)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (0 <= j)) (PreH23 : (j <= (capacity + 1 ))) (PreH24 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH25 : ((@Forall Z) (Z.le (0)) values_l )) (PreH26 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH27 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH28 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH29 : (KnapsackRowProgress weights_l values_l capacity dp_l i j )),
  (IntArray.seg ( &( "dp" ) ) 0 (((i * width ) + j ) + 1 ) ((@app Z) (dp_l) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "dp" ) ) (((i * width ) + j ) + 1 ) ((n + 1 ) * (capacity + 1 ) ) )
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full weights n weights_l )
  **  (IntArray.full values n values_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition zeroOneKnapsack_safety_wit_24 :=
forall (weights_l: (@list Z)) (values_l: (@list Z)) (weights: Z) (values: Z) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i = 0)) (PreH2 : (0 <= ((i * width ) + j ))) (PreH3 : (((i * width ) + j ) < ((n + 1 ) * (capacity + 1 ) ))) (PreH4 : (j <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (width <= INT_MAX)) (PreH7 : (capacity <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (j >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (width >= INT_MIN)) (PreH12 : (capacity >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (j <= capacity)) (PreH15 : (width = (capacity + 1 ))) (PreH16 : (0 <= n)) (PreH17 : (n <= 300)) (PreH18 : (0 <= capacity)) (PreH19 : (capacity <= 300)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (0 <= j)) (PreH23 : (j <= (capacity + 1 ))) (PreH24 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH25 : ((@Forall Z) (Z.le (0)) values_l )) (PreH26 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH27 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH28 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH29 : (KnapsackRowProgress weights_l values_l capacity dp_l i j )),
  (IntArray.seg ( &( "dp" ) ) 0 (((i * width ) + j ) + 1 ) ((@app Z) (dp_l) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "dp" ) ) (((i * width ) + j ) + 1 ) ((n + 1 ) * (capacity + 1 ) ) )
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full weights n weights_l )
  **  (IntArray.full values n values_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition zeroOneKnapsack_safety_wit_25 :=
forall (weights_l: (@list Z)) (values_l: (@list Z)) (weights: Z) (values: Z) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j = 0)) (PreH2 : (i <> 0)) (PreH3 : (0 <= ((i * width ) + j ))) (PreH4 : (((i * width ) + j ) < ((n + 1 ) * (capacity + 1 ) ))) (PreH5 : (j <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (width <= INT_MAX)) (PreH8 : (capacity <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (j >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (width >= INT_MIN)) (PreH13 : (capacity >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (j <= capacity)) (PreH16 : (width = (capacity + 1 ))) (PreH17 : (0 <= n)) (PreH18 : (n <= 300)) (PreH19 : (0 <= capacity)) (PreH20 : (capacity <= 300)) (PreH21 : (0 <= i)) (PreH22 : (i <= n)) (PreH23 : (0 <= j)) (PreH24 : (j <= (capacity + 1 ))) (PreH25 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH26 : ((@Forall Z) (Z.le (0)) values_l )) (PreH27 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH28 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH29 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH30 : (KnapsackRowProgress weights_l values_l capacity dp_l i j )),
  (IntArray.seg ( &( "dp" ) ) 0 (((i * width ) + j ) + 1 ) ((@app Z) (dp_l) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "dp" ) ) (((i * width ) + j ) + 1 ) ((n + 1 ) * (capacity + 1 ) ) )
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full weights n weights_l )
  **  (IntArray.full values n values_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition zeroOneKnapsack_safety_wit_26 :=
forall (weights_l: (@list Z)) (values_l: (@list Z)) (weights: Z) (values: Z) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j = 0)) (PreH2 : (i <> 0)) (PreH3 : (0 <= ((i * width ) + j ))) (PreH4 : (((i * width ) + j ) < ((n + 1 ) * (capacity + 1 ) ))) (PreH5 : (j <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (width <= INT_MAX)) (PreH8 : (capacity <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (j >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (width >= INT_MIN)) (PreH13 : (capacity >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (j <= capacity)) (PreH16 : (width = (capacity + 1 ))) (PreH17 : (0 <= n)) (PreH18 : (n <= 300)) (PreH19 : (0 <= capacity)) (PreH20 : (capacity <= 300)) (PreH21 : (0 <= i)) (PreH22 : (i <= n)) (PreH23 : (0 <= j)) (PreH24 : (j <= (capacity + 1 ))) (PreH25 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH26 : ((@Forall Z) (Z.le (0)) values_l )) (PreH27 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH28 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH29 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH30 : (KnapsackRowProgress weights_l values_l capacity dp_l i j )),
  (IntArray.seg ( &( "dp" ) ) 0 (((i * width ) + j ) + 1 ) ((@app Z) (dp_l) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "dp" ) ) (((i * width ) + j ) + 1 ) ((n + 1 ) * (capacity + 1 ) ) )
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full weights n weights_l )
  **  (IntArray.full values n values_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition zeroOneKnapsack_safety_wit_27 :=
forall (weights_l: (@list Z)) (values_l: (@list Z)) (weights: Z) (values: Z) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (((Znth ((((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ) - 0 ) dp_l 0) + (Znth (i - 1 ) values_l 0) ) > (Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0))) (PreH2 : (0 <= (((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ))) (PreH3 : ((((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ) < ((i * width ) + j ))) (PreH4 : ((Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0) <= INT_MAX)) (PreH5 : ((Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0) >= INT_MIN)) (PreH6 : ((Znth (i - 1 ) weights_l 0) <= j)) (PreH7 : (0 <= (((i - 1 ) * width ) + j ))) (PreH8 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH9 : (((i * width ) + j ) <= INT_MAX)) (PreH10 : ((i - 1 ) <= INT_MAX)) (PreH11 : ((Znth (i - 1 ) weights_l 0) <= INT_MAX)) (PreH12 : ((Znth (i - 1 ) values_l 0) <= INT_MAX)) (PreH13 : (((i * width ) + j ) >= INT_MIN)) (PreH14 : ((i - 1 ) >= INT_MIN)) (PreH15 : ((Znth (i - 1 ) weights_l 0) >= INT_MIN)) (PreH16 : ((Znth (i - 1 ) values_l 0) >= INT_MIN)) (PreH17 : (j <> 0)) (PreH18 : (i <> 0)) (PreH19 : (0 <= ((i * width ) + j ))) (PreH20 : (((i * width ) + j ) < ((n + 1 ) * (capacity + 1 ) ))) (PreH21 : (j <= INT_MAX)) (PreH22 : (i <= INT_MAX)) (PreH23 : (width <= INT_MAX)) (PreH24 : (capacity <= INT_MAX)) (PreH25 : (n <= INT_MAX)) (PreH26 : (j >= INT_MIN)) (PreH27 : (i >= INT_MIN)) (PreH28 : (width >= INT_MIN)) (PreH29 : (capacity >= INT_MIN)) (PreH30 : (n >= INT_MIN)) (PreH31 : (j <= capacity)) (PreH32 : (width = (capacity + 1 ))) (PreH33 : (0 <= n)) (PreH34 : (n <= 300)) (PreH35 : (0 <= capacity)) (PreH36 : (capacity <= 300)) (PreH37 : (0 <= i)) (PreH38 : (i <= n)) (PreH39 : (0 <= j)) (PreH40 : (j <= (capacity + 1 ))) (PreH41 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH42 : ((@Forall Z) (Z.le (0)) values_l )) (PreH43 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH44 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH45 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH46 : (KnapsackRowProgress weights_l values_l capacity dp_l i j )),
  (IntArray.seg ( &( "dp" ) ) 0 (((i * width ) + j ) + 1 ) ((@app Z) (dp_l) (((@cons Z) (((Znth ((((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ) - 0 ) dp_l 0) + (Znth (i - 1 ) values_l 0) )) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "dp" ) ) (((i * width ) + j ) + 1 ) ((n + 1 ) * (capacity + 1 ) ) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full values n values_l )
  **  (IntArray.full weights n weights_l )
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition zeroOneKnapsack_safety_wit_28 :=
forall (weights_l: (@list Z)) (values_l: (@list Z)) (weights: Z) (values: Z) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (((Znth ((((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ) - 0 ) dp_l 0) + (Znth (i - 1 ) values_l 0) ) > (Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0))) (PreH2 : (0 <= (((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ))) (PreH3 : ((((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ) < ((i * width ) + j ))) (PreH4 : ((Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0) <= INT_MAX)) (PreH5 : ((Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0) >= INT_MIN)) (PreH6 : ((Znth (i - 1 ) weights_l 0) <= j)) (PreH7 : (0 <= (((i - 1 ) * width ) + j ))) (PreH8 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH9 : (((i * width ) + j ) <= INT_MAX)) (PreH10 : ((i - 1 ) <= INT_MAX)) (PreH11 : ((Znth (i - 1 ) weights_l 0) <= INT_MAX)) (PreH12 : ((Znth (i - 1 ) values_l 0) <= INT_MAX)) (PreH13 : (((i * width ) + j ) >= INT_MIN)) (PreH14 : ((i - 1 ) >= INT_MIN)) (PreH15 : ((Znth (i - 1 ) weights_l 0) >= INT_MIN)) (PreH16 : ((Znth (i - 1 ) values_l 0) >= INT_MIN)) (PreH17 : (j <> 0)) (PreH18 : (i <> 0)) (PreH19 : (0 <= ((i * width ) + j ))) (PreH20 : (((i * width ) + j ) < ((n + 1 ) * (capacity + 1 ) ))) (PreH21 : (j <= INT_MAX)) (PreH22 : (i <= INT_MAX)) (PreH23 : (width <= INT_MAX)) (PreH24 : (capacity <= INT_MAX)) (PreH25 : (n <= INT_MAX)) (PreH26 : (j >= INT_MIN)) (PreH27 : (i >= INT_MIN)) (PreH28 : (width >= INT_MIN)) (PreH29 : (capacity >= INT_MIN)) (PreH30 : (n >= INT_MIN)) (PreH31 : (j <= capacity)) (PreH32 : (width = (capacity + 1 ))) (PreH33 : (0 <= n)) (PreH34 : (n <= 300)) (PreH35 : (0 <= capacity)) (PreH36 : (capacity <= 300)) (PreH37 : (0 <= i)) (PreH38 : (i <= n)) (PreH39 : (0 <= j)) (PreH40 : (j <= (capacity + 1 ))) (PreH41 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH42 : ((@Forall Z) (Z.le (0)) values_l )) (PreH43 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH44 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH45 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH46 : (KnapsackRowProgress weights_l values_l capacity dp_l i j )),
  (IntArray.seg ( &( "dp" ) ) 0 (((i * width ) + j ) + 1 ) ((@app Z) (dp_l) (((@cons Z) (((Znth ((((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ) - 0 ) dp_l 0) + (Znth (i - 1 ) values_l 0) )) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "dp" ) ) (((i * width ) + j ) + 1 ) ((n + 1 ) * (capacity + 1 ) ) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full values n values_l )
  **  (IntArray.full weights n weights_l )
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition zeroOneKnapsack_safety_wit_29 :=
forall (weights_l: (@list Z)) (values_l: (@list Z)) (weights: Z) (values: Z) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (((Znth ((((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ) - 0 ) dp_l 0) + (Znth (i - 1 ) values_l 0) ) <= (Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0))) (PreH2 : (0 <= (((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ))) (PreH3 : ((((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ) < ((i * width ) + j ))) (PreH4 : ((Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0) <= INT_MAX)) (PreH5 : ((Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0) >= INT_MIN)) (PreH6 : ((Znth (i - 1 ) weights_l 0) <= j)) (PreH7 : (0 <= (((i - 1 ) * width ) + j ))) (PreH8 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH9 : (((i * width ) + j ) <= INT_MAX)) (PreH10 : ((i - 1 ) <= INT_MAX)) (PreH11 : ((Znth (i - 1 ) weights_l 0) <= INT_MAX)) (PreH12 : ((Znth (i - 1 ) values_l 0) <= INT_MAX)) (PreH13 : (((i * width ) + j ) >= INT_MIN)) (PreH14 : ((i - 1 ) >= INT_MIN)) (PreH15 : ((Znth (i - 1 ) weights_l 0) >= INT_MIN)) (PreH16 : ((Znth (i - 1 ) values_l 0) >= INT_MIN)) (PreH17 : (j <> 0)) (PreH18 : (i <> 0)) (PreH19 : (0 <= ((i * width ) + j ))) (PreH20 : (((i * width ) + j ) < ((n + 1 ) * (capacity + 1 ) ))) (PreH21 : (j <= INT_MAX)) (PreH22 : (i <= INT_MAX)) (PreH23 : (width <= INT_MAX)) (PreH24 : (capacity <= INT_MAX)) (PreH25 : (n <= INT_MAX)) (PreH26 : (j >= INT_MIN)) (PreH27 : (i >= INT_MIN)) (PreH28 : (width >= INT_MIN)) (PreH29 : (capacity >= INT_MIN)) (PreH30 : (n >= INT_MIN)) (PreH31 : (j <= capacity)) (PreH32 : (width = (capacity + 1 ))) (PreH33 : (0 <= n)) (PreH34 : (n <= 300)) (PreH35 : (0 <= capacity)) (PreH36 : (capacity <= 300)) (PreH37 : (0 <= i)) (PreH38 : (i <= n)) (PreH39 : (0 <= j)) (PreH40 : (j <= (capacity + 1 ))) (PreH41 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH42 : ((@Forall Z) (Z.le (0)) values_l )) (PreH43 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH44 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH45 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH46 : (KnapsackRowProgress weights_l values_l capacity dp_l i j )),
  (IntArray.seg ( &( "dp" ) ) 0 (((i * width ) + j ) + 1 ) ((@app Z) (dp_l) (((@cons Z) ((Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "dp" ) ) (((i * width ) + j ) + 1 ) ((n + 1 ) * (capacity + 1 ) ) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full values n values_l )
  **  (IntArray.full weights n weights_l )
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition zeroOneKnapsack_safety_wit_30 :=
forall (weights_l: (@list Z)) (values_l: (@list Z)) (weights: Z) (values: Z) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (((Znth ((((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ) - 0 ) dp_l 0) + (Znth (i - 1 ) values_l 0) ) <= (Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0))) (PreH2 : (0 <= (((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ))) (PreH3 : ((((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ) < ((i * width ) + j ))) (PreH4 : ((Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0) <= INT_MAX)) (PreH5 : ((Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0) >= INT_MIN)) (PreH6 : ((Znth (i - 1 ) weights_l 0) <= j)) (PreH7 : (0 <= (((i - 1 ) * width ) + j ))) (PreH8 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH9 : (((i * width ) + j ) <= INT_MAX)) (PreH10 : ((i - 1 ) <= INT_MAX)) (PreH11 : ((Znth (i - 1 ) weights_l 0) <= INT_MAX)) (PreH12 : ((Znth (i - 1 ) values_l 0) <= INT_MAX)) (PreH13 : (((i * width ) + j ) >= INT_MIN)) (PreH14 : ((i - 1 ) >= INT_MIN)) (PreH15 : ((Znth (i - 1 ) weights_l 0) >= INT_MIN)) (PreH16 : ((Znth (i - 1 ) values_l 0) >= INT_MIN)) (PreH17 : (j <> 0)) (PreH18 : (i <> 0)) (PreH19 : (0 <= ((i * width ) + j ))) (PreH20 : (((i * width ) + j ) < ((n + 1 ) * (capacity + 1 ) ))) (PreH21 : (j <= INT_MAX)) (PreH22 : (i <= INT_MAX)) (PreH23 : (width <= INT_MAX)) (PreH24 : (capacity <= INT_MAX)) (PreH25 : (n <= INT_MAX)) (PreH26 : (j >= INT_MIN)) (PreH27 : (i >= INT_MIN)) (PreH28 : (width >= INT_MIN)) (PreH29 : (capacity >= INT_MIN)) (PreH30 : (n >= INT_MIN)) (PreH31 : (j <= capacity)) (PreH32 : (width = (capacity + 1 ))) (PreH33 : (0 <= n)) (PreH34 : (n <= 300)) (PreH35 : (0 <= capacity)) (PreH36 : (capacity <= 300)) (PreH37 : (0 <= i)) (PreH38 : (i <= n)) (PreH39 : (0 <= j)) (PreH40 : (j <= (capacity + 1 ))) (PreH41 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH42 : ((@Forall Z) (Z.le (0)) values_l )) (PreH43 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH44 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH45 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH46 : (KnapsackRowProgress weights_l values_l capacity dp_l i j )),
  (IntArray.seg ( &( "dp" ) ) 0 (((i * width ) + j ) + 1 ) ((@app Z) (dp_l) (((@cons Z) ((Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "dp" ) ) (((i * width ) + j ) + 1 ) ((n + 1 ) * (capacity + 1 ) ) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full values n values_l )
  **  (IntArray.full weights n weights_l )
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition zeroOneKnapsack_safety_wit_31 :=
forall (weights_l: (@list Z)) (values_l: (@list Z)) (weights: Z) (values: Z) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : ((Znth (i - 1 ) weights_l 0) > j)) (PreH2 : (0 <= (((i - 1 ) * width ) + j ))) (PreH3 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH4 : (((i * width ) + j ) <= INT_MAX)) (PreH5 : ((i - 1 ) <= INT_MAX)) (PreH6 : ((Znth (i - 1 ) weights_l 0) <= INT_MAX)) (PreH7 : ((Znth (i - 1 ) values_l 0) <= INT_MAX)) (PreH8 : (((i * width ) + j ) >= INT_MIN)) (PreH9 : ((i - 1 ) >= INT_MIN)) (PreH10 : ((Znth (i - 1 ) weights_l 0) >= INT_MIN)) (PreH11 : ((Znth (i - 1 ) values_l 0) >= INT_MIN)) (PreH12 : (j <> 0)) (PreH13 : (i <> 0)) (PreH14 : (0 <= ((i * width ) + j ))) (PreH15 : (((i * width ) + j ) < ((n + 1 ) * (capacity + 1 ) ))) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (width <= INT_MAX)) (PreH19 : (capacity <= INT_MAX)) (PreH20 : (n <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (width >= INT_MIN)) (PreH24 : (capacity >= INT_MIN)) (PreH25 : (n >= INT_MIN)) (PreH26 : (j <= capacity)) (PreH27 : (width = (capacity + 1 ))) (PreH28 : (0 <= n)) (PreH29 : (n <= 300)) (PreH30 : (0 <= capacity)) (PreH31 : (capacity <= 300)) (PreH32 : (0 <= i)) (PreH33 : (i <= n)) (PreH34 : (0 <= j)) (PreH35 : (j <= (capacity + 1 ))) (PreH36 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH37 : ((@Forall Z) (Z.le (0)) values_l )) (PreH38 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH39 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH40 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH41 : (KnapsackRowProgress weights_l values_l capacity dp_l i j )),
  (IntArray.seg ( &( "dp" ) ) 0 (((i * width ) + j ) + 1 ) ((@app Z) (dp_l) (((@cons Z) ((Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "dp" ) ) (((i * width ) + j ) + 1 ) ((n + 1 ) * (capacity + 1 ) ) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full values n values_l )
  **  (IntArray.full weights n weights_l )
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition zeroOneKnapsack_safety_wit_32 :=
forall (weights_l: (@list Z)) (values_l: (@list Z)) (weights: Z) (values: Z) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : ((Znth (i - 1 ) weights_l 0) > j)) (PreH2 : (0 <= (((i - 1 ) * width ) + j ))) (PreH3 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH4 : (((i * width ) + j ) <= INT_MAX)) (PreH5 : ((i - 1 ) <= INT_MAX)) (PreH6 : ((Znth (i - 1 ) weights_l 0) <= INT_MAX)) (PreH7 : ((Znth (i - 1 ) values_l 0) <= INT_MAX)) (PreH8 : (((i * width ) + j ) >= INT_MIN)) (PreH9 : ((i - 1 ) >= INT_MIN)) (PreH10 : ((Znth (i - 1 ) weights_l 0) >= INT_MIN)) (PreH11 : ((Znth (i - 1 ) values_l 0) >= INT_MIN)) (PreH12 : (j <> 0)) (PreH13 : (i <> 0)) (PreH14 : (0 <= ((i * width ) + j ))) (PreH15 : (((i * width ) + j ) < ((n + 1 ) * (capacity + 1 ) ))) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (width <= INT_MAX)) (PreH19 : (capacity <= INT_MAX)) (PreH20 : (n <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (width >= INT_MIN)) (PreH24 : (capacity >= INT_MIN)) (PreH25 : (n >= INT_MIN)) (PreH26 : (j <= capacity)) (PreH27 : (width = (capacity + 1 ))) (PreH28 : (0 <= n)) (PreH29 : (n <= 300)) (PreH30 : (0 <= capacity)) (PreH31 : (capacity <= 300)) (PreH32 : (0 <= i)) (PreH33 : (i <= n)) (PreH34 : (0 <= j)) (PreH35 : (j <= (capacity + 1 ))) (PreH36 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH37 : ((@Forall Z) (Z.le (0)) values_l )) (PreH38 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH39 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH40 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH41 : (KnapsackRowProgress weights_l values_l capacity dp_l i j )),
  (IntArray.seg ( &( "dp" ) ) 0 (((i * width ) + j ) + 1 ) ((@app Z) (dp_l) (((@cons Z) ((Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "dp" ) ) (((i * width ) + j ) + 1 ) ((n + 1 ) * (capacity + 1 ) ) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full values n values_l )
  **  (IntArray.full weights n weights_l )
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition zeroOneKnapsack_safety_wit_33 :=
forall (weights_l: (@list Z)) (values_l: (@list Z)) (weights: Z) (values: Z) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > capacity)) (PreH2 : (width = (capacity + 1 ))) (PreH3 : (0 <= n)) (PreH4 : (n <= 300)) (PreH5 : (0 <= capacity)) (PreH6 : (capacity <= 300)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= j)) (PreH10 : (j <= (capacity + 1 ))) (PreH11 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH12 : ((@Forall Z) (Z.le (0)) values_l )) (PreH13 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH14 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH15 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH16 : (KnapsackRowProgress weights_l values_l capacity dp_l i j )),
  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full weights n weights_l )
  **  (IntArray.full values n values_l )
  **  (IntArray.seg ( &( "dp" ) ) 0 ((i * width ) + j ) dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((i * width ) + j ) ((n + 1 ) * (capacity + 1 ) ) )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition zeroOneKnapsack_safety_wit_34 :=
forall (weights_l: (@list Z)) (values_l: (@list Z)) (weights: Z) (values: Z) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > capacity)) (PreH2 : (width = (capacity + 1 ))) (PreH3 : (0 <= n)) (PreH4 : (n <= 300)) (PreH5 : (0 <= capacity)) (PreH6 : (capacity <= 300)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= j)) (PreH10 : (j <= (capacity + 1 ))) (PreH11 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH12 : ((@Forall Z) (Z.le (0)) values_l )) (PreH13 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH14 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH15 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH16 : (KnapsackRowProgress weights_l values_l capacity dp_l i j )),
  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full weights n weights_l )
  **  (IntArray.full values n values_l )
  **  (IntArray.seg ( &( "dp" ) ) 0 ((i * width ) + j ) dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((i * width ) + j ) ((n + 1 ) * (capacity + 1 ) ) )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition zeroOneKnapsack_safety_wit_35 :=
forall (weights_l: (@list Z)) (values_l: (@list Z)) (weights: Z) (values: Z) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z)  (PreH1 : (width = (capacity + 1 ))) (PreH2 : (0 <= n)) (PreH3 : (n <= 300)) (PreH4 : (0 <= capacity)) (PreH5 : (capacity <= 300)) (PreH6 : (KnapsackMaxValue weights_l values_l n capacity (Znth ((n * width ) + capacity ) dp_l 0) )) (PreH7 : (0 <= ((n * width ) + capacity ))) (PreH8 : (((n * width ) + capacity ) < ((n + 1 ) * (capacity + 1 ) ))),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  (IntArray.full weights n weights_l )
  **  (IntArray.full values n values_l )
  **  (IntArray.full ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
|--
  “ (((n * width ) + capacity ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((n * width ) + capacity )) ”
.

Definition zeroOneKnapsack_safety_wit_36 :=
forall (weights_l: (@list Z)) (values_l: (@list Z)) (weights: Z) (values: Z) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z)  (PreH1 : (width = (capacity + 1 ))) (PreH2 : (0 <= n)) (PreH3 : (n <= 300)) (PreH4 : (0 <= capacity)) (PreH5 : (capacity <= 300)) (PreH6 : (KnapsackMaxValue weights_l values_l n capacity (Znth ((n * width ) + capacity ) dp_l 0) )) (PreH7 : (0 <= ((n * width ) + capacity ))) (PreH8 : (((n * width ) + capacity ) < ((n + 1 ) * (capacity + 1 ) ))),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  (IntArray.full weights n weights_l )
  **  (IntArray.full values n values_l )
  **  (IntArray.full ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
|--
  “ ((n * width ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n * width )) ”
.

Definition zeroOneKnapsack_entail_wit_1 :=
(
forall (weights_l: (@list Z)) (values_l: (@list Z)) (weights: Z) (values: Z) (n: Z) (capacity: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= 300)) (PreH3 : (0 <= capacity)) (PreH4 : (capacity <= 300)) (PreH5 : (((@Zlength Z) (weights_l)) = n)) (PreH6 : (((@Zlength Z) (values_l)) = n)) (PreH7 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH8 : ((@Forall Z) (Z.ge ((capacity + 1 ))) weights_l )) (PreH9 : ((@Forall Z) (Z.le (0)) values_l )) (PreH10 : ((@Forall Z) (Z.ge (10000)) values_l )),
  (IntArray.undef_full ( &( "dp" ) ) 90601 )
  **  (IntArray.full weights n weights_l )
  **  (IntArray.full values n values_l )
|--
  EX (dp_l: (@list Z)) ,
  “ ((capacity + 1 ) = (capacity + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 300) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 300) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (n + 1 )) ”
  &&  “ ((@Forall Z) (Z.le (1)) weights_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) values_l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) values_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) dp_l ) ”
  &&  “ ((@Forall Z) (Z.ge (4000000)) dp_l ) ”
  &&  “ (KnapsackRowsDone weights_l values_l capacity dp_l 0 ) ”
  &&  (IntArray.full weights n weights_l )
  **  (IntArray.full values n values_l )
  **  (IntArray.seg ( &( "dp" ) ) 0 (0 * (capacity + 1 ) ) dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (0 * (capacity + 1 ) ) ((n + 1 ) * (capacity + 1 ) ) )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
) \/
(
forall (weights_l: (@list Z)) (values_l: (@list Z)) (n: Z) (capacity: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= 300)) (PreH3 : (0 <= capacity)) (PreH4 : (capacity <= 300)) (PreH5 : (((@Zlength Z) (weights_l)) = n)) (PreH6 : (((@Zlength Z) (values_l)) = n)) (PreH7 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH8 : ((@Forall Z) (Z.ge ((capacity + 1 ))) weights_l )) (PreH9 : ((@Forall Z) (Z.le (0)) values_l )) (PreH10 : ((@Forall Z) (Z.ge (10000)) values_l )),
  (IntArray.undef_full ( &( "dp" ) ) 90601 )
|--
  EX (dp_l: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n <= 300) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 300) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (n + 1 )) ”
  &&  “ ((@Forall Z) (Z.le (1)) weights_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) values_l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) values_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) dp_l ) ”
  &&  “ ((@Forall Z) (Z.ge (4000000)) dp_l ) ”
  &&  “ (KnapsackRowsDone weights_l values_l capacity dp_l 0 ) ”
  &&  (IntArray.seg ( &( "dp" ) ) 0 (0 * (capacity + 1 ) ) dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (0 * (capacity + 1 ) ) ((n + 1 ) * (capacity + 1 ) ) )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
).

Definition zeroOneKnapsack_entail_wit_2 :=
(
forall (weights_l: (@list Z)) (values_l: (@list Z)) (weights: Z) (values: Z) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z)  (PreH1 : (i <= n)) (PreH2 : (width = (capacity + 1 ))) (PreH3 : (0 <= n)) (PreH4 : (n <= 300)) (PreH5 : (0 <= capacity)) (PreH6 : (capacity <= 300)) (PreH7 : (0 <= i)) (PreH8 : (i <= (n + 1 ))) (PreH9 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH10 : ((@Forall Z) (Z.le (0)) values_l )) (PreH11 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH12 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH13 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH14 : (KnapsackRowsDone weights_l values_l capacity dp_l i )),
  (IntArray.full weights n weights_l )
  **  (IntArray.full values n values_l )
  **  (IntArray.seg ( &( "dp" ) ) 0 (i * width ) dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i * width ) ((n + 1 ) * (capacity + 1 ) ) )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
|--
  EX (dp_l_2: (@list Z)) ,
  “ (width = (capacity + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 300) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 300) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (capacity + 1 )) ”
  &&  “ ((@Forall Z) (Z.le (1)) weights_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) values_l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) values_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) dp_l_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (4000000)) dp_l_2 ) ”
  &&  “ (KnapsackRowProgress weights_l values_l capacity dp_l_2 i 0 ) ”
  &&  (IntArray.full weights n weights_l )
  **  (IntArray.full values n values_l )
  **  (IntArray.seg ( &( "dp" ) ) 0 ((i * width ) + 0 ) dp_l_2 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((i * width ) + 0 ) ((n + 1 ) * (capacity + 1 ) ) )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
) \/
(
forall (weights_l: (@list Z)) (values_l: (@list Z)) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z)  (PreH1 : (i <= n)) (PreH2 : (width = (capacity + 1 ))) (PreH3 : (0 <= n)) (PreH4 : (n <= 300)) (PreH5 : (0 <= capacity)) (PreH6 : (capacity <= 300)) (PreH7 : (0 <= i)) (PreH8 : (i <= (n + 1 ))) (PreH9 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH10 : ((@Forall Z) (Z.le (0)) values_l )) (PreH11 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH12 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH13 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH14 : (KnapsackRowsDone weights_l values_l capacity dp_l i )),
  (IntArray.seg ( &( "dp" ) ) 0 (i * width ) dp_l )
|--
  EX (dp_l_2: (@list Z)) ,
  “ (width = (capacity + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 300) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 300) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (capacity + 1 )) ”
  &&  “ ((@Forall Z) (Z.le (1)) weights_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) values_l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) values_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) dp_l_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (4000000)) dp_l_2 ) ”
  &&  “ (KnapsackRowProgress weights_l values_l capacity dp_l_2 i 0 ) ”
  &&  (IntArray.seg ( &( "dp" ) ) 0 ((i * width ) + 0 ) dp_l_2 )
).

Definition zeroOneKnapsack_entail_wit_3 :=
(
forall (weights_l: (@list Z)) (values_l: (@list Z)) (weights: Z) (values: Z) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <= capacity)) (PreH2 : (width = (capacity + 1 ))) (PreH3 : (0 <= n)) (PreH4 : (n <= 300)) (PreH5 : (0 <= capacity)) (PreH6 : (capacity <= 300)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= j)) (PreH10 : (j <= (capacity + 1 ))) (PreH11 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH12 : ((@Forall Z) (Z.le (0)) values_l )) (PreH13 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH14 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH15 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH16 : (KnapsackRowProgress weights_l values_l capacity dp_l i j )),
  ((( &( "idx" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full weights n weights_l )
  **  (IntArray.full values n values_l )
  **  (IntArray.seg ( &( "dp" ) ) 0 ((i * width ) + j ) dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((i * width ) + j ) ((n + 1 ) * (capacity + 1 ) ) )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
|--
  “ (0 <= ((i * width ) + j )) ”
  &&  “ (((i * width ) + j ) < ((n + 1 ) * (capacity + 1 ) )) ”
  &&  “ (j <= INT_MAX) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (width <= INT_MAX) ”
  &&  “ (capacity <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (j >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (width >= INT_MIN) ”
  &&  “ (capacity >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (j <= capacity) ”
  &&  “ (width = (capacity + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 300) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 300) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (capacity + 1 )) ”
  &&  “ ((@Forall Z) (Z.le (1)) weights_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) values_l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) values_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) dp_l ) ”
  &&  “ ((@Forall Z) (Z.ge (4000000)) dp_l ) ”
  &&  “ (KnapsackRowProgress weights_l values_l capacity dp_l i j ) ”
  &&  ((( &( "idx" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full weights n weights_l )
  **  (IntArray.full values n values_l )
  **  (IntArray.seg ( &( "dp" ) ) 0 ((i * width ) + j ) dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((i * width ) + j ) ((n + 1 ) * (capacity + 1 ) ) )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
) \/
(
forall (weights_l: (@list Z)) (values_l: (@list Z)) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (width <= INT_MAX)) (PreH4 : (capacity <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (((i * width ) + j ) <= INT_MAX)) (PreH7 : (j >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (width >= INT_MIN)) (PreH10 : (capacity >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (((i * width ) + j ) >= INT_MIN)) (PreH13 : (j <= capacity)) (PreH14 : (width = (capacity + 1 ))) (PreH15 : (0 <= n)) (PreH16 : (n <= 300)) (PreH17 : (0 <= capacity)) (PreH18 : (capacity <= 300)) (PreH19 : (0 <= i)) (PreH20 : (i <= n)) (PreH21 : (0 <= j)) (PreH22 : (j <= (capacity + 1 ))) (PreH23 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH24 : ((@Forall Z) (Z.le (0)) values_l )) (PreH25 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH26 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH27 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH28 : (KnapsackRowProgress weights_l values_l capacity dp_l i j )),
  TT && emp 
|--
  “ (((i * (capacity + 1 ) ) + j ) < ((n + 1 ) * (capacity + 1 ) )) ”
  &&  emp
).

Definition zeroOneKnapsack_entail_wit_3_split_goal_1 :=
forall (weights_l: (@list Z)) (values_l: (@list Z)) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (width <= INT_MAX)) (PreH4 : (capacity <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (((i * width ) + j ) <= INT_MAX)) (PreH7 : (j >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (width >= INT_MIN)) (PreH10 : (capacity >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (((i * width ) + j ) >= INT_MIN)) (PreH13 : (j <= capacity)) (PreH14 : (width = (capacity + 1 ))) (PreH15 : (0 <= n)) (PreH16 : (n <= 300)) (PreH17 : (0 <= capacity)) (PreH18 : (capacity <= 300)) (PreH19 : (0 <= i)) (PreH20 : (i <= n)) (PreH21 : (0 <= j)) (PreH22 : (j <= (capacity + 1 ))) (PreH23 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH24 : ((@Forall Z) (Z.le (0)) values_l )) (PreH25 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH26 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH27 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH28 : (KnapsackRowProgress weights_l values_l capacity dp_l i j )),
  (((i * (capacity + 1 ) ) + j ) < ((n + 1 ) * (capacity + 1 ) ))
.

Definition zeroOneKnapsack_entail_wit_4 :=
(
forall (weights_l: (@list Z)) (values_l: (@list Z)) (weights: Z) (values: Z) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <> 0)) (PreH2 : (i <> 0)) (PreH3 : (0 <= ((i * width ) + j ))) (PreH4 : (((i * width ) + j ) < ((n + 1 ) * (capacity + 1 ) ))) (PreH5 : (j <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (width <= INT_MAX)) (PreH8 : (capacity <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (j >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (width >= INT_MIN)) (PreH13 : (capacity >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (j <= capacity)) (PreH16 : (width = (capacity + 1 ))) (PreH17 : (0 <= n)) (PreH18 : (n <= 300)) (PreH19 : (0 <= capacity)) (PreH20 : (capacity <= 300)) (PreH21 : (0 <= i)) (PreH22 : (i <= n)) (PreH23 : (0 <= j)) (PreH24 : (j <= (capacity + 1 ))) (PreH25 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH26 : ((@Forall Z) (Z.le (0)) values_l )) (PreH27 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH28 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH29 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH30 : (KnapsackRowProgress weights_l values_l capacity dp_l i j )),
  (IntArray.full values n values_l )
  **  ((( &( "v" ) )) # Int  |-> (Znth (i - 1 ) values_l 0))
  **  (IntArray.full weights n weights_l )
  **  ((( &( "w" ) )) # Int  |-> (Znth (i - 1 ) weights_l 0))
  **  ((( &( "item" ) )) # Int  |-> (i - 1 ))
  **  ((( &( "idx" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.seg ( &( "dp" ) ) 0 ((i * width ) + j ) dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((i * width ) + j ) ((n + 1 ) * (capacity + 1 ) ) )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
|--
  “ (0 <= (((i - 1 ) * width ) + j )) ”
  &&  “ ((((i - 1 ) * width ) + j ) < ((i * width ) + j )) ”
  &&  “ (((i * width ) + j ) <= INT_MAX) ”
  &&  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((Znth (i - 1 ) weights_l 0) <= INT_MAX) ”
  &&  “ ((Znth (i - 1 ) values_l 0) <= INT_MAX) ”
  &&  “ (((i * width ) + j ) >= INT_MIN) ”
  &&  “ ((i - 1 ) >= INT_MIN) ”
  &&  “ ((Znth (i - 1 ) weights_l 0) >= INT_MIN) ”
  &&  “ ((Znth (i - 1 ) values_l 0) >= INT_MIN) ”
  &&  “ (j <> 0) ”
  &&  “ (i <> 0) ”
  &&  “ (0 <= ((i * width ) + j )) ”
  &&  “ (((i * width ) + j ) < ((n + 1 ) * (capacity + 1 ) )) ”
  &&  “ (j <= INT_MAX) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (width <= INT_MAX) ”
  &&  “ (capacity <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (j >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (width >= INT_MIN) ”
  &&  “ (capacity >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (j <= capacity) ”
  &&  “ (width = (capacity + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 300) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 300) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (capacity + 1 )) ”
  &&  “ ((@Forall Z) (Z.le (1)) weights_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) values_l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) values_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) dp_l ) ”
  &&  “ ((@Forall Z) (Z.ge (4000000)) dp_l ) ”
  &&  “ (KnapsackRowProgress weights_l values_l capacity dp_l i j ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full values n values_l )
  **  ((( &( "v" ) )) # Int  |-> (Znth (i - 1 ) values_l 0))
  **  (IntArray.full weights n weights_l )
  **  ((( &( "w" ) )) # Int  |-> (Znth (i - 1 ) weights_l 0))
  **  ((( &( "item" ) )) # Int  |-> (i - 1 ))
  **  ((( &( "idx" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  (IntArray.seg ( &( "dp" ) ) 0 ((i * width ) + j ) dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((i * width ) + j ) ((n + 1 ) * (capacity + 1 ) ) )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
) \/
(
forall (weights_l: (@list Z)) (values_l: (@list Z)) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (((i * width ) + j ) <= INT_MAX)) (PreH2 : ((i - 1 ) <= INT_MAX)) (PreH3 : ((Znth (i - 1 ) weights_l 0) <= INT_MAX)) (PreH4 : ((Znth (i - 1 ) values_l 0) <= INT_MAX)) (PreH5 : (((i * width ) + j ) >= INT_MIN)) (PreH6 : ((i - 1 ) >= INT_MIN)) (PreH7 : ((Znth (i - 1 ) weights_l 0) >= INT_MIN)) (PreH8 : ((Znth (i - 1 ) values_l 0) >= INT_MIN)) (PreH9 : (j <> 0)) (PreH10 : (i <> 0)) (PreH11 : (0 <= ((i * width ) + j ))) (PreH12 : (((i * width ) + j ) < ((n + 1 ) * (capacity + 1 ) ))) (PreH13 : (j <= INT_MAX)) (PreH14 : (i <= INT_MAX)) (PreH15 : (width <= INT_MAX)) (PreH16 : (capacity <= INT_MAX)) (PreH17 : (n <= INT_MAX)) (PreH18 : (j >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (width >= INT_MIN)) (PreH21 : (capacity >= INT_MIN)) (PreH22 : (n >= INT_MIN)) (PreH23 : (j <= capacity)) (PreH24 : (width = (capacity + 1 ))) (PreH25 : (0 <= n)) (PreH26 : (n <= 300)) (PreH27 : (0 <= capacity)) (PreH28 : (capacity <= 300)) (PreH29 : (0 <= i)) (PreH30 : (i <= n)) (PreH31 : (0 <= j)) (PreH32 : (j <= (capacity + 1 ))) (PreH33 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH34 : ((@Forall Z) (Z.le (0)) values_l )) (PreH35 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH36 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH37 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH38 : (KnapsackRowProgress weights_l values_l capacity dp_l i j )),
  TT && emp 
|--
  “ ((((i - 1 ) * (capacity + 1 ) ) + j ) < ((i * (capacity + 1 ) ) + j )) ”
  &&  emp
).

Definition zeroOneKnapsack_entail_wit_4_split_goal_1 :=
forall (weights_l: (@list Z)) (values_l: (@list Z)) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (((i * width ) + j ) <= INT_MAX)) (PreH2 : ((i - 1 ) <= INT_MAX)) (PreH3 : ((Znth (i - 1 ) weights_l 0) <= INT_MAX)) (PreH4 : ((Znth (i - 1 ) values_l 0) <= INT_MAX)) (PreH5 : (((i * width ) + j ) >= INT_MIN)) (PreH6 : ((i - 1 ) >= INT_MIN)) (PreH7 : ((Znth (i - 1 ) weights_l 0) >= INT_MIN)) (PreH8 : ((Znth (i - 1 ) values_l 0) >= INT_MIN)) (PreH9 : (j <> 0)) (PreH10 : (i <> 0)) (PreH11 : (0 <= ((i * width ) + j ))) (PreH12 : (((i * width ) + j ) < ((n + 1 ) * (capacity + 1 ) ))) (PreH13 : (j <= INT_MAX)) (PreH14 : (i <= INT_MAX)) (PreH15 : (width <= INT_MAX)) (PreH16 : (capacity <= INT_MAX)) (PreH17 : (n <= INT_MAX)) (PreH18 : (j >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (width >= INT_MIN)) (PreH21 : (capacity >= INT_MIN)) (PreH22 : (n >= INT_MIN)) (PreH23 : (j <= capacity)) (PreH24 : (width = (capacity + 1 ))) (PreH25 : (0 <= n)) (PreH26 : (n <= 300)) (PreH27 : (0 <= capacity)) (PreH28 : (capacity <= 300)) (PreH29 : (0 <= i)) (PreH30 : (i <= n)) (PreH31 : (0 <= j)) (PreH32 : (j <= (capacity + 1 ))) (PreH33 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH34 : ((@Forall Z) (Z.le (0)) values_l )) (PreH35 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH36 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH37 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH38 : (KnapsackRowProgress weights_l values_l capacity dp_l i j )),
  ((((i - 1 ) * (capacity + 1 ) ) + j ) < ((i * (capacity + 1 ) ) + j ))
.

Definition zeroOneKnapsack_entail_wit_5 :=
(
forall (weights_l: (@list Z)) (values_l: (@list Z)) (weights: Z) (values: Z) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : ((Znth (i - 1 ) weights_l 0) <= j)) (PreH2 : (0 <= (((i - 1 ) * width ) + j ))) (PreH3 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH4 : (((i * width ) + j ) <= INT_MAX)) (PreH5 : ((i - 1 ) <= INT_MAX)) (PreH6 : ((Znth (i - 1 ) weights_l 0) <= INT_MAX)) (PreH7 : ((Znth (i - 1 ) values_l 0) <= INT_MAX)) (PreH8 : (((i * width ) + j ) >= INT_MIN)) (PreH9 : ((i - 1 ) >= INT_MIN)) (PreH10 : ((Znth (i - 1 ) weights_l 0) >= INT_MIN)) (PreH11 : ((Znth (i - 1 ) values_l 0) >= INT_MIN)) (PreH12 : (j <> 0)) (PreH13 : (i <> 0)) (PreH14 : (0 <= ((i * width ) + j ))) (PreH15 : (((i * width ) + j ) < ((n + 1 ) * (capacity + 1 ) ))) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (width <= INT_MAX)) (PreH19 : (capacity <= INT_MAX)) (PreH20 : (n <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (width >= INT_MIN)) (PreH24 : (capacity >= INT_MIN)) (PreH25 : (n >= INT_MIN)) (PreH26 : (j <= capacity)) (PreH27 : (width = (capacity + 1 ))) (PreH28 : (0 <= n)) (PreH29 : (n <= 300)) (PreH30 : (0 <= capacity)) (PreH31 : (capacity <= 300)) (PreH32 : (0 <= i)) (PreH33 : (i <= n)) (PreH34 : (0 <= j)) (PreH35 : (j <= (capacity + 1 ))) (PreH36 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH37 : ((@Forall Z) (Z.le (0)) values_l )) (PreH38 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH39 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH40 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH41 : (KnapsackRowProgress weights_l values_l capacity dp_l i j )),
  (IntArray.seg ( &( "dp" ) ) 0 ((i * width ) + j ) dp_l )
  **  ((( &( "without" ) )) # Int  |-> (Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full values n values_l )
  **  ((( &( "v" ) )) # Int  |-> (Znth (i - 1 ) values_l 0))
  **  (IntArray.full weights n weights_l )
  **  ((( &( "w" ) )) # Int  |-> (Znth (i - 1 ) weights_l 0))
  **  ((( &( "item" ) )) # Int  |-> (i - 1 ))
  **  ((( &( "idx" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  (IntArray.undef_seg ( &( "dp" ) ) ((i * width ) + j ) ((n + 1 ) * (capacity + 1 ) ) )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
|--
  “ (0 <= (((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) )) ”
  &&  “ ((((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ) < ((i * width ) + j )) ”
  &&  “ ((Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0) <= INT_MAX) ”
  &&  “ ((Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0) >= INT_MIN) ”
  &&  “ ((Znth (i - 1 ) weights_l 0) <= j) ”
  &&  “ (0 <= (((i - 1 ) * width ) + j )) ”
  &&  “ ((((i - 1 ) * width ) + j ) < ((i * width ) + j )) ”
  &&  “ (((i * width ) + j ) <= INT_MAX) ”
  &&  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((Znth (i - 1 ) weights_l 0) <= INT_MAX) ”
  &&  “ ((Znth (i - 1 ) values_l 0) <= INT_MAX) ”
  &&  “ (((i * width ) + j ) >= INT_MIN) ”
  &&  “ ((i - 1 ) >= INT_MIN) ”
  &&  “ ((Znth (i - 1 ) weights_l 0) >= INT_MIN) ”
  &&  “ ((Znth (i - 1 ) values_l 0) >= INT_MIN) ”
  &&  “ (j <> 0) ”
  &&  “ (i <> 0) ”
  &&  “ (0 <= ((i * width ) + j )) ”
  &&  “ (((i * width ) + j ) < ((n + 1 ) * (capacity + 1 ) )) ”
  &&  “ (j <= INT_MAX) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (width <= INT_MAX) ”
  &&  “ (capacity <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (j >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (width >= INT_MIN) ”
  &&  “ (capacity >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (j <= capacity) ”
  &&  “ (width = (capacity + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 300) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 300) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (capacity + 1 )) ”
  &&  “ ((@Forall Z) (Z.le (1)) weights_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) values_l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) values_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) dp_l ) ”
  &&  “ ((@Forall Z) (Z.ge (4000000)) dp_l ) ”
  &&  “ (KnapsackRowProgress weights_l values_l capacity dp_l i j ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "w" ) )) # Int  |-> (Znth (i - 1 ) weights_l 0))
  **  (IntArray.seg ( &( "dp" ) ) 0 ((i * width ) + j ) dp_l )
  **  ((( &( "without" ) )) # Int  |-> (Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0))
  **  (IntArray.full values n values_l )
  **  ((( &( "v" ) )) # Int  |-> (Znth (i - 1 ) values_l 0))
  **  (IntArray.full weights n weights_l )
  **  ((( &( "item" ) )) # Int  |-> (i - 1 ))
  **  ((( &( "idx" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  (IntArray.undef_seg ( &( "dp" ) ) ((i * width ) + j ) ((n + 1 ) * (capacity + 1 ) ) )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
) \/
(
forall (weights_l: (@list Z)) (values_l: (@list Z)) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : ((Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0) <= INT_MAX)) (PreH2 : ((Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0) >= INT_MIN)) (PreH3 : ((Znth (i - 1 ) weights_l 0) <= j)) (PreH4 : (0 <= (((i - 1 ) * width ) + j ))) (PreH5 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH6 : (((i * width ) + j ) <= INT_MAX)) (PreH7 : ((i - 1 ) <= INT_MAX)) (PreH8 : ((Znth (i - 1 ) weights_l 0) <= INT_MAX)) (PreH9 : ((Znth (i - 1 ) values_l 0) <= INT_MAX)) (PreH10 : (((i * width ) + j ) >= INT_MIN)) (PreH11 : ((i - 1 ) >= INT_MIN)) (PreH12 : ((Znth (i - 1 ) weights_l 0) >= INT_MIN)) (PreH13 : ((Znth (i - 1 ) values_l 0) >= INT_MIN)) (PreH14 : (j <> 0)) (PreH15 : (i <> 0)) (PreH16 : (0 <= ((i * width ) + j ))) (PreH17 : (((i * width ) + j ) < ((n + 1 ) * (capacity + 1 ) ))) (PreH18 : (j <= INT_MAX)) (PreH19 : (i <= INT_MAX)) (PreH20 : (width <= INT_MAX)) (PreH21 : (capacity <= INT_MAX)) (PreH22 : (n <= INT_MAX)) (PreH23 : (j >= INT_MIN)) (PreH24 : (i >= INT_MIN)) (PreH25 : (width >= INT_MIN)) (PreH26 : (capacity >= INT_MIN)) (PreH27 : (n >= INT_MIN)) (PreH28 : (j <= capacity)) (PreH29 : (width = (capacity + 1 ))) (PreH30 : (0 <= n)) (PreH31 : (n <= 300)) (PreH32 : (0 <= capacity)) (PreH33 : (capacity <= 300)) (PreH34 : (0 <= i)) (PreH35 : (i <= n)) (PreH36 : (0 <= j)) (PreH37 : (j <= (capacity + 1 ))) (PreH38 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH39 : ((@Forall Z) (Z.le (0)) values_l )) (PreH40 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH41 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH42 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH43 : (KnapsackRowProgress weights_l values_l capacity dp_l i j )),
  TT && emp 
|--
  “ ((((i - 1 ) * (capacity + 1 ) ) + (j - (Znth (i - 1 ) weights_l 0) ) ) < ((i * (capacity + 1 ) ) + j )) ”
  &&  emp
).

Definition zeroOneKnapsack_entail_wit_5_split_goal_1 :=
forall (weights_l: (@list Z)) (values_l: (@list Z)) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : ((Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0) <= INT_MAX)) (PreH2 : ((Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0) >= INT_MIN)) (PreH3 : ((Znth (i - 1 ) weights_l 0) <= j)) (PreH4 : (0 <= (((i - 1 ) * width ) + j ))) (PreH5 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH6 : (((i * width ) + j ) <= INT_MAX)) (PreH7 : ((i - 1 ) <= INT_MAX)) (PreH8 : ((Znth (i - 1 ) weights_l 0) <= INT_MAX)) (PreH9 : ((Znth (i - 1 ) values_l 0) <= INT_MAX)) (PreH10 : (((i * width ) + j ) >= INT_MIN)) (PreH11 : ((i - 1 ) >= INT_MIN)) (PreH12 : ((Znth (i - 1 ) weights_l 0) >= INT_MIN)) (PreH13 : ((Znth (i - 1 ) values_l 0) >= INT_MIN)) (PreH14 : (j <> 0)) (PreH15 : (i <> 0)) (PreH16 : (0 <= ((i * width ) + j ))) (PreH17 : (((i * width ) + j ) < ((n + 1 ) * (capacity + 1 ) ))) (PreH18 : (j <= INT_MAX)) (PreH19 : (i <= INT_MAX)) (PreH20 : (width <= INT_MAX)) (PreH21 : (capacity <= INT_MAX)) (PreH22 : (n <= INT_MAX)) (PreH23 : (j >= INT_MIN)) (PreH24 : (i >= INT_MIN)) (PreH25 : (width >= INT_MIN)) (PreH26 : (capacity >= INT_MIN)) (PreH27 : (n >= INT_MIN)) (PreH28 : (j <= capacity)) (PreH29 : (width = (capacity + 1 ))) (PreH30 : (0 <= n)) (PreH31 : (n <= 300)) (PreH32 : (0 <= capacity)) (PreH33 : (capacity <= 300)) (PreH34 : (0 <= i)) (PreH35 : (i <= n)) (PreH36 : (0 <= j)) (PreH37 : (j <= (capacity + 1 ))) (PreH38 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH39 : ((@Forall Z) (Z.le (0)) values_l )) (PreH40 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH41 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH42 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH43 : (KnapsackRowProgress weights_l values_l capacity dp_l i j )),
  ((((i - 1 ) * (capacity + 1 ) ) + (j - (Znth (i - 1 ) weights_l 0) ) ) < ((i * (capacity + 1 ) ) + j ))
.

Definition zeroOneKnapsack_entail_wit_6_1 :=
(
forall (weights_l: (@list Z)) (values_l: (@list Z)) (weights: Z) (values: Z) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i = 0)) (PreH2 : (0 <= ((i * width ) + j ))) (PreH3 : (((i * width ) + j ) < ((n + 1 ) * (capacity + 1 ) ))) (PreH4 : (j <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (width <= INT_MAX)) (PreH7 : (capacity <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (j >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (width >= INT_MIN)) (PreH12 : (capacity >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (j <= capacity)) (PreH15 : (width = (capacity + 1 ))) (PreH16 : (0 <= n)) (PreH17 : (n <= 300)) (PreH18 : (0 <= capacity)) (PreH19 : (capacity <= 300)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (0 <= j)) (PreH23 : (j <= (capacity + 1 ))) (PreH24 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH25 : ((@Forall Z) (Z.le (0)) values_l )) (PreH26 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH27 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH28 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH29 : (KnapsackRowProgress weights_l values_l capacity dp_l i j )),
  (IntArray.seg ( &( "dp" ) ) 0 (((i * width ) + j ) + 1 ) ((@app Z) (dp_l) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "dp" ) ) (((i * width ) + j ) + 1 ) ((n + 1 ) * (capacity + 1 ) ) )
  **  (IntArray.full weights n weights_l )
  **  (IntArray.full values n values_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
|--
  EX (dp_l_2: (@list Z)) ,
  “ (width = (capacity + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 300) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 300) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= (capacity + 1 )) ”
  &&  “ ((@Forall Z) (Z.le (1)) weights_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) values_l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) values_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) dp_l_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (4000000)) dp_l_2 ) ”
  &&  “ (KnapsackRowProgress weights_l values_l capacity dp_l_2 i (j + 1 ) ) ”
  &&  (IntArray.full weights n weights_l )
  **  (IntArray.full values n values_l )
  **  (IntArray.seg ( &( "dp" ) ) 0 ((i * width ) + (j + 1 ) ) dp_l_2 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((i * width ) + (j + 1 ) ) ((n + 1 ) * (capacity + 1 ) ) )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
) \/
(
forall (weights_l: (@list Z)) (values_l: (@list Z)) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i = 0)) (PreH2 : (0 <= ((i * width ) + j ))) (PreH3 : (((i * width ) + j ) < ((n + 1 ) * (capacity + 1 ) ))) (PreH4 : (j <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (width <= INT_MAX)) (PreH7 : (capacity <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (j >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (width >= INT_MIN)) (PreH12 : (capacity >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (j <= capacity)) (PreH15 : (width = (capacity + 1 ))) (PreH16 : (0 <= n)) (PreH17 : (n <= 300)) (PreH18 : (0 <= capacity)) (PreH19 : (capacity <= 300)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (0 <= j)) (PreH23 : (j <= (capacity + 1 ))) (PreH24 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH25 : ((@Forall Z) (Z.le (0)) values_l )) (PreH26 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH27 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH28 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH29 : (KnapsackRowProgress weights_l values_l capacity dp_l i j )),
  (IntArray.seg ( &( "dp" ) ) 0 (((i * width ) + j ) + 1 ) ((@app Z) (dp_l) (((@cons Z) (0) ((@nil Z))))) )
|--
  EX (dp_l_2: (@list Z)) ,
  “ (width = (capacity + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 300) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 300) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= (capacity + 1 )) ”
  &&  “ ((@Forall Z) (Z.le (1)) weights_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) values_l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) values_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) dp_l_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (4000000)) dp_l_2 ) ”
  &&  “ (KnapsackRowProgress weights_l values_l capacity dp_l_2 i (j + 1 ) ) ”
  &&  (IntArray.seg ( &( "dp" ) ) 0 ((i * width ) + (j + 1 ) ) dp_l_2 )
).

Definition zeroOneKnapsack_entail_wit_6_2 :=
(
forall (weights_l: (@list Z)) (values_l: (@list Z)) (weights: Z) (values: Z) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j = 0)) (PreH2 : (i <> 0)) (PreH3 : (0 <= ((i * width ) + j ))) (PreH4 : (((i * width ) + j ) < ((n + 1 ) * (capacity + 1 ) ))) (PreH5 : (j <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (width <= INT_MAX)) (PreH8 : (capacity <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (j >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (width >= INT_MIN)) (PreH13 : (capacity >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (j <= capacity)) (PreH16 : (width = (capacity + 1 ))) (PreH17 : (0 <= n)) (PreH18 : (n <= 300)) (PreH19 : (0 <= capacity)) (PreH20 : (capacity <= 300)) (PreH21 : (0 <= i)) (PreH22 : (i <= n)) (PreH23 : (0 <= j)) (PreH24 : (j <= (capacity + 1 ))) (PreH25 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH26 : ((@Forall Z) (Z.le (0)) values_l )) (PreH27 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH28 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH29 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH30 : (KnapsackRowProgress weights_l values_l capacity dp_l i j )),
  (IntArray.seg ( &( "dp" ) ) 0 (((i * width ) + j ) + 1 ) ((@app Z) (dp_l) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "dp" ) ) (((i * width ) + j ) + 1 ) ((n + 1 ) * (capacity + 1 ) ) )
  **  (IntArray.full weights n weights_l )
  **  (IntArray.full values n values_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
|--
  EX (dp_l_2: (@list Z)) ,
  “ (width = (capacity + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 300) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 300) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= (capacity + 1 )) ”
  &&  “ ((@Forall Z) (Z.le (1)) weights_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) values_l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) values_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) dp_l_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (4000000)) dp_l_2 ) ”
  &&  “ (KnapsackRowProgress weights_l values_l capacity dp_l_2 i (j + 1 ) ) ”
  &&  (IntArray.full weights n weights_l )
  **  (IntArray.full values n values_l )
  **  (IntArray.seg ( &( "dp" ) ) 0 ((i * width ) + (j + 1 ) ) dp_l_2 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((i * width ) + (j + 1 ) ) ((n + 1 ) * (capacity + 1 ) ) )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
) \/
(
forall (weights_l: (@list Z)) (values_l: (@list Z)) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j = 0)) (PreH2 : (i <> 0)) (PreH3 : (0 <= ((i * width ) + j ))) (PreH4 : (((i * width ) + j ) < ((n + 1 ) * (capacity + 1 ) ))) (PreH5 : (j <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (width <= INT_MAX)) (PreH8 : (capacity <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (j >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (width >= INT_MIN)) (PreH13 : (capacity >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (j <= capacity)) (PreH16 : (width = (capacity + 1 ))) (PreH17 : (0 <= n)) (PreH18 : (n <= 300)) (PreH19 : (0 <= capacity)) (PreH20 : (capacity <= 300)) (PreH21 : (0 <= i)) (PreH22 : (i <= n)) (PreH23 : (0 <= j)) (PreH24 : (j <= (capacity + 1 ))) (PreH25 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH26 : ((@Forall Z) (Z.le (0)) values_l )) (PreH27 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH28 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH29 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH30 : (KnapsackRowProgress weights_l values_l capacity dp_l i j )),
  (IntArray.seg ( &( "dp" ) ) 0 (((i * width ) + j ) + 1 ) ((@app Z) (dp_l) (((@cons Z) (0) ((@nil Z))))) )
|--
  EX (dp_l_2: (@list Z)) ,
  “ (width = (capacity + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 300) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 300) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= (capacity + 1 )) ”
  &&  “ ((@Forall Z) (Z.le (1)) weights_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) values_l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) values_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) dp_l_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (4000000)) dp_l_2 ) ”
  &&  “ (KnapsackRowProgress weights_l values_l capacity dp_l_2 i (j + 1 ) ) ”
  &&  (IntArray.seg ( &( "dp" ) ) 0 ((i * width ) + (j + 1 ) ) dp_l_2 )
).

Definition zeroOneKnapsack_entail_wit_6_3 :=
(
forall (weights_l: (@list Z)) (values_l: (@list Z)) (weights: Z) (values: Z) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (((Znth ((((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ) - 0 ) dp_l 0) + (Znth (i - 1 ) values_l 0) ) > (Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0))) (PreH2 : (0 <= (((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ))) (PreH3 : ((((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ) < ((i * width ) + j ))) (PreH4 : ((Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0) <= INT_MAX)) (PreH5 : ((Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0) >= INT_MIN)) (PreH6 : ((Znth (i - 1 ) weights_l 0) <= j)) (PreH7 : (0 <= (((i - 1 ) * width ) + j ))) (PreH8 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH9 : (((i * width ) + j ) <= INT_MAX)) (PreH10 : ((i - 1 ) <= INT_MAX)) (PreH11 : ((Znth (i - 1 ) weights_l 0) <= INT_MAX)) (PreH12 : ((Znth (i - 1 ) values_l 0) <= INT_MAX)) (PreH13 : (((i * width ) + j ) >= INT_MIN)) (PreH14 : ((i - 1 ) >= INT_MIN)) (PreH15 : ((Znth (i - 1 ) weights_l 0) >= INT_MIN)) (PreH16 : ((Znth (i - 1 ) values_l 0) >= INT_MIN)) (PreH17 : (j <> 0)) (PreH18 : (i <> 0)) (PreH19 : (0 <= ((i * width ) + j ))) (PreH20 : (((i * width ) + j ) < ((n + 1 ) * (capacity + 1 ) ))) (PreH21 : (j <= INT_MAX)) (PreH22 : (i <= INT_MAX)) (PreH23 : (width <= INT_MAX)) (PreH24 : (capacity <= INT_MAX)) (PreH25 : (n <= INT_MAX)) (PreH26 : (j >= INT_MIN)) (PreH27 : (i >= INT_MIN)) (PreH28 : (width >= INT_MIN)) (PreH29 : (capacity >= INT_MIN)) (PreH30 : (n >= INT_MIN)) (PreH31 : (j <= capacity)) (PreH32 : (width = (capacity + 1 ))) (PreH33 : (0 <= n)) (PreH34 : (n <= 300)) (PreH35 : (0 <= capacity)) (PreH36 : (capacity <= 300)) (PreH37 : (0 <= i)) (PreH38 : (i <= n)) (PreH39 : (0 <= j)) (PreH40 : (j <= (capacity + 1 ))) (PreH41 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH42 : ((@Forall Z) (Z.le (0)) values_l )) (PreH43 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH44 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH45 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH46 : (KnapsackRowProgress weights_l values_l capacity dp_l i j )),
  (IntArray.seg ( &( "dp" ) ) 0 (((i * width ) + j ) + 1 ) ((@app Z) (dp_l) (((@cons Z) (((Znth ((((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ) - 0 ) dp_l 0) + (Znth (i - 1 ) values_l 0) )) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "dp" ) ) (((i * width ) + j ) + 1 ) ((n + 1 ) * (capacity + 1 ) ) )
  **  (IntArray.full values n values_l )
  **  (IntArray.full weights n weights_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
|--
  EX (dp_l_2: (@list Z)) ,
  “ (width = (capacity + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 300) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 300) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= (capacity + 1 )) ”
  &&  “ ((@Forall Z) (Z.le (1)) weights_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) values_l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) values_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) dp_l_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (4000000)) dp_l_2 ) ”
  &&  “ (KnapsackRowProgress weights_l values_l capacity dp_l_2 i (j + 1 ) ) ”
  &&  (IntArray.full weights n weights_l )
  **  (IntArray.full values n values_l )
  **  (IntArray.seg ( &( "dp" ) ) 0 ((i * width ) + (j + 1 ) ) dp_l_2 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((i * width ) + (j + 1 ) ) ((n + 1 ) * (capacity + 1 ) ) )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
) \/
(
forall (weights_l: (@list Z)) (values_l: (@list Z)) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (((Znth ((((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ) - 0 ) dp_l 0) + (Znth (i - 1 ) values_l 0) ) > (Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0))) (PreH2 : (0 <= (((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ))) (PreH3 : ((((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ) < ((i * width ) + j ))) (PreH4 : ((Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0) <= INT_MAX)) (PreH5 : ((Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0) >= INT_MIN)) (PreH6 : ((Znth (i - 1 ) weights_l 0) <= j)) (PreH7 : (0 <= (((i - 1 ) * width ) + j ))) (PreH8 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH9 : (((i * width ) + j ) <= INT_MAX)) (PreH10 : ((i - 1 ) <= INT_MAX)) (PreH11 : ((Znth (i - 1 ) weights_l 0) <= INT_MAX)) (PreH12 : ((Znth (i - 1 ) values_l 0) <= INT_MAX)) (PreH13 : (((i * width ) + j ) >= INT_MIN)) (PreH14 : ((i - 1 ) >= INT_MIN)) (PreH15 : ((Znth (i - 1 ) weights_l 0) >= INT_MIN)) (PreH16 : ((Znth (i - 1 ) values_l 0) >= INT_MIN)) (PreH17 : (j <> 0)) (PreH18 : (i <> 0)) (PreH19 : (0 <= ((i * width ) + j ))) (PreH20 : (((i * width ) + j ) < ((n + 1 ) * (capacity + 1 ) ))) (PreH21 : (j <= INT_MAX)) (PreH22 : (i <= INT_MAX)) (PreH23 : (width <= INT_MAX)) (PreH24 : (capacity <= INT_MAX)) (PreH25 : (n <= INT_MAX)) (PreH26 : (j >= INT_MIN)) (PreH27 : (i >= INT_MIN)) (PreH28 : (width >= INT_MIN)) (PreH29 : (capacity >= INT_MIN)) (PreH30 : (n >= INT_MIN)) (PreH31 : (j <= capacity)) (PreH32 : (width = (capacity + 1 ))) (PreH33 : (0 <= n)) (PreH34 : (n <= 300)) (PreH35 : (0 <= capacity)) (PreH36 : (capacity <= 300)) (PreH37 : (0 <= i)) (PreH38 : (i <= n)) (PreH39 : (0 <= j)) (PreH40 : (j <= (capacity + 1 ))) (PreH41 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH42 : ((@Forall Z) (Z.le (0)) values_l )) (PreH43 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH44 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH45 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH46 : (KnapsackRowProgress weights_l values_l capacity dp_l i j )),
  (IntArray.seg ( &( "dp" ) ) 0 (((i * width ) + j ) + 1 ) ((@app Z) (dp_l) (((@cons Z) (((Znth ((((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ) - 0 ) dp_l 0) + (Znth (i - 1 ) values_l 0) )) ((@nil Z))))) )
|--
  EX (dp_l_2: (@list Z)) ,
  “ (width = (capacity + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 300) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 300) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= (capacity + 1 )) ”
  &&  “ ((@Forall Z) (Z.le (1)) weights_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) values_l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) values_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) dp_l_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (4000000)) dp_l_2 ) ”
  &&  “ (KnapsackRowProgress weights_l values_l capacity dp_l_2 i (j + 1 ) ) ”
  &&  (IntArray.seg ( &( "dp" ) ) 0 ((i * width ) + (j + 1 ) ) dp_l_2 )
).

Definition zeroOneKnapsack_entail_wit_6_4 :=
(
forall (weights_l: (@list Z)) (values_l: (@list Z)) (weights: Z) (values: Z) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (((Znth ((((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ) - 0 ) dp_l 0) + (Znth (i - 1 ) values_l 0) ) <= (Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0))) (PreH2 : (0 <= (((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ))) (PreH3 : ((((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ) < ((i * width ) + j ))) (PreH4 : ((Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0) <= INT_MAX)) (PreH5 : ((Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0) >= INT_MIN)) (PreH6 : ((Znth (i - 1 ) weights_l 0) <= j)) (PreH7 : (0 <= (((i - 1 ) * width ) + j ))) (PreH8 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH9 : (((i * width ) + j ) <= INT_MAX)) (PreH10 : ((i - 1 ) <= INT_MAX)) (PreH11 : ((Znth (i - 1 ) weights_l 0) <= INT_MAX)) (PreH12 : ((Znth (i - 1 ) values_l 0) <= INT_MAX)) (PreH13 : (((i * width ) + j ) >= INT_MIN)) (PreH14 : ((i - 1 ) >= INT_MIN)) (PreH15 : ((Znth (i - 1 ) weights_l 0) >= INT_MIN)) (PreH16 : ((Znth (i - 1 ) values_l 0) >= INT_MIN)) (PreH17 : (j <> 0)) (PreH18 : (i <> 0)) (PreH19 : (0 <= ((i * width ) + j ))) (PreH20 : (((i * width ) + j ) < ((n + 1 ) * (capacity + 1 ) ))) (PreH21 : (j <= INT_MAX)) (PreH22 : (i <= INT_MAX)) (PreH23 : (width <= INT_MAX)) (PreH24 : (capacity <= INT_MAX)) (PreH25 : (n <= INT_MAX)) (PreH26 : (j >= INT_MIN)) (PreH27 : (i >= INT_MIN)) (PreH28 : (width >= INT_MIN)) (PreH29 : (capacity >= INT_MIN)) (PreH30 : (n >= INT_MIN)) (PreH31 : (j <= capacity)) (PreH32 : (width = (capacity + 1 ))) (PreH33 : (0 <= n)) (PreH34 : (n <= 300)) (PreH35 : (0 <= capacity)) (PreH36 : (capacity <= 300)) (PreH37 : (0 <= i)) (PreH38 : (i <= n)) (PreH39 : (0 <= j)) (PreH40 : (j <= (capacity + 1 ))) (PreH41 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH42 : ((@Forall Z) (Z.le (0)) values_l )) (PreH43 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH44 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH45 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH46 : (KnapsackRowProgress weights_l values_l capacity dp_l i j )),
  (IntArray.seg ( &( "dp" ) ) 0 (((i * width ) + j ) + 1 ) ((@app Z) (dp_l) (((@cons Z) ((Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "dp" ) ) (((i * width ) + j ) + 1 ) ((n + 1 ) * (capacity + 1 ) ) )
  **  (IntArray.full values n values_l )
  **  (IntArray.full weights n weights_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
|--
  EX (dp_l_2: (@list Z)) ,
  “ (width = (capacity + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 300) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 300) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= (capacity + 1 )) ”
  &&  “ ((@Forall Z) (Z.le (1)) weights_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) values_l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) values_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) dp_l_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (4000000)) dp_l_2 ) ”
  &&  “ (KnapsackRowProgress weights_l values_l capacity dp_l_2 i (j + 1 ) ) ”
  &&  (IntArray.full weights n weights_l )
  **  (IntArray.full values n values_l )
  **  (IntArray.seg ( &( "dp" ) ) 0 ((i * width ) + (j + 1 ) ) dp_l_2 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((i * width ) + (j + 1 ) ) ((n + 1 ) * (capacity + 1 ) ) )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
) \/
(
forall (weights_l: (@list Z)) (values_l: (@list Z)) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (((Znth ((((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ) - 0 ) dp_l 0) + (Znth (i - 1 ) values_l 0) ) <= (Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0))) (PreH2 : (0 <= (((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ))) (PreH3 : ((((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ) < ((i * width ) + j ))) (PreH4 : ((Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0) <= INT_MAX)) (PreH5 : ((Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0) >= INT_MIN)) (PreH6 : ((Znth (i - 1 ) weights_l 0) <= j)) (PreH7 : (0 <= (((i - 1 ) * width ) + j ))) (PreH8 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH9 : (((i * width ) + j ) <= INT_MAX)) (PreH10 : ((i - 1 ) <= INT_MAX)) (PreH11 : ((Znth (i - 1 ) weights_l 0) <= INT_MAX)) (PreH12 : ((Znth (i - 1 ) values_l 0) <= INT_MAX)) (PreH13 : (((i * width ) + j ) >= INT_MIN)) (PreH14 : ((i - 1 ) >= INT_MIN)) (PreH15 : ((Znth (i - 1 ) weights_l 0) >= INT_MIN)) (PreH16 : ((Znth (i - 1 ) values_l 0) >= INT_MIN)) (PreH17 : (j <> 0)) (PreH18 : (i <> 0)) (PreH19 : (0 <= ((i * width ) + j ))) (PreH20 : (((i * width ) + j ) < ((n + 1 ) * (capacity + 1 ) ))) (PreH21 : (j <= INT_MAX)) (PreH22 : (i <= INT_MAX)) (PreH23 : (width <= INT_MAX)) (PreH24 : (capacity <= INT_MAX)) (PreH25 : (n <= INT_MAX)) (PreH26 : (j >= INT_MIN)) (PreH27 : (i >= INT_MIN)) (PreH28 : (width >= INT_MIN)) (PreH29 : (capacity >= INT_MIN)) (PreH30 : (n >= INT_MIN)) (PreH31 : (j <= capacity)) (PreH32 : (width = (capacity + 1 ))) (PreH33 : (0 <= n)) (PreH34 : (n <= 300)) (PreH35 : (0 <= capacity)) (PreH36 : (capacity <= 300)) (PreH37 : (0 <= i)) (PreH38 : (i <= n)) (PreH39 : (0 <= j)) (PreH40 : (j <= (capacity + 1 ))) (PreH41 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH42 : ((@Forall Z) (Z.le (0)) values_l )) (PreH43 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH44 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH45 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH46 : (KnapsackRowProgress weights_l values_l capacity dp_l i j )),
  (IntArray.seg ( &( "dp" ) ) 0 (((i * width ) + j ) + 1 ) ((@app Z) (dp_l) (((@cons Z) ((Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0)) ((@nil Z))))) )
|--
  EX (dp_l_2: (@list Z)) ,
  “ (width = (capacity + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 300) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 300) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= (capacity + 1 )) ”
  &&  “ ((@Forall Z) (Z.le (1)) weights_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) values_l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) values_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) dp_l_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (4000000)) dp_l_2 ) ”
  &&  “ (KnapsackRowProgress weights_l values_l capacity dp_l_2 i (j + 1 ) ) ”
  &&  (IntArray.seg ( &( "dp" ) ) 0 ((i * width ) + (j + 1 ) ) dp_l_2 )
).

Definition zeroOneKnapsack_entail_wit_6_5 :=
(
forall (weights_l: (@list Z)) (values_l: (@list Z)) (weights: Z) (values: Z) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : ((Znth (i - 1 ) weights_l 0) > j)) (PreH2 : (0 <= (((i - 1 ) * width ) + j ))) (PreH3 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH4 : (((i * width ) + j ) <= INT_MAX)) (PreH5 : ((i - 1 ) <= INT_MAX)) (PreH6 : ((Znth (i - 1 ) weights_l 0) <= INT_MAX)) (PreH7 : ((Znth (i - 1 ) values_l 0) <= INT_MAX)) (PreH8 : (((i * width ) + j ) >= INT_MIN)) (PreH9 : ((i - 1 ) >= INT_MIN)) (PreH10 : ((Znth (i - 1 ) weights_l 0) >= INT_MIN)) (PreH11 : ((Znth (i - 1 ) values_l 0) >= INT_MIN)) (PreH12 : (j <> 0)) (PreH13 : (i <> 0)) (PreH14 : (0 <= ((i * width ) + j ))) (PreH15 : (((i * width ) + j ) < ((n + 1 ) * (capacity + 1 ) ))) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (width <= INT_MAX)) (PreH19 : (capacity <= INT_MAX)) (PreH20 : (n <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (width >= INT_MIN)) (PreH24 : (capacity >= INT_MIN)) (PreH25 : (n >= INT_MIN)) (PreH26 : (j <= capacity)) (PreH27 : (width = (capacity + 1 ))) (PreH28 : (0 <= n)) (PreH29 : (n <= 300)) (PreH30 : (0 <= capacity)) (PreH31 : (capacity <= 300)) (PreH32 : (0 <= i)) (PreH33 : (i <= n)) (PreH34 : (0 <= j)) (PreH35 : (j <= (capacity + 1 ))) (PreH36 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH37 : ((@Forall Z) (Z.le (0)) values_l )) (PreH38 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH39 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH40 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH41 : (KnapsackRowProgress weights_l values_l capacity dp_l i j )),
  (IntArray.seg ( &( "dp" ) ) 0 (((i * width ) + j ) + 1 ) ((@app Z) (dp_l) (((@cons Z) ((Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "dp" ) ) (((i * width ) + j ) + 1 ) ((n + 1 ) * (capacity + 1 ) ) )
  **  (IntArray.full values n values_l )
  **  (IntArray.full weights n weights_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
|--
  EX (dp_l_2: (@list Z)) ,
  “ (width = (capacity + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 300) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 300) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= (capacity + 1 )) ”
  &&  “ ((@Forall Z) (Z.le (1)) weights_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) values_l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) values_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) dp_l_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (4000000)) dp_l_2 ) ”
  &&  “ (KnapsackRowProgress weights_l values_l capacity dp_l_2 i (j + 1 ) ) ”
  &&  (IntArray.full weights n weights_l )
  **  (IntArray.full values n values_l )
  **  (IntArray.seg ( &( "dp" ) ) 0 ((i * width ) + (j + 1 ) ) dp_l_2 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((i * width ) + (j + 1 ) ) ((n + 1 ) * (capacity + 1 ) ) )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
) \/
(
forall (weights_l: (@list Z)) (values_l: (@list Z)) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : ((Znth (i - 1 ) weights_l 0) > j)) (PreH2 : (0 <= (((i - 1 ) * width ) + j ))) (PreH3 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH4 : (((i * width ) + j ) <= INT_MAX)) (PreH5 : ((i - 1 ) <= INT_MAX)) (PreH6 : ((Znth (i - 1 ) weights_l 0) <= INT_MAX)) (PreH7 : ((Znth (i - 1 ) values_l 0) <= INT_MAX)) (PreH8 : (((i * width ) + j ) >= INT_MIN)) (PreH9 : ((i - 1 ) >= INT_MIN)) (PreH10 : ((Znth (i - 1 ) weights_l 0) >= INT_MIN)) (PreH11 : ((Znth (i - 1 ) values_l 0) >= INT_MIN)) (PreH12 : (j <> 0)) (PreH13 : (i <> 0)) (PreH14 : (0 <= ((i * width ) + j ))) (PreH15 : (((i * width ) + j ) < ((n + 1 ) * (capacity + 1 ) ))) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (width <= INT_MAX)) (PreH19 : (capacity <= INT_MAX)) (PreH20 : (n <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (width >= INT_MIN)) (PreH24 : (capacity >= INT_MIN)) (PreH25 : (n >= INT_MIN)) (PreH26 : (j <= capacity)) (PreH27 : (width = (capacity + 1 ))) (PreH28 : (0 <= n)) (PreH29 : (n <= 300)) (PreH30 : (0 <= capacity)) (PreH31 : (capacity <= 300)) (PreH32 : (0 <= i)) (PreH33 : (i <= n)) (PreH34 : (0 <= j)) (PreH35 : (j <= (capacity + 1 ))) (PreH36 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH37 : ((@Forall Z) (Z.le (0)) values_l )) (PreH38 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH39 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH40 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH41 : (KnapsackRowProgress weights_l values_l capacity dp_l i j )),
  (IntArray.seg ( &( "dp" ) ) 0 (((i * width ) + j ) + 1 ) ((@app Z) (dp_l) (((@cons Z) ((Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0)) ((@nil Z))))) )
|--
  EX (dp_l_2: (@list Z)) ,
  “ (width = (capacity + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 300) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 300) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= (capacity + 1 )) ”
  &&  “ ((@Forall Z) (Z.le (1)) weights_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) values_l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) values_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) dp_l_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (4000000)) dp_l_2 ) ”
  &&  “ (KnapsackRowProgress weights_l values_l capacity dp_l_2 i (j + 1 ) ) ”
  &&  (IntArray.seg ( &( "dp" ) ) 0 ((i * width ) + (j + 1 ) ) dp_l_2 )
).

Definition zeroOneKnapsack_entail_wit_7 :=
(
forall (weights_l: (@list Z)) (values_l: (@list Z)) (weights: Z) (values: Z) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > capacity)) (PreH2 : (width = (capacity + 1 ))) (PreH3 : (0 <= n)) (PreH4 : (n <= 300)) (PreH5 : (0 <= capacity)) (PreH6 : (capacity <= 300)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= j)) (PreH10 : (j <= (capacity + 1 ))) (PreH11 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH12 : ((@Forall Z) (Z.le (0)) values_l )) (PreH13 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH14 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH15 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH16 : (KnapsackRowProgress weights_l values_l capacity dp_l i j )),
  (IntArray.full weights n weights_l )
  **  (IntArray.full values n values_l )
  **  (IntArray.seg ( &( "dp" ) ) 0 ((i * width ) + j ) dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((i * width ) + j ) ((n + 1 ) * (capacity + 1 ) ) )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
|--
  EX (dp_l_2: (@list Z)) ,
  “ (width = (capacity + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 300) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 300) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (n + 1 )) ”
  &&  “ ((@Forall Z) (Z.le (1)) weights_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) values_l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) values_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) dp_l_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (4000000)) dp_l_2 ) ”
  &&  “ (KnapsackRowsDone weights_l values_l capacity dp_l_2 (i + 1 ) ) ”
  &&  (IntArray.full weights n weights_l )
  **  (IntArray.full values n values_l )
  **  (IntArray.seg ( &( "dp" ) ) 0 ((i + 1 ) * width ) dp_l_2 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((i + 1 ) * width ) ((n + 1 ) * (capacity + 1 ) ) )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
) \/
(
forall (weights_l: (@list Z)) (values_l: (@list Z)) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > capacity)) (PreH2 : (width = (capacity + 1 ))) (PreH3 : (0 <= n)) (PreH4 : (n <= 300)) (PreH5 : (0 <= capacity)) (PreH6 : (capacity <= 300)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= j)) (PreH10 : (j <= (capacity + 1 ))) (PreH11 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH12 : ((@Forall Z) (Z.le (0)) values_l )) (PreH13 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH14 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH15 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH16 : (KnapsackRowProgress weights_l values_l capacity dp_l i j )),
  (IntArray.seg ( &( "dp" ) ) 0 ((i * width ) + j ) dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((i * width ) + j ) ((n + 1 ) * (capacity + 1 ) ) )
|--
  EX (dp_l_2: (@list Z)) ,
  “ (width = (capacity + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 300) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 300) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (n + 1 )) ”
  &&  “ ((@Forall Z) (Z.le (1)) weights_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) values_l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) values_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) dp_l_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (4000000)) dp_l_2 ) ”
  &&  “ (KnapsackRowsDone weights_l values_l capacity dp_l_2 (i + 1 ) ) ”
  &&  (IntArray.seg ( &( "dp" ) ) 0 ((i + 1 ) * width ) dp_l_2 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((i + 1 ) * width ) ((n + 1 ) * (capacity + 1 ) ) )
).

Definition zeroOneKnapsack_entail_wit_8 :=
(
forall (weights_l: (@list Z)) (values_l: (@list Z)) (weights: Z) (values: Z) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z)  (PreH1 : (i > n)) (PreH2 : (width = (capacity + 1 ))) (PreH3 : (0 <= n)) (PreH4 : (n <= 300)) (PreH5 : (0 <= capacity)) (PreH6 : (capacity <= 300)) (PreH7 : (0 <= i)) (PreH8 : (i <= (n + 1 ))) (PreH9 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH10 : ((@Forall Z) (Z.le (0)) values_l )) (PreH11 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH12 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH13 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH14 : (KnapsackRowsDone weights_l values_l capacity dp_l i )),
  (IntArray.full weights n weights_l )
  **  (IntArray.full values n values_l )
  **  (IntArray.seg ( &( "dp" ) ) 0 (i * width ) dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i * width ) ((n + 1 ) * (capacity + 1 ) ) )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
|--
  EX (dp_l_2: (@list Z)) ,
  “ (width = (capacity + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 300) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 300) ”
  &&  “ (KnapsackMaxValue weights_l values_l n capacity (Znth ((n * width ) + capacity ) dp_l_2 0) ) ”
  &&  “ (0 <= ((n * width ) + capacity )) ”
  &&  “ (((n * width ) + capacity ) < ((n + 1 ) * (capacity + 1 ) )) ”
  &&  (IntArray.full weights n weights_l )
  **  (IntArray.full values n values_l )
  **  (IntArray.full ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) dp_l_2 )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
) \/
(
forall (weights_l: (@list Z)) (values_l: (@list Z)) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z)  (PreH1 : (i > n)) (PreH2 : (width = (capacity + 1 ))) (PreH3 : (0 <= n)) (PreH4 : (n <= 300)) (PreH5 : (0 <= capacity)) (PreH6 : (capacity <= 300)) (PreH7 : (0 <= i)) (PreH8 : (i <= (n + 1 ))) (PreH9 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH10 : ((@Forall Z) (Z.le (0)) values_l )) (PreH11 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH12 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH13 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH14 : (KnapsackRowsDone weights_l values_l capacity dp_l i )),
  (IntArray.seg ( &( "dp" ) ) 0 (i * width ) dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i * width ) ((n + 1 ) * (capacity + 1 ) ) )
|--
  EX (dp_l_2: (@list Z)) ,
  “ (width = (capacity + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 300) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 300) ”
  &&  “ (KnapsackMaxValue weights_l values_l n capacity (Znth ((n * width ) + capacity ) dp_l_2 0) ) ”
  &&  “ (0 <= ((n * width ) + capacity )) ”
  &&  “ (((n * width ) + capacity ) < ((n + 1 ) * (capacity + 1 ) )) ”
  &&  (IntArray.full ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) dp_l_2 )
).

Definition zeroOneKnapsack_entail_wit_9 :=
(
forall (weights_l: (@list Z)) (values_l: (@list Z)) (weights: Z) (values: Z) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z)  (PreH1 : (width = (capacity + 1 ))) (PreH2 : (0 <= n)) (PreH3 : (n <= 300)) (PreH4 : (0 <= capacity)) (PreH5 : (capacity <= 300)) (PreH6 : (KnapsackMaxValue weights_l values_l n capacity (Znth ((n * width ) + capacity ) dp_l 0) )) (PreH7 : (0 <= ((n * width ) + capacity ))) (PreH8 : (((n * width ) + capacity ) < ((n + 1 ) * (capacity + 1 ) ))),
  (IntArray.full ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) dp_l )
  **  ((( &( "width" ) )) # Int  |-> width)
  **  (IntArray.full weights n weights_l )
  **  (IntArray.full values n values_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
|--
  “ (KnapsackMaxValue weights_l values_l n capacity (Znth ((n * width ) + capacity ) dp_l 0) ) ”
  &&  (IntArray.full weights n weights_l )
  **  (IntArray.full values n values_l )
  **  (IntArray.undef_full ( &( "dp" ) ) 90601 )
  **  ((( &( "width" ) )) # Int  |->_)
) \/
(
forall (weights_l: (@list Z)) (values_l: (@list Z)) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z)  (PreH1 : (width = (capacity + 1 ))) (PreH2 : (0 <= n)) (PreH3 : (n <= 300)) (PreH4 : (0 <= capacity)) (PreH5 : (capacity <= 300)) (PreH6 : (KnapsackMaxValue weights_l values_l n capacity (Znth ((n * width ) + capacity ) dp_l 0) )) (PreH7 : (0 <= ((n * width ) + capacity ))) (PreH8 : (((n * width ) + capacity ) < ((n + 1 ) * (capacity + 1 ) ))),
  (IntArray.full ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
|--
  (IntArray.undef_full ( &( "dp" ) ) 90601 )
).

Definition zeroOneKnapsack_entail_wit_9_split_goal_spatial :=
forall (weights_l: (@list Z)) (values_l: (@list Z)) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z)  (PreH1 : (width = (capacity + 1 ))) (PreH2 : (0 <= n)) (PreH3 : (n <= 300)) (PreH4 : (0 <= capacity)) (PreH5 : (capacity <= 300)) (PreH6 : (KnapsackMaxValue weights_l values_l n capacity (Znth ((n * width ) + capacity ) dp_l 0) )) (PreH7 : (0 <= ((n * width ) + capacity ))) (PreH8 : (((n * width ) + capacity ) < ((n + 1 ) * (capacity + 1 ) ))),
  (IntArray.full ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
|--
  (IntArray.undef_full ( &( "dp" ) ) 90601 )
.

Definition zeroOneKnapsack_return_wit_1 :=
forall (weights_l: (@list Z)) (values_l: (@list Z)) (weights: Z) (values: Z) (n: Z) (capacity: Z) (result: Z)  (PreH1 : (KnapsackMaxValue weights_l values_l n capacity result )),
  (IntArray.full weights n weights_l )
  **  (IntArray.full values n values_l )
|--
  “ (KnapsackMaxValue weights_l values_l n capacity result ) ”
  &&  (IntArray.full weights n weights_l )
  **  (IntArray.full values n values_l )
.

Definition zeroOneKnapsack_partial_solve_wit_1 :=
forall (weights_l: (@list Z)) (values_l: (@list Z)) (weights: Z) (values: Z) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i = 0)) (PreH2 : (0 <= ((i * width ) + j ))) (PreH3 : (((i * width ) + j ) < ((n + 1 ) * (capacity + 1 ) ))) (PreH4 : (j <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (width <= INT_MAX)) (PreH7 : (capacity <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (j >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (width >= INT_MIN)) (PreH12 : (capacity >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (j <= capacity)) (PreH15 : (width = (capacity + 1 ))) (PreH16 : (0 <= n)) (PreH17 : (n <= 300)) (PreH18 : (0 <= capacity)) (PreH19 : (capacity <= 300)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (0 <= j)) (PreH23 : (j <= (capacity + 1 ))) (PreH24 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH25 : ((@Forall Z) (Z.le (0)) values_l )) (PreH26 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH27 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH28 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH29 : (KnapsackRowProgress weights_l values_l capacity dp_l i j )),
  (IntArray.full weights n weights_l )
  **  (IntArray.full values n values_l )
  **  (IntArray.seg ( &( "dp" ) ) 0 ((i * width ) + j ) dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((i * width ) + j ) ((n + 1 ) * (capacity + 1 ) ) )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
|--
  “ (i = 0) ”
  &&  “ (0 <= ((i * width ) + j )) ”
  &&  “ (((i * width ) + j ) < ((n + 1 ) * (capacity + 1 ) )) ”
  &&  “ (j <= INT_MAX) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (width <= INT_MAX) ”
  &&  “ (capacity <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (j >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (width >= INT_MIN) ”
  &&  “ (capacity >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (j <= capacity) ”
  &&  “ (width = (capacity + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 300) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 300) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (capacity + 1 )) ”
  &&  “ ((@Forall Z) (Z.le (1)) weights_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) values_l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) values_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) dp_l ) ”
  &&  “ ((@Forall Z) (Z.ge (4000000)) dp_l ) ”
  &&  “ (KnapsackRowProgress weights_l values_l capacity dp_l i j ) ”
  &&  (((( &( "dp" ) ) + (((i * width ) + j ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ( &( "dp" ) ) (((i * width ) + j ) + 1 ) ((n + 1 ) * (capacity + 1 ) ) )
  **  (IntArray.full weights n weights_l )
  **  (IntArray.full values n values_l )
  **  (IntArray.seg ( &( "dp" ) ) 0 ((i * width ) + j ) dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
.

Definition zeroOneKnapsack_partial_solve_wit_2 :=
forall (weights_l: (@list Z)) (values_l: (@list Z)) (weights: Z) (values: Z) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j = 0)) (PreH2 : (i <> 0)) (PreH3 : (0 <= ((i * width ) + j ))) (PreH4 : (((i * width ) + j ) < ((n + 1 ) * (capacity + 1 ) ))) (PreH5 : (j <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (width <= INT_MAX)) (PreH8 : (capacity <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (j >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (width >= INT_MIN)) (PreH13 : (capacity >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (j <= capacity)) (PreH16 : (width = (capacity + 1 ))) (PreH17 : (0 <= n)) (PreH18 : (n <= 300)) (PreH19 : (0 <= capacity)) (PreH20 : (capacity <= 300)) (PreH21 : (0 <= i)) (PreH22 : (i <= n)) (PreH23 : (0 <= j)) (PreH24 : (j <= (capacity + 1 ))) (PreH25 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH26 : ((@Forall Z) (Z.le (0)) values_l )) (PreH27 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH28 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH29 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH30 : (KnapsackRowProgress weights_l values_l capacity dp_l i j )),
  (IntArray.full weights n weights_l )
  **  (IntArray.full values n values_l )
  **  (IntArray.seg ( &( "dp" ) ) 0 ((i * width ) + j ) dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((i * width ) + j ) ((n + 1 ) * (capacity + 1 ) ) )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
|--
  “ (j = 0) ”
  &&  “ (i <> 0) ”
  &&  “ (0 <= ((i * width ) + j )) ”
  &&  “ (((i * width ) + j ) < ((n + 1 ) * (capacity + 1 ) )) ”
  &&  “ (j <= INT_MAX) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (width <= INT_MAX) ”
  &&  “ (capacity <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (j >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (width >= INT_MIN) ”
  &&  “ (capacity >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (j <= capacity) ”
  &&  “ (width = (capacity + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 300) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 300) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (capacity + 1 )) ”
  &&  “ ((@Forall Z) (Z.le (1)) weights_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) values_l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) values_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) dp_l ) ”
  &&  “ ((@Forall Z) (Z.ge (4000000)) dp_l ) ”
  &&  “ (KnapsackRowProgress weights_l values_l capacity dp_l i j ) ”
  &&  (((( &( "dp" ) ) + (((i * width ) + j ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ( &( "dp" ) ) (((i * width ) + j ) + 1 ) ((n + 1 ) * (capacity + 1 ) ) )
  **  (IntArray.full weights n weights_l )
  **  (IntArray.full values n values_l )
  **  (IntArray.seg ( &( "dp" ) ) 0 ((i * width ) + j ) dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
.

Definition zeroOneKnapsack_partial_solve_wit_3 :=
forall (weights_l: (@list Z)) (values_l: (@list Z)) (weights: Z) (values: Z) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <> 0)) (PreH2 : (i <> 0)) (PreH3 : (0 <= ((i * width ) + j ))) (PreH4 : (((i * width ) + j ) < ((n + 1 ) * (capacity + 1 ) ))) (PreH5 : (j <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (width <= INT_MAX)) (PreH8 : (capacity <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (j >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (width >= INT_MIN)) (PreH13 : (capacity >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (j <= capacity)) (PreH16 : (width = (capacity + 1 ))) (PreH17 : (0 <= n)) (PreH18 : (n <= 300)) (PreH19 : (0 <= capacity)) (PreH20 : (capacity <= 300)) (PreH21 : (0 <= i)) (PreH22 : (i <= n)) (PreH23 : (0 <= j)) (PreH24 : (j <= (capacity + 1 ))) (PreH25 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH26 : ((@Forall Z) (Z.le (0)) values_l )) (PreH27 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH28 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH29 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH30 : (KnapsackRowProgress weights_l values_l capacity dp_l i j )),
  (IntArray.full weights n weights_l )
  **  (IntArray.full values n values_l )
  **  (IntArray.seg ( &( "dp" ) ) 0 ((i * width ) + j ) dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((i * width ) + j ) ((n + 1 ) * (capacity + 1 ) ) )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
|--
  “ (j <> 0) ”
  &&  “ (i <> 0) ”
  &&  “ (0 <= ((i * width ) + j )) ”
  &&  “ (((i * width ) + j ) < ((n + 1 ) * (capacity + 1 ) )) ”
  &&  “ (j <= INT_MAX) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (width <= INT_MAX) ”
  &&  “ (capacity <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (j >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (width >= INT_MIN) ”
  &&  “ (capacity >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (j <= capacity) ”
  &&  “ (width = (capacity + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 300) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 300) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (capacity + 1 )) ”
  &&  “ ((@Forall Z) (Z.le (1)) weights_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) values_l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) values_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) dp_l ) ”
  &&  “ ((@Forall Z) (Z.ge (4000000)) dp_l ) ”
  &&  “ (KnapsackRowProgress weights_l values_l capacity dp_l i j ) ”
  &&  (((weights + ((i - 1 ) * sizeof(INT)))) # Int  |-> (Znth (i - 1 ) weights_l 0))
  **  (IntArray.missing_i weights (i - 1 ) 0 n weights_l )
  **  (IntArray.full values n values_l )
  **  (IntArray.seg ( &( "dp" ) ) 0 ((i * width ) + j ) dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((i * width ) + j ) ((n + 1 ) * (capacity + 1 ) ) )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
.

Definition zeroOneKnapsack_partial_solve_wit_4 :=
forall (weights_l: (@list Z)) (values_l: (@list Z)) (weights: Z) (values: Z) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <> 0)) (PreH2 : (i <> 0)) (PreH3 : (0 <= ((i * width ) + j ))) (PreH4 : (((i * width ) + j ) < ((n + 1 ) * (capacity + 1 ) ))) (PreH5 : (j <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (width <= INT_MAX)) (PreH8 : (capacity <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (j >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (width >= INT_MIN)) (PreH13 : (capacity >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (j <= capacity)) (PreH16 : (width = (capacity + 1 ))) (PreH17 : (0 <= n)) (PreH18 : (n <= 300)) (PreH19 : (0 <= capacity)) (PreH20 : (capacity <= 300)) (PreH21 : (0 <= i)) (PreH22 : (i <= n)) (PreH23 : (0 <= j)) (PreH24 : (j <= (capacity + 1 ))) (PreH25 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH26 : ((@Forall Z) (Z.le (0)) values_l )) (PreH27 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH28 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH29 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH30 : (KnapsackRowProgress weights_l values_l capacity dp_l i j )),
  (IntArray.full weights n weights_l )
  **  (IntArray.full values n values_l )
  **  (IntArray.seg ( &( "dp" ) ) 0 ((i * width ) + j ) dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((i * width ) + j ) ((n + 1 ) * (capacity + 1 ) ) )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
|--
  “ (j <> 0) ”
  &&  “ (i <> 0) ”
  &&  “ (0 <= ((i * width ) + j )) ”
  &&  “ (((i * width ) + j ) < ((n + 1 ) * (capacity + 1 ) )) ”
  &&  “ (j <= INT_MAX) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (width <= INT_MAX) ”
  &&  “ (capacity <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (j >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (width >= INT_MIN) ”
  &&  “ (capacity >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (j <= capacity) ”
  &&  “ (width = (capacity + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 300) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 300) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (capacity + 1 )) ”
  &&  “ ((@Forall Z) (Z.le (1)) weights_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) values_l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) values_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) dp_l ) ”
  &&  “ ((@Forall Z) (Z.ge (4000000)) dp_l ) ”
  &&  “ (KnapsackRowProgress weights_l values_l capacity dp_l i j ) ”
  &&  (((values + ((i - 1 ) * sizeof(INT)))) # Int  |-> (Znth (i - 1 ) values_l 0))
  **  (IntArray.missing_i values (i - 1 ) 0 n values_l )
  **  (IntArray.full weights n weights_l )
  **  (IntArray.seg ( &( "dp" ) ) 0 ((i * width ) + j ) dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((i * width ) + j ) ((n + 1 ) * (capacity + 1 ) ) )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
.

Definition zeroOneKnapsack_partial_solve_wit_5 :=
forall (weights_l: (@list Z)) (values_l: (@list Z)) (weights: Z) (values: Z) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (0 <= (((i - 1 ) * width ) + j ))) (PreH2 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH3 : (((i * width ) + j ) <= INT_MAX)) (PreH4 : ((i - 1 ) <= INT_MAX)) (PreH5 : ((Znth (i - 1 ) weights_l 0) <= INT_MAX)) (PreH6 : ((Znth (i - 1 ) values_l 0) <= INT_MAX)) (PreH7 : (((i * width ) + j ) >= INT_MIN)) (PreH8 : ((i - 1 ) >= INT_MIN)) (PreH9 : ((Znth (i - 1 ) weights_l 0) >= INT_MIN)) (PreH10 : ((Znth (i - 1 ) values_l 0) >= INT_MIN)) (PreH11 : (j <> 0)) (PreH12 : (i <> 0)) (PreH13 : (0 <= ((i * width ) + j ))) (PreH14 : (((i * width ) + j ) < ((n + 1 ) * (capacity + 1 ) ))) (PreH15 : (j <= INT_MAX)) (PreH16 : (i <= INT_MAX)) (PreH17 : (width <= INT_MAX)) (PreH18 : (capacity <= INT_MAX)) (PreH19 : (n <= INT_MAX)) (PreH20 : (j >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (width >= INT_MIN)) (PreH23 : (capacity >= INT_MIN)) (PreH24 : (n >= INT_MIN)) (PreH25 : (j <= capacity)) (PreH26 : (width = (capacity + 1 ))) (PreH27 : (0 <= n)) (PreH28 : (n <= 300)) (PreH29 : (0 <= capacity)) (PreH30 : (capacity <= 300)) (PreH31 : (0 <= i)) (PreH32 : (i <= n)) (PreH33 : (0 <= j)) (PreH34 : (j <= (capacity + 1 ))) (PreH35 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH36 : ((@Forall Z) (Z.le (0)) values_l )) (PreH37 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH38 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH39 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH40 : (KnapsackRowProgress weights_l values_l capacity dp_l i j )),
  (IntArray.full values n values_l )
  **  (IntArray.full weights n weights_l )
  **  (IntArray.seg ( &( "dp" ) ) 0 ((i * width ) + j ) dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((i * width ) + j ) ((n + 1 ) * (capacity + 1 ) ) )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
|--
  “ (0 <= (((i - 1 ) * width ) + j )) ”
  &&  “ ((((i - 1 ) * width ) + j ) < ((i * width ) + j )) ”
  &&  “ (((i * width ) + j ) <= INT_MAX) ”
  &&  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((Znth (i - 1 ) weights_l 0) <= INT_MAX) ”
  &&  “ ((Znth (i - 1 ) values_l 0) <= INT_MAX) ”
  &&  “ (((i * width ) + j ) >= INT_MIN) ”
  &&  “ ((i - 1 ) >= INT_MIN) ”
  &&  “ ((Znth (i - 1 ) weights_l 0) >= INT_MIN) ”
  &&  “ ((Znth (i - 1 ) values_l 0) >= INT_MIN) ”
  &&  “ (j <> 0) ”
  &&  “ (i <> 0) ”
  &&  “ (0 <= ((i * width ) + j )) ”
  &&  “ (((i * width ) + j ) < ((n + 1 ) * (capacity + 1 ) )) ”
  &&  “ (j <= INT_MAX) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (width <= INT_MAX) ”
  &&  “ (capacity <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (j >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (width >= INT_MIN) ”
  &&  “ (capacity >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (j <= capacity) ”
  &&  “ (width = (capacity + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 300) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 300) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (capacity + 1 )) ”
  &&  “ ((@Forall Z) (Z.le (1)) weights_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) values_l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) values_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) dp_l ) ”
  &&  “ ((@Forall Z) (Z.ge (4000000)) dp_l ) ”
  &&  “ (KnapsackRowProgress weights_l values_l capacity dp_l i j ) ”
  &&  (((( &( "dp" ) ) + ((((i - 1 ) * width ) + j ) * sizeof(INT)))) # Int  |-> (Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0))
  **  (IntArray.missing_i ( &( "dp" ) ) (((i - 1 ) * width ) + j ) 0 ((i * width ) + j ) dp_l )
  **  (IntArray.full values n values_l )
  **  (IntArray.full weights n weights_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((i * width ) + j ) ((n + 1 ) * (capacity + 1 ) ) )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
.

Definition zeroOneKnapsack_partial_solve_wit_6 :=
forall (weights_l: (@list Z)) (values_l: (@list Z)) (weights: Z) (values: Z) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (0 <= (((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ))) (PreH2 : ((((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ) < ((i * width ) + j ))) (PreH3 : ((Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0) <= INT_MAX)) (PreH4 : ((Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0) >= INT_MIN)) (PreH5 : ((Znth (i - 1 ) weights_l 0) <= j)) (PreH6 : (0 <= (((i - 1 ) * width ) + j ))) (PreH7 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH8 : (((i * width ) + j ) <= INT_MAX)) (PreH9 : ((i - 1 ) <= INT_MAX)) (PreH10 : ((Znth (i - 1 ) weights_l 0) <= INT_MAX)) (PreH11 : ((Znth (i - 1 ) values_l 0) <= INT_MAX)) (PreH12 : (((i * width ) + j ) >= INT_MIN)) (PreH13 : ((i - 1 ) >= INT_MIN)) (PreH14 : ((Znth (i - 1 ) weights_l 0) >= INT_MIN)) (PreH15 : ((Znth (i - 1 ) values_l 0) >= INT_MIN)) (PreH16 : (j <> 0)) (PreH17 : (i <> 0)) (PreH18 : (0 <= ((i * width ) + j ))) (PreH19 : (((i * width ) + j ) < ((n + 1 ) * (capacity + 1 ) ))) (PreH20 : (j <= INT_MAX)) (PreH21 : (i <= INT_MAX)) (PreH22 : (width <= INT_MAX)) (PreH23 : (capacity <= INT_MAX)) (PreH24 : (n <= INT_MAX)) (PreH25 : (j >= INT_MIN)) (PreH26 : (i >= INT_MIN)) (PreH27 : (width >= INT_MIN)) (PreH28 : (capacity >= INT_MIN)) (PreH29 : (n >= INT_MIN)) (PreH30 : (j <= capacity)) (PreH31 : (width = (capacity + 1 ))) (PreH32 : (0 <= n)) (PreH33 : (n <= 300)) (PreH34 : (0 <= capacity)) (PreH35 : (capacity <= 300)) (PreH36 : (0 <= i)) (PreH37 : (i <= n)) (PreH38 : (0 <= j)) (PreH39 : (j <= (capacity + 1 ))) (PreH40 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH41 : ((@Forall Z) (Z.le (0)) values_l )) (PreH42 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH43 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH44 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH45 : (KnapsackRowProgress weights_l values_l capacity dp_l i j )),
  (IntArray.seg ( &( "dp" ) ) 0 ((i * width ) + j ) dp_l )
  **  (IntArray.full values n values_l )
  **  (IntArray.full weights n weights_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((i * width ) + j ) ((n + 1 ) * (capacity + 1 ) ) )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
|--
  “ (0 <= (((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) )) ”
  &&  “ ((((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ) < ((i * width ) + j )) ”
  &&  “ ((Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0) <= INT_MAX) ”
  &&  “ ((Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0) >= INT_MIN) ”
  &&  “ ((Znth (i - 1 ) weights_l 0) <= j) ”
  &&  “ (0 <= (((i - 1 ) * width ) + j )) ”
  &&  “ ((((i - 1 ) * width ) + j ) < ((i * width ) + j )) ”
  &&  “ (((i * width ) + j ) <= INT_MAX) ”
  &&  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((Znth (i - 1 ) weights_l 0) <= INT_MAX) ”
  &&  “ ((Znth (i - 1 ) values_l 0) <= INT_MAX) ”
  &&  “ (((i * width ) + j ) >= INT_MIN) ”
  &&  “ ((i - 1 ) >= INT_MIN) ”
  &&  “ ((Znth (i - 1 ) weights_l 0) >= INT_MIN) ”
  &&  “ ((Znth (i - 1 ) values_l 0) >= INT_MIN) ”
  &&  “ (j <> 0) ”
  &&  “ (i <> 0) ”
  &&  “ (0 <= ((i * width ) + j )) ”
  &&  “ (((i * width ) + j ) < ((n + 1 ) * (capacity + 1 ) )) ”
  &&  “ (j <= INT_MAX) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (width <= INT_MAX) ”
  &&  “ (capacity <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (j >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (width >= INT_MIN) ”
  &&  “ (capacity >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (j <= capacity) ”
  &&  “ (width = (capacity + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 300) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 300) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (capacity + 1 )) ”
  &&  “ ((@Forall Z) (Z.le (1)) weights_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) values_l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) values_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) dp_l ) ”
  &&  “ ((@Forall Z) (Z.ge (4000000)) dp_l ) ”
  &&  “ (KnapsackRowProgress weights_l values_l capacity dp_l i j ) ”
  &&  (((( &( "dp" ) ) + ((((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ) * sizeof(INT)))) # Int  |-> (Znth ((((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ) - 0 ) dp_l 0))
  **  (IntArray.missing_i ( &( "dp" ) ) (((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ) 0 ((i * width ) + j ) dp_l )
  **  (IntArray.full values n values_l )
  **  (IntArray.full weights n weights_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((i * width ) + j ) ((n + 1 ) * (capacity + 1 ) ) )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
.

Definition zeroOneKnapsack_partial_solve_wit_7 :=
forall (weights_l: (@list Z)) (values_l: (@list Z)) (weights: Z) (values: Z) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (((Znth ((((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ) - 0 ) dp_l 0) + (Znth (i - 1 ) values_l 0) ) > (Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0))) (PreH2 : (0 <= (((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ))) (PreH3 : ((((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ) < ((i * width ) + j ))) (PreH4 : ((Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0) <= INT_MAX)) (PreH5 : ((Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0) >= INT_MIN)) (PreH6 : ((Znth (i - 1 ) weights_l 0) <= j)) (PreH7 : (0 <= (((i - 1 ) * width ) + j ))) (PreH8 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH9 : (((i * width ) + j ) <= INT_MAX)) (PreH10 : ((i - 1 ) <= INT_MAX)) (PreH11 : ((Znth (i - 1 ) weights_l 0) <= INT_MAX)) (PreH12 : ((Znth (i - 1 ) values_l 0) <= INT_MAX)) (PreH13 : (((i * width ) + j ) >= INT_MIN)) (PreH14 : ((i - 1 ) >= INT_MIN)) (PreH15 : ((Znth (i - 1 ) weights_l 0) >= INT_MIN)) (PreH16 : ((Znth (i - 1 ) values_l 0) >= INT_MIN)) (PreH17 : (j <> 0)) (PreH18 : (i <> 0)) (PreH19 : (0 <= ((i * width ) + j ))) (PreH20 : (((i * width ) + j ) < ((n + 1 ) * (capacity + 1 ) ))) (PreH21 : (j <= INT_MAX)) (PreH22 : (i <= INT_MAX)) (PreH23 : (width <= INT_MAX)) (PreH24 : (capacity <= INT_MAX)) (PreH25 : (n <= INT_MAX)) (PreH26 : (j >= INT_MIN)) (PreH27 : (i >= INT_MIN)) (PreH28 : (width >= INT_MIN)) (PreH29 : (capacity >= INT_MIN)) (PreH30 : (n >= INT_MIN)) (PreH31 : (j <= capacity)) (PreH32 : (width = (capacity + 1 ))) (PreH33 : (0 <= n)) (PreH34 : (n <= 300)) (PreH35 : (0 <= capacity)) (PreH36 : (capacity <= 300)) (PreH37 : (0 <= i)) (PreH38 : (i <= n)) (PreH39 : (0 <= j)) (PreH40 : (j <= (capacity + 1 ))) (PreH41 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH42 : ((@Forall Z) (Z.le (0)) values_l )) (PreH43 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH44 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH45 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH46 : (KnapsackRowProgress weights_l values_l capacity dp_l i j )),
  (IntArray.seg ( &( "dp" ) ) 0 ((i * width ) + j ) dp_l )
  **  (IntArray.full values n values_l )
  **  (IntArray.full weights n weights_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((i * width ) + j ) ((n + 1 ) * (capacity + 1 ) ) )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
|--
  “ (((Znth ((((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ) - 0 ) dp_l 0) + (Znth (i - 1 ) values_l 0) ) > (Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0)) ”
  &&  “ (0 <= (((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) )) ”
  &&  “ ((((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ) < ((i * width ) + j )) ”
  &&  “ ((Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0) <= INT_MAX) ”
  &&  “ ((Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0) >= INT_MIN) ”
  &&  “ ((Znth (i - 1 ) weights_l 0) <= j) ”
  &&  “ (0 <= (((i - 1 ) * width ) + j )) ”
  &&  “ ((((i - 1 ) * width ) + j ) < ((i * width ) + j )) ”
  &&  “ (((i * width ) + j ) <= INT_MAX) ”
  &&  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((Znth (i - 1 ) weights_l 0) <= INT_MAX) ”
  &&  “ ((Znth (i - 1 ) values_l 0) <= INT_MAX) ”
  &&  “ (((i * width ) + j ) >= INT_MIN) ”
  &&  “ ((i - 1 ) >= INT_MIN) ”
  &&  “ ((Znth (i - 1 ) weights_l 0) >= INT_MIN) ”
  &&  “ ((Znth (i - 1 ) values_l 0) >= INT_MIN) ”
  &&  “ (j <> 0) ”
  &&  “ (i <> 0) ”
  &&  “ (0 <= ((i * width ) + j )) ”
  &&  “ (((i * width ) + j ) < ((n + 1 ) * (capacity + 1 ) )) ”
  &&  “ (j <= INT_MAX) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (width <= INT_MAX) ”
  &&  “ (capacity <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (j >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (width >= INT_MIN) ”
  &&  “ (capacity >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (j <= capacity) ”
  &&  “ (width = (capacity + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 300) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 300) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (capacity + 1 )) ”
  &&  “ ((@Forall Z) (Z.le (1)) weights_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) values_l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) values_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) dp_l ) ”
  &&  “ ((@Forall Z) (Z.ge (4000000)) dp_l ) ”
  &&  “ (KnapsackRowProgress weights_l values_l capacity dp_l i j ) ”
  &&  (((( &( "dp" ) ) + (((i * width ) + j ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ( &( "dp" ) ) (((i * width ) + j ) + 1 ) ((n + 1 ) * (capacity + 1 ) ) )
  **  (IntArray.seg ( &( "dp" ) ) 0 ((i * width ) + j ) dp_l )
  **  (IntArray.full values n values_l )
  **  (IntArray.full weights n weights_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
.

Definition zeroOneKnapsack_partial_solve_wit_8 :=
forall (weights_l: (@list Z)) (values_l: (@list Z)) (weights: Z) (values: Z) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (((Znth ((((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ) - 0 ) dp_l 0) + (Znth (i - 1 ) values_l 0) ) <= (Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0))) (PreH2 : (0 <= (((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ))) (PreH3 : ((((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ) < ((i * width ) + j ))) (PreH4 : ((Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0) <= INT_MAX)) (PreH5 : ((Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0) >= INT_MIN)) (PreH6 : ((Znth (i - 1 ) weights_l 0) <= j)) (PreH7 : (0 <= (((i - 1 ) * width ) + j ))) (PreH8 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH9 : (((i * width ) + j ) <= INT_MAX)) (PreH10 : ((i - 1 ) <= INT_MAX)) (PreH11 : ((Znth (i - 1 ) weights_l 0) <= INT_MAX)) (PreH12 : ((Znth (i - 1 ) values_l 0) <= INT_MAX)) (PreH13 : (((i * width ) + j ) >= INT_MIN)) (PreH14 : ((i - 1 ) >= INT_MIN)) (PreH15 : ((Znth (i - 1 ) weights_l 0) >= INT_MIN)) (PreH16 : ((Znth (i - 1 ) values_l 0) >= INT_MIN)) (PreH17 : (j <> 0)) (PreH18 : (i <> 0)) (PreH19 : (0 <= ((i * width ) + j ))) (PreH20 : (((i * width ) + j ) < ((n + 1 ) * (capacity + 1 ) ))) (PreH21 : (j <= INT_MAX)) (PreH22 : (i <= INT_MAX)) (PreH23 : (width <= INT_MAX)) (PreH24 : (capacity <= INT_MAX)) (PreH25 : (n <= INT_MAX)) (PreH26 : (j >= INT_MIN)) (PreH27 : (i >= INT_MIN)) (PreH28 : (width >= INT_MIN)) (PreH29 : (capacity >= INT_MIN)) (PreH30 : (n >= INT_MIN)) (PreH31 : (j <= capacity)) (PreH32 : (width = (capacity + 1 ))) (PreH33 : (0 <= n)) (PreH34 : (n <= 300)) (PreH35 : (0 <= capacity)) (PreH36 : (capacity <= 300)) (PreH37 : (0 <= i)) (PreH38 : (i <= n)) (PreH39 : (0 <= j)) (PreH40 : (j <= (capacity + 1 ))) (PreH41 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH42 : ((@Forall Z) (Z.le (0)) values_l )) (PreH43 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH44 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH45 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH46 : (KnapsackRowProgress weights_l values_l capacity dp_l i j )),
  (IntArray.seg ( &( "dp" ) ) 0 ((i * width ) + j ) dp_l )
  **  (IntArray.full values n values_l )
  **  (IntArray.full weights n weights_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((i * width ) + j ) ((n + 1 ) * (capacity + 1 ) ) )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
|--
  “ (((Znth ((((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ) - 0 ) dp_l 0) + (Znth (i - 1 ) values_l 0) ) <= (Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0)) ”
  &&  “ (0 <= (((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) )) ”
  &&  “ ((((i - 1 ) * width ) + (j - (Znth (i - 1 ) weights_l 0) ) ) < ((i * width ) + j )) ”
  &&  “ ((Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0) <= INT_MAX) ”
  &&  “ ((Znth ((((i - 1 ) * width ) + j ) - 0 ) dp_l 0) >= INT_MIN) ”
  &&  “ ((Znth (i - 1 ) weights_l 0) <= j) ”
  &&  “ (0 <= (((i - 1 ) * width ) + j )) ”
  &&  “ ((((i - 1 ) * width ) + j ) < ((i * width ) + j )) ”
  &&  “ (((i * width ) + j ) <= INT_MAX) ”
  &&  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((Znth (i - 1 ) weights_l 0) <= INT_MAX) ”
  &&  “ ((Znth (i - 1 ) values_l 0) <= INT_MAX) ”
  &&  “ (((i * width ) + j ) >= INT_MIN) ”
  &&  “ ((i - 1 ) >= INT_MIN) ”
  &&  “ ((Znth (i - 1 ) weights_l 0) >= INT_MIN) ”
  &&  “ ((Znth (i - 1 ) values_l 0) >= INT_MIN) ”
  &&  “ (j <> 0) ”
  &&  “ (i <> 0) ”
  &&  “ (0 <= ((i * width ) + j )) ”
  &&  “ (((i * width ) + j ) < ((n + 1 ) * (capacity + 1 ) )) ”
  &&  “ (j <= INT_MAX) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (width <= INT_MAX) ”
  &&  “ (capacity <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (j >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (width >= INT_MIN) ”
  &&  “ (capacity >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (j <= capacity) ”
  &&  “ (width = (capacity + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 300) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 300) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (capacity + 1 )) ”
  &&  “ ((@Forall Z) (Z.le (1)) weights_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) values_l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) values_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) dp_l ) ”
  &&  “ ((@Forall Z) (Z.ge (4000000)) dp_l ) ”
  &&  “ (KnapsackRowProgress weights_l values_l capacity dp_l i j ) ”
  &&  (((( &( "dp" ) ) + (((i * width ) + j ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ( &( "dp" ) ) (((i * width ) + j ) + 1 ) ((n + 1 ) * (capacity + 1 ) ) )
  **  (IntArray.seg ( &( "dp" ) ) 0 ((i * width ) + j ) dp_l )
  **  (IntArray.full values n values_l )
  **  (IntArray.full weights n weights_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
.

Definition zeroOneKnapsack_partial_solve_wit_9 :=
forall (weights_l: (@list Z)) (values_l: (@list Z)) (weights: Z) (values: Z) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : ((Znth (i - 1 ) weights_l 0) > j)) (PreH2 : (0 <= (((i - 1 ) * width ) + j ))) (PreH3 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH4 : (((i * width ) + j ) <= INT_MAX)) (PreH5 : ((i - 1 ) <= INT_MAX)) (PreH6 : ((Znth (i - 1 ) weights_l 0) <= INT_MAX)) (PreH7 : ((Znth (i - 1 ) values_l 0) <= INT_MAX)) (PreH8 : (((i * width ) + j ) >= INT_MIN)) (PreH9 : ((i - 1 ) >= INT_MIN)) (PreH10 : ((Znth (i - 1 ) weights_l 0) >= INT_MIN)) (PreH11 : ((Znth (i - 1 ) values_l 0) >= INT_MIN)) (PreH12 : (j <> 0)) (PreH13 : (i <> 0)) (PreH14 : (0 <= ((i * width ) + j ))) (PreH15 : (((i * width ) + j ) < ((n + 1 ) * (capacity + 1 ) ))) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (width <= INT_MAX)) (PreH19 : (capacity <= INT_MAX)) (PreH20 : (n <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (width >= INT_MIN)) (PreH24 : (capacity >= INT_MIN)) (PreH25 : (n >= INT_MIN)) (PreH26 : (j <= capacity)) (PreH27 : (width = (capacity + 1 ))) (PreH28 : (0 <= n)) (PreH29 : (n <= 300)) (PreH30 : (0 <= capacity)) (PreH31 : (capacity <= 300)) (PreH32 : (0 <= i)) (PreH33 : (i <= n)) (PreH34 : (0 <= j)) (PreH35 : (j <= (capacity + 1 ))) (PreH36 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH37 : ((@Forall Z) (Z.le (0)) values_l )) (PreH38 : ((@Forall Z) (Z.ge (10000)) values_l )) (PreH39 : ((@Forall Z) (Z.le (0)) dp_l )) (PreH40 : ((@Forall Z) (Z.ge (4000000)) dp_l )) (PreH41 : (KnapsackRowProgress weights_l values_l capacity dp_l i j )),
  (IntArray.seg ( &( "dp" ) ) 0 ((i * width ) + j ) dp_l )
  **  (IntArray.full values n values_l )
  **  (IntArray.full weights n weights_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((i * width ) + j ) ((n + 1 ) * (capacity + 1 ) ) )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
|--
  “ ((Znth (i - 1 ) weights_l 0) > j) ”
  &&  “ (0 <= (((i - 1 ) * width ) + j )) ”
  &&  “ ((((i - 1 ) * width ) + j ) < ((i * width ) + j )) ”
  &&  “ (((i * width ) + j ) <= INT_MAX) ”
  &&  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((Znth (i - 1 ) weights_l 0) <= INT_MAX) ”
  &&  “ ((Znth (i - 1 ) values_l 0) <= INT_MAX) ”
  &&  “ (((i * width ) + j ) >= INT_MIN) ”
  &&  “ ((i - 1 ) >= INT_MIN) ”
  &&  “ ((Znth (i - 1 ) weights_l 0) >= INT_MIN) ”
  &&  “ ((Znth (i - 1 ) values_l 0) >= INT_MIN) ”
  &&  “ (j <> 0) ”
  &&  “ (i <> 0) ”
  &&  “ (0 <= ((i * width ) + j )) ”
  &&  “ (((i * width ) + j ) < ((n + 1 ) * (capacity + 1 ) )) ”
  &&  “ (j <= INT_MAX) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (width <= INT_MAX) ”
  &&  “ (capacity <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (j >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (width >= INT_MIN) ”
  &&  “ (capacity >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (j <= capacity) ”
  &&  “ (width = (capacity + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 300) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 300) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (capacity + 1 )) ”
  &&  “ ((@Forall Z) (Z.le (1)) weights_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) values_l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) values_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) dp_l ) ”
  &&  “ ((@Forall Z) (Z.ge (4000000)) dp_l ) ”
  &&  “ (KnapsackRowProgress weights_l values_l capacity dp_l i j ) ”
  &&  (((( &( "dp" ) ) + (((i * width ) + j ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ( &( "dp" ) ) (((i * width ) + j ) + 1 ) ((n + 1 ) * (capacity + 1 ) ) )
  **  (IntArray.seg ( &( "dp" ) ) 0 ((i * width ) + j ) dp_l )
  **  (IntArray.full values n values_l )
  **  (IntArray.full weights n weights_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
.

Definition zeroOneKnapsack_partial_solve_wit_10 :=
forall (weights_l: (@list Z)) (values_l: (@list Z)) (weights: Z) (values: Z) (n: Z) (capacity: Z) (dp_l: (@list Z)) (width: Z)  (PreH1 : (width = (capacity + 1 ))) (PreH2 : (0 <= n)) (PreH3 : (n <= 300)) (PreH4 : (0 <= capacity)) (PreH5 : (capacity <= 300)) (PreH6 : (KnapsackMaxValue weights_l values_l n capacity (Znth ((n * width ) + capacity ) dp_l 0) )) (PreH7 : (0 <= ((n * width ) + capacity ))) (PreH8 : (((n * width ) + capacity ) < ((n + 1 ) * (capacity + 1 ) ))),
  (IntArray.full weights n weights_l )
  **  (IntArray.full values n values_l )
  **  (IntArray.full ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
|--
  “ (width = (capacity + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 300) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 300) ”
  &&  “ (KnapsackMaxValue weights_l values_l n capacity (Znth ((n * width ) + capacity ) dp_l 0) ) ”
  &&  “ (0 <= ((n * width ) + capacity )) ”
  &&  “ (((n * width ) + capacity ) < ((n + 1 ) * (capacity + 1 ) )) ”
  &&  (((( &( "dp" ) ) + (((n * width ) + capacity ) * sizeof(INT)))) # Int  |-> (Znth ((n * width ) + capacity ) dp_l 0))
  **  (IntArray.missing_i ( &( "dp" ) ) ((n * width ) + capacity ) 0 ((n + 1 ) * (capacity + 1 ) ) dp_l )
  **  (IntArray.full weights n weights_l )
  **  (IntArray.full values n values_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) ((n + 1 ) * (capacity + 1 ) ) 90601 )
.

Module Type VC_Correct.


Axiom proof_of_zeroOneKnapsack_safety_wit_1 : zeroOneKnapsack_safety_wit_1.
Axiom proof_of_zeroOneKnapsack_safety_wit_2 : zeroOneKnapsack_safety_wit_2.
Axiom proof_of_zeroOneKnapsack_safety_wit_3 : zeroOneKnapsack_safety_wit_3.
Axiom proof_of_zeroOneKnapsack_safety_wit_4 : zeroOneKnapsack_safety_wit_4.
Axiom proof_of_zeroOneKnapsack_safety_wit_5 : zeroOneKnapsack_safety_wit_5.
Axiom proof_of_zeroOneKnapsack_safety_wit_6 : zeroOneKnapsack_safety_wit_6.
Axiom proof_of_zeroOneKnapsack_safety_wit_7 : zeroOneKnapsack_safety_wit_7.
Axiom proof_of_zeroOneKnapsack_safety_wit_8 : zeroOneKnapsack_safety_wit_8.
Axiom proof_of_zeroOneKnapsack_safety_wit_9 : zeroOneKnapsack_safety_wit_9.
Axiom proof_of_zeroOneKnapsack_safety_wit_10 : zeroOneKnapsack_safety_wit_10.
Axiom proof_of_zeroOneKnapsack_safety_wit_11 : zeroOneKnapsack_safety_wit_11.
Axiom proof_of_zeroOneKnapsack_safety_wit_12 : zeroOneKnapsack_safety_wit_12.
Axiom proof_of_zeroOneKnapsack_safety_wit_13 : zeroOneKnapsack_safety_wit_13.
Axiom proof_of_zeroOneKnapsack_safety_wit_14 : zeroOneKnapsack_safety_wit_14.
Axiom proof_of_zeroOneKnapsack_safety_wit_15 : zeroOneKnapsack_safety_wit_15.
Axiom proof_of_zeroOneKnapsack_safety_wit_16 : zeroOneKnapsack_safety_wit_16.
Axiom proof_of_zeroOneKnapsack_safety_wit_17 : zeroOneKnapsack_safety_wit_17.
Axiom proof_of_zeroOneKnapsack_safety_wit_18 : zeroOneKnapsack_safety_wit_18.
Axiom proof_of_zeroOneKnapsack_safety_wit_19 : zeroOneKnapsack_safety_wit_19.
Axiom proof_of_zeroOneKnapsack_safety_wit_20 : zeroOneKnapsack_safety_wit_20.
Axiom proof_of_zeroOneKnapsack_safety_wit_21 : zeroOneKnapsack_safety_wit_21.
Axiom proof_of_zeroOneKnapsack_safety_wit_22 : zeroOneKnapsack_safety_wit_22.
Axiom proof_of_zeroOneKnapsack_safety_wit_23 : zeroOneKnapsack_safety_wit_23.
Axiom proof_of_zeroOneKnapsack_safety_wit_24 : zeroOneKnapsack_safety_wit_24.
Axiom proof_of_zeroOneKnapsack_safety_wit_25 : zeroOneKnapsack_safety_wit_25.
Axiom proof_of_zeroOneKnapsack_safety_wit_26 : zeroOneKnapsack_safety_wit_26.
Axiom proof_of_zeroOneKnapsack_safety_wit_27 : zeroOneKnapsack_safety_wit_27.
Axiom proof_of_zeroOneKnapsack_safety_wit_28 : zeroOneKnapsack_safety_wit_28.
Axiom proof_of_zeroOneKnapsack_safety_wit_29 : zeroOneKnapsack_safety_wit_29.
Axiom proof_of_zeroOneKnapsack_safety_wit_30 : zeroOneKnapsack_safety_wit_30.
Axiom proof_of_zeroOneKnapsack_safety_wit_31 : zeroOneKnapsack_safety_wit_31.
Axiom proof_of_zeroOneKnapsack_safety_wit_32 : zeroOneKnapsack_safety_wit_32.
Axiom proof_of_zeroOneKnapsack_safety_wit_33 : zeroOneKnapsack_safety_wit_33.
Axiom proof_of_zeroOneKnapsack_safety_wit_34 : zeroOneKnapsack_safety_wit_34.
Axiom proof_of_zeroOneKnapsack_safety_wit_35 : zeroOneKnapsack_safety_wit_35.
Axiom proof_of_zeroOneKnapsack_safety_wit_36 : zeroOneKnapsack_safety_wit_36.
Axiom proof_of_zeroOneKnapsack_entail_wit_1 : zeroOneKnapsack_entail_wit_1.
Axiom proof_of_zeroOneKnapsack_entail_wit_2 : zeroOneKnapsack_entail_wit_2.
Axiom proof_of_zeroOneKnapsack_entail_wit_3 : zeroOneKnapsack_entail_wit_3.
Axiom proof_of_zeroOneKnapsack_entail_wit_4 : zeroOneKnapsack_entail_wit_4.
Axiom proof_of_zeroOneKnapsack_entail_wit_5 : zeroOneKnapsack_entail_wit_5.
Axiom proof_of_zeroOneKnapsack_entail_wit_6_1 : zeroOneKnapsack_entail_wit_6_1.
Axiom proof_of_zeroOneKnapsack_entail_wit_6_2 : zeroOneKnapsack_entail_wit_6_2.
Axiom proof_of_zeroOneKnapsack_entail_wit_6_3 : zeroOneKnapsack_entail_wit_6_3.
Axiom proof_of_zeroOneKnapsack_entail_wit_6_4 : zeroOneKnapsack_entail_wit_6_4.
Axiom proof_of_zeroOneKnapsack_entail_wit_6_5 : zeroOneKnapsack_entail_wit_6_5.
Axiom proof_of_zeroOneKnapsack_entail_wit_7 : zeroOneKnapsack_entail_wit_7.
Axiom proof_of_zeroOneKnapsack_entail_wit_8 : zeroOneKnapsack_entail_wit_8.
Axiom proof_of_zeroOneKnapsack_entail_wit_9 : zeroOneKnapsack_entail_wit_9.
Axiom proof_of_zeroOneKnapsack_return_wit_1 : zeroOneKnapsack_return_wit_1.
Axiom proof_of_zeroOneKnapsack_partial_solve_wit_1 : zeroOneKnapsack_partial_solve_wit_1.
Axiom proof_of_zeroOneKnapsack_partial_solve_wit_2 : zeroOneKnapsack_partial_solve_wit_2.
Axiom proof_of_zeroOneKnapsack_partial_solve_wit_3 : zeroOneKnapsack_partial_solve_wit_3.
Axiom proof_of_zeroOneKnapsack_partial_solve_wit_4 : zeroOneKnapsack_partial_solve_wit_4.
Axiom proof_of_zeroOneKnapsack_partial_solve_wit_5 : zeroOneKnapsack_partial_solve_wit_5.
Axiom proof_of_zeroOneKnapsack_partial_solve_wit_6 : zeroOneKnapsack_partial_solve_wit_6.
Axiom proof_of_zeroOneKnapsack_partial_solve_wit_7 : zeroOneKnapsack_partial_solve_wit_7.
Axiom proof_of_zeroOneKnapsack_partial_solve_wit_8 : zeroOneKnapsack_partial_solve_wit_8.
Axiom proof_of_zeroOneKnapsack_partial_solve_wit_9 : zeroOneKnapsack_partial_solve_wit_9.
Axiom proof_of_zeroOneKnapsack_partial_solve_wit_10 : zeroOneKnapsack_partial_solve_wit_10.

End VC_Correct.
