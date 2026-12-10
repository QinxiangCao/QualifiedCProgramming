From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.longest_common_sequence.longest_common_sequence_lib.
Local Open Scope sac.

Module Specs.
Module longest_common_sequence.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32; i32], i32)%ctype :=
  fun F =>
ALL (xs: (@list Z)),
ALL (ys: (@list Z)),
HoareFun ([ * i32;  * i32; i32], i32)%ctype
  (fun '((_ as x), ((_ as y), (_ as n))) =>
  (“ (0 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (xs)) = n) ”
  &&  “ (((@Zlength Z) (ys)) = n) ”
  &&  (IntArray.full x n xs )
  **  (IntArray.full y n ys )))
  (fun '((_ as x), ((_ as y), (_ as n))) retval =>
  (“ (LCSNLength xs ys retval ) ”
  &&  (IntArray.full x n xs )
  **  (IntArray.full y n ys )))
  F.
End longest_common_sequence.
End Specs.

Module FnPtrSpec.
Module longest_common_sequence.
Definition default : Assertion :=
  func_ptr_spec ( &( "longest_common_sequence" ) ) Specs.longest_common_sequence.default.
End longest_common_sequence.
End FnPtrSpec.

(*----- Function longest_common_sequence -----*)

Definition longest_common_sequence_safety_wit_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (((@Zlength Z) (xs)) = n)) (PreH4 : (((@Zlength Z) (ys)) = n)),
  ((( &( "left" ) )) # Int  |->_)
  **  ((( &( "above" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "stride" ) )) # Int  |->_)
  **  (IntArray.undef_full ( &( "table" ) ) 1002001 )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
|--
  “ ((n + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n + 1 )) ”
.

Definition longest_common_sequence_safety_wit_2 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (((@Zlength Z) (xs)) = n)) (PreH4 : (((@Zlength Z) (ys)) = n)),
  ((( &( "left" ) )) # Int  |->_)
  **  ((( &( "above" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "stride" ) )) # Int  |->_)
  **  (IntArray.undef_full ( &( "table" ) ) 1002001 )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition longest_common_sequence_safety_wit_3 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (((@Zlength Z) (xs)) = n)) (PreH4 : (((@Zlength Z) (ys)) = n)),
  ((( &( "left" ) )) # Int  |->_)
  **  ((( &( "above" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "stride" ) )) # Int  |-> (n + 1 ))
  **  (IntArray.undef_full ( &( "table" ) ) 1002001 )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition longest_common_sequence_safety_wit_4 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z)  (PreH1 : (0 <= (stride * i ))) (PreH2 : ((stride * i ) < ((n + 1 ) * (n + 1 ) ))) (PreH3 : (n <= INT_MAX)) (PreH4 : (n >= INT_MIN)) (PreH5 : (i <= n)) (PreH6 : (stride = (n + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (((@Zlength Z) (xs)) = n)) (PreH10 : (((@Zlength Z) (ys)) = n)) (PreH11 : (0 <= i)) (PreH12 : (i <= (n + 1 ))) (PreH13 : (0 <= (stride * i ))) (PreH14 : ((stride * i ) <= ((n + 1 ) * (n + 1 ) ))) (PreH15 : (LCSNColumnProgress mixed_table table_l n i )) (PreH16 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH17 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  ((( &( "stride" ) )) # Int  |-> stride)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) mixed_table )
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "above" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  “ ((stride * i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (stride * i )) ”
.

Definition longest_common_sequence_safety_wit_5 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z)  (PreH1 : (0 <= (stride * i ))) (PreH2 : ((stride * i ) < ((n + 1 ) * (n + 1 ) ))) (PreH3 : (n <= INT_MAX)) (PreH4 : (n >= INT_MIN)) (PreH5 : (i <= n)) (PreH6 : (stride = (n + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (((@Zlength Z) (xs)) = n)) (PreH10 : (((@Zlength Z) (ys)) = n)) (PreH11 : (0 <= i)) (PreH12 : (i <= (n + 1 ))) (PreH13 : (0 <= (stride * i ))) (PreH14 : ((stride * i ) <= ((n + 1 ) * (n + 1 ) ))) (PreH15 : (LCSNColumnProgress mixed_table table_l n i )) (PreH16 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH17 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  ((( &( "stride" ) )) # Int  |-> stride)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) mixed_table )
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "above" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition longest_common_sequence_safety_wit_6 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z)  (PreH1 : (0 <= (stride * i ))) (PreH2 : ((stride * i ) < ((n + 1 ) * (n + 1 ) ))) (PreH3 : (n <= INT_MAX)) (PreH4 : (n >= INT_MIN)) (PreH5 : (i <= n)) (PreH6 : (stride = (n + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (((@Zlength Z) (xs)) = n)) (PreH10 : (((@Zlength Z) (ys)) = n)) (PreH11 : (0 <= i)) (PreH12 : (i <= (n + 1 ))) (PreH13 : (0 <= (stride * i ))) (PreH14 : ((stride * i ) <= ((n + 1 ) * (n + 1 ) ))) (PreH15 : (LCSNColumnProgress mixed_table table_l n i )) (PreH16 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH17 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) ((@replace_Znth (@option Z)) ((stride * i )) (((@Some Z) (0))) (mixed_table)) )
  **  ((( &( "stride" ) )) # Int  |-> stride)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "above" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition longest_common_sequence_safety_wit_7 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z)  (PreH1 : (0 <= (stride * i ))) (PreH2 : ((stride * i ) < ((n + 1 ) * (n + 1 ) ))) (PreH3 : (n <= INT_MAX)) (PreH4 : (n >= INT_MIN)) (PreH5 : (i <= n)) (PreH6 : (stride = (n + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (((@Zlength Z) (xs)) = n)) (PreH10 : (((@Zlength Z) (ys)) = n)) (PreH11 : (0 <= i)) (PreH12 : (i <= (n + 1 ))) (PreH13 : (0 <= (stride * i ))) (PreH14 : ((stride * i ) <= ((n + 1 ) * (n + 1 ) ))) (PreH15 : (LCSNColumnProgress mixed_table table_l n i )) (PreH16 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH17 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) ((@replace_Znth (@option Z)) ((stride * i )) (((@Some Z) (0))) (mixed_table)) )
  **  ((( &( "stride" ) )) # Int  |-> stride)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "above" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition longest_common_sequence_safety_wit_8 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z)  (PreH1 : (i > n)) (PreH2 : (stride = (n + 1 ))) (PreH3 : (0 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (xs)) = n)) (PreH6 : (((@Zlength Z) (ys)) = n)) (PreH7 : (0 <= i)) (PreH8 : (i <= (n + 1 ))) (PreH9 : (0 <= (stride * i ))) (PreH10 : ((stride * i ) <= ((n + 1 ) * (n + 1 ) ))) (PreH11 : (LCSNColumnProgress mixed_table table_l n i )) (PreH12 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH13 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "stride" ) )) # Int  |-> stride)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) mixed_table )
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "above" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition longest_common_sequence_safety_wit_9 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (j: Z)  (PreH1 : (j <= n)) (PreH2 : (stride = (n + 1 ))) (PreH3 : (0 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (xs)) = n)) (PreH6 : (((@Zlength Z) (ys)) = n)) (PreH7 : (1 <= j)) (PreH8 : (j <= (n + 1 ))) (PreH9 : (LCSNBoundaryProgress mixed_table table_l n j )) (PreH10 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH11 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "stride" ) )) # Int  |-> stride)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) mixed_table )
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "above" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition longest_common_sequence_safety_wit_10 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (j: Z)  (PreH1 : (j <= n)) (PreH2 : (stride = (n + 1 ))) (PreH3 : (0 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (xs)) = n)) (PreH6 : (((@Zlength Z) (ys)) = n)) (PreH7 : (1 <= j)) (PreH8 : (j <= (n + 1 ))) (PreH9 : (LCSNBoundaryProgress mixed_table table_l n j )) (PreH10 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH11 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) ((@replace_Znth (@option Z)) (j) (((@Some Z) (0))) (mixed_table)) )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "stride" ) )) # Int  |-> stride)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "above" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition longest_common_sequence_safety_wit_11 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (j: Z)  (PreH1 : (j <= n)) (PreH2 : (stride = (n + 1 ))) (PreH3 : (0 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (xs)) = n)) (PreH6 : (((@Zlength Z) (ys)) = n)) (PreH7 : (1 <= j)) (PreH8 : (j <= (n + 1 ))) (PreH9 : (LCSNBoundaryProgress mixed_table table_l n j )) (PreH10 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH11 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) ((@replace_Znth (@option Z)) (j) (((@Some Z) (0))) (mixed_table)) )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "stride" ) )) # Int  |-> stride)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "above" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition longest_common_sequence_safety_wit_12 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (j: Z)  (PreH1 : (j > n)) (PreH2 : (stride = (n + 1 ))) (PreH3 : (0 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (xs)) = n)) (PreH6 : (((@Zlength Z) (ys)) = n)) (PreH7 : (1 <= j)) (PreH8 : (j <= (n + 1 ))) (PreH9 : (LCSNBoundaryProgress mixed_table table_l n j )) (PreH10 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH11 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "stride" ) )) # Int  |-> stride)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) mixed_table )
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "above" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition longest_common_sequence_safety_wit_13 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z)  (PreH1 : (i <= n)) (PreH2 : (stride = (n + 1 ))) (PreH3 : (0 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (xs)) = n)) (PreH6 : (((@Zlength Z) (ys)) = n)) (PreH7 : (1 <= i)) (PreH8 : (i <= (n + 1 ))) (PreH9 : (0 <= (stride * i ))) (PreH10 : ((stride * i ) <= ((n + 1 ) * (n + 1 ) ))) (PreH11 : (LCSNRowsProgress xs ys mixed_table table_l n i )) (PreH12 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH13 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "stride" ) )) # Int  |-> stride)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) mixed_table )
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "above" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition longest_common_sequence_safety_wit_14 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z) (j: Z)  (PreH1 : (0 <= (i - 1 ))) (PreH2 : ((i - 1 ) < n)) (PreH3 : (0 <= (j - 1 ))) (PreH4 : ((j - 1 ) < n)) (PreH5 : (0 <= ((stride * i ) + j ))) (PreH6 : (((stride * i ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH7 : (0 <= ((stride * (i - 1 ) ) + (j - 1 ) ))) (PreH8 : (((stride * (i - 1 ) ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH9 : (0 <= ((stride * (i - 1 ) ) + j ))) (PreH10 : (((stride * (i - 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH11 : (0 <= ((stride * i ) + (j - 1 ) ))) (PreH12 : (((stride * i ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH13 : (n <= INT_MAX)) (PreH14 : (n >= INT_MIN)) (PreH15 : (j <= n)) (PreH16 : (stride = (n + 1 ))) (PreH17 : (0 <= n)) (PreH18 : (n <= 1000)) (PreH19 : (((@Zlength Z) (xs)) = n)) (PreH20 : (((@Zlength Z) (ys)) = n)) (PreH21 : (1 <= i)) (PreH22 : (i <= n)) (PreH23 : (1 <= j)) (PreH24 : (j <= (n + 1 ))) (PreH25 : (0 <= ((stride * i ) + j ))) (PreH26 : (((stride * i ) + j ) <= ((n + 1 ) * (n + 1 ) ))) (PreH27 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH28 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH29 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  (IntArray.full x n xs )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "stride" ) )) # Int  |-> stride)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full y n ys )
  **  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) mixed_table )
  **  ((( &( "above" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  “ ((j - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition longest_common_sequence_safety_wit_15 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z) (j: Z)  (PreH1 : (0 <= (i - 1 ))) (PreH2 : ((i - 1 ) < n)) (PreH3 : (0 <= (j - 1 ))) (PreH4 : ((j - 1 ) < n)) (PreH5 : (0 <= ((stride * i ) + j ))) (PreH6 : (((stride * i ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH7 : (0 <= ((stride * (i - 1 ) ) + (j - 1 ) ))) (PreH8 : (((stride * (i - 1 ) ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH9 : (0 <= ((stride * (i - 1 ) ) + j ))) (PreH10 : (((stride * (i - 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH11 : (0 <= ((stride * i ) + (j - 1 ) ))) (PreH12 : (((stride * i ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH13 : (n <= INT_MAX)) (PreH14 : (n >= INT_MIN)) (PreH15 : (j <= n)) (PreH16 : (stride = (n + 1 ))) (PreH17 : (0 <= n)) (PreH18 : (n <= 1000)) (PreH19 : (((@Zlength Z) (xs)) = n)) (PreH20 : (((@Zlength Z) (ys)) = n)) (PreH21 : (1 <= i)) (PreH22 : (i <= n)) (PreH23 : (1 <= j)) (PreH24 : (j <= (n + 1 ))) (PreH25 : (0 <= ((stride * i ) + j ))) (PreH26 : (((stride * i ) + j ) <= ((n + 1 ) * (n + 1 ) ))) (PreH27 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH28 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH29 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "stride" ) )) # Int  |-> stride)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) mixed_table )
  **  ((( &( "above" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition longest_common_sequence_safety_wit_16 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z) (j: Z)  (PreH1 : (0 <= (i - 1 ))) (PreH2 : ((i - 1 ) < n)) (PreH3 : (0 <= (j - 1 ))) (PreH4 : ((j - 1 ) < n)) (PreH5 : (0 <= ((stride * i ) + j ))) (PreH6 : (((stride * i ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH7 : (0 <= ((stride * (i - 1 ) ) + (j - 1 ) ))) (PreH8 : (((stride * (i - 1 ) ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH9 : (0 <= ((stride * (i - 1 ) ) + j ))) (PreH10 : (((stride * (i - 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH11 : (0 <= ((stride * i ) + (j - 1 ) ))) (PreH12 : (((stride * i ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH13 : (n <= INT_MAX)) (PreH14 : (n >= INT_MIN)) (PreH15 : (j <= n)) (PreH16 : (stride = (n + 1 ))) (PreH17 : (0 <= n)) (PreH18 : (n <= 1000)) (PreH19 : (((@Zlength Z) (xs)) = n)) (PreH20 : (((@Zlength Z) (ys)) = n)) (PreH21 : (1 <= i)) (PreH22 : (i <= n)) (PreH23 : (1 <= j)) (PreH24 : (j <= (n + 1 ))) (PreH25 : (0 <= ((stride * i ) + j ))) (PreH26 : (((stride * i ) + j ) <= ((n + 1 ) * (n + 1 ) ))) (PreH27 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH28 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH29 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "stride" ) )) # Int  |-> stride)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) mixed_table )
  **  ((( &( "above" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition longest_common_sequence_safety_wit_17 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z) (j: Z)  (PreH1 : (0 <= (i - 1 ))) (PreH2 : ((i - 1 ) < n)) (PreH3 : (0 <= (j - 1 ))) (PreH4 : ((j - 1 ) < n)) (PreH5 : (0 <= ((stride * i ) + j ))) (PreH6 : (((stride * i ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH7 : (0 <= ((stride * (i - 1 ) ) + (j - 1 ) ))) (PreH8 : (((stride * (i - 1 ) ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH9 : (0 <= ((stride * (i - 1 ) ) + j ))) (PreH10 : (((stride * (i - 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH11 : (0 <= ((stride * i ) + (j - 1 ) ))) (PreH12 : (((stride * i ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH13 : (n <= INT_MAX)) (PreH14 : (n >= INT_MIN)) (PreH15 : (j <= n)) (PreH16 : (stride = (n + 1 ))) (PreH17 : (0 <= n)) (PreH18 : (n <= 1000)) (PreH19 : (((@Zlength Z) (xs)) = n)) (PreH20 : (((@Zlength Z) (ys)) = n)) (PreH21 : (1 <= i)) (PreH22 : (i <= n)) (PreH23 : (1 <= j)) (PreH24 : (j <= (n + 1 ))) (PreH25 : (0 <= ((stride * i ) + j ))) (PreH26 : (((stride * i ) + j ) <= ((n + 1 ) * (n + 1 ) ))) (PreH27 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH28 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH29 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  (IntArray.full x n xs )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "stride" ) )) # Int  |-> stride)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full y n ys )
  **  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) mixed_table )
  **  ((( &( "above" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition longest_common_sequence_safety_wit_18 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z) (j: Z)  (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH6 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH7 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))) (PreH8 : (((@Znth (@option Z)) ((((n + 1 ) * i ) + j )) (mixed_table) ((@None Z))) = (@None Z))) (PreH9 : (((@Znth (@option Z)) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)))))) (PreH10 : (0 <= ((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)))) (PreH11 : (((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)) <= n)) (PreH12 : ((Znth (i - 1 ) xs 0) = (Znth (j - 1 ) ys 0))) (PreH13 : (0 <= (i - 1 ))) (PreH14 : ((i - 1 ) < n)) (PreH15 : (0 <= (j - 1 ))) (PreH16 : ((j - 1 ) < n)) (PreH17 : (0 <= ((stride * i ) + j ))) (PreH18 : (((stride * i ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH19 : (0 <= ((stride * (i - 1 ) ) + (j - 1 ) ))) (PreH20 : (((stride * (i - 1 ) ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH21 : (0 <= ((stride * (i - 1 ) ) + j ))) (PreH22 : (((stride * (i - 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH23 : (0 <= ((stride * i ) + (j - 1 ) ))) (PreH24 : (((stride * i ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH25 : (n <= INT_MAX)) (PreH26 : (n >= INT_MIN)) (PreH27 : (j <= n)) (PreH28 : (stride = (n + 1 ))) (PreH29 : (0 <= n)) (PreH30 : (n <= 1000)) (PreH31 : (((@Zlength Z) (xs)) = n)) (PreH32 : (((@Zlength Z) (ys)) = n)) (PreH33 : (1 <= i)) (PreH34 : (i <= n)) (PreH35 : (1 <= j)) (PreH36 : (j <= (n + 1 ))) (PreH37 : (0 <= ((stride * i ) + j ))) (PreH38 : (((stride * i ) + j ) <= ((n + 1 ) * (n + 1 ) ))) (PreH39 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH40 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH41 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.mixed_seg ( &( "table" ) ) 0 (((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) ((@sublist (@option Z)) (0) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (mixed_table)) )
  **  (((( &( "table" ) ) + ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)))
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) + 1 ) (((n + 1 ) * i ) + j ) ((@sublist (@option Z)) (((((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) + 1 )) ((((n + 1 ) * i ) + j )) (mixed_table)) )
  **  (IntArray.undef_seg ( &( "table" ) ) (((n + 1 ) * i ) + j ) ((((n + 1 ) * i ) + j ) + 1 ) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * i ) + j ) + 1 ) ((n + 1 ) * (n + 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * i ) + j ) + 1 )) (((n + 1 ) * (n + 1 ) )) (mixed_table)) )
  **  (IntArray.full y n ys )
  **  (IntArray.full x n xs )
  **  ((( &( "stride" ) )) # Int  |-> stride)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "above" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  “ (((stride * i ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((stride * i ) + j )) ”
.

Definition longest_common_sequence_safety_wit_19 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z) (j: Z)  (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH6 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH7 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))) (PreH8 : (((@Znth (@option Z)) ((((n + 1 ) * i ) + j )) (mixed_table) ((@None Z))) = (@None Z))) (PreH9 : (((@Znth (@option Z)) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)))))) (PreH10 : (0 <= ((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)))) (PreH11 : (((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)) <= n)) (PreH12 : ((Znth (i - 1 ) xs 0) = (Znth (j - 1 ) ys 0))) (PreH13 : (0 <= (i - 1 ))) (PreH14 : ((i - 1 ) < n)) (PreH15 : (0 <= (j - 1 ))) (PreH16 : ((j - 1 ) < n)) (PreH17 : (0 <= ((stride * i ) + j ))) (PreH18 : (((stride * i ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH19 : (0 <= ((stride * (i - 1 ) ) + (j - 1 ) ))) (PreH20 : (((stride * (i - 1 ) ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH21 : (0 <= ((stride * (i - 1 ) ) + j ))) (PreH22 : (((stride * (i - 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH23 : (0 <= ((stride * i ) + (j - 1 ) ))) (PreH24 : (((stride * i ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH25 : (n <= INT_MAX)) (PreH26 : (n >= INT_MIN)) (PreH27 : (j <= n)) (PreH28 : (stride = (n + 1 ))) (PreH29 : (0 <= n)) (PreH30 : (n <= 1000)) (PreH31 : (((@Zlength Z) (xs)) = n)) (PreH32 : (((@Zlength Z) (ys)) = n)) (PreH33 : (1 <= i)) (PreH34 : (i <= n)) (PreH35 : (1 <= j)) (PreH36 : (j <= (n + 1 ))) (PreH37 : (0 <= ((stride * i ) + j ))) (PreH38 : (((stride * i ) + j ) <= ((n + 1 ) * (n + 1 ) ))) (PreH39 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH40 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH41 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.mixed_seg ( &( "table" ) ) 0 (((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) ((@sublist (@option Z)) (0) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (mixed_table)) )
  **  (((( &( "table" ) ) + ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)))
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) + 1 ) (((n + 1 ) * i ) + j ) ((@sublist (@option Z)) (((((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) + 1 )) ((((n + 1 ) * i ) + j )) (mixed_table)) )
  **  (IntArray.undef_seg ( &( "table" ) ) (((n + 1 ) * i ) + j ) ((((n + 1 ) * i ) + j ) + 1 ) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * i ) + j ) + 1 ) ((n + 1 ) * (n + 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * i ) + j ) + 1 )) (((n + 1 ) * (n + 1 ) )) (mixed_table)) )
  **  (IntArray.full y n ys )
  **  (IntArray.full x n xs )
  **  ((( &( "stride" ) )) # Int  |-> stride)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "above" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  “ ((stride * i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (stride * i )) ”
.

Definition longest_common_sequence_safety_wit_20 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z) (j: Z)  (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH6 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH7 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))) (PreH8 : (((@Znth (@option Z)) ((((n + 1 ) * i ) + j )) (mixed_table) ((@None Z))) = (@None Z))) (PreH9 : (((@Znth (@option Z)) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)))))) (PreH10 : (0 <= ((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)))) (PreH11 : (((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)) <= n)) (PreH12 : ((Znth (i - 1 ) xs 0) = (Znth (j - 1 ) ys 0))) (PreH13 : (0 <= (i - 1 ))) (PreH14 : ((i - 1 ) < n)) (PreH15 : (0 <= (j - 1 ))) (PreH16 : ((j - 1 ) < n)) (PreH17 : (0 <= ((stride * i ) + j ))) (PreH18 : (((stride * i ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH19 : (0 <= ((stride * (i - 1 ) ) + (j - 1 ) ))) (PreH20 : (((stride * (i - 1 ) ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH21 : (0 <= ((stride * (i - 1 ) ) + j ))) (PreH22 : (((stride * (i - 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH23 : (0 <= ((stride * i ) + (j - 1 ) ))) (PreH24 : (((stride * i ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH25 : (n <= INT_MAX)) (PreH26 : (n >= INT_MIN)) (PreH27 : (j <= n)) (PreH28 : (stride = (n + 1 ))) (PreH29 : (0 <= n)) (PreH30 : (n <= 1000)) (PreH31 : (((@Zlength Z) (xs)) = n)) (PreH32 : (((@Zlength Z) (ys)) = n)) (PreH33 : (1 <= i)) (PreH34 : (i <= n)) (PreH35 : (1 <= j)) (PreH36 : (j <= (n + 1 ))) (PreH37 : (0 <= ((stride * i ) + j ))) (PreH38 : (((stride * i ) + j ) <= ((n + 1 ) * (n + 1 ) ))) (PreH39 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH40 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH41 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  (((( &( "table" ) ) + (((stride * (i - 1 ) ) + (j - 1 ) ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.mixed_seg ( &( "table" ) ) 0 (((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) ((@sublist (@option Z)) (0) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (mixed_table)) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) + 1 ) (((n + 1 ) * i ) + j ) ((@sublist (@option Z)) (((((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) + 1 )) ((((n + 1 ) * i ) + j )) (mixed_table)) )
  **  (IntArray.undef_seg ( &( "table" ) ) (((n + 1 ) * i ) + j ) ((((n + 1 ) * i ) + j ) + 1 ) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * i ) + j ) + 1 ) ((n + 1 ) * (n + 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * i ) + j ) + 1 )) (((n + 1 ) * (n + 1 ) )) (mixed_table)) )
  **  (IntArray.full y n ys )
  **  (IntArray.full x n xs )
  **  ((( &( "stride" ) )) # Int  |-> stride)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "above" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  “ ((((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)) + 1 )) ”
.

Definition longest_common_sequence_safety_wit_21 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z) (j: Z)  (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH6 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH7 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))) (PreH8 : (((@Znth (@option Z)) ((((n + 1 ) * i ) + j )) (mixed_table) ((@None Z))) = (@None Z))) (PreH9 : (((@Znth (@option Z)) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)))))) (PreH10 : (0 <= ((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)))) (PreH11 : (((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)) <= n)) (PreH12 : ((Znth (i - 1 ) xs 0) = (Znth (j - 1 ) ys 0))) (PreH13 : (0 <= (i - 1 ))) (PreH14 : ((i - 1 ) < n)) (PreH15 : (0 <= (j - 1 ))) (PreH16 : ((j - 1 ) < n)) (PreH17 : (0 <= ((stride * i ) + j ))) (PreH18 : (((stride * i ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH19 : (0 <= ((stride * (i - 1 ) ) + (j - 1 ) ))) (PreH20 : (((stride * (i - 1 ) ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH21 : (0 <= ((stride * (i - 1 ) ) + j ))) (PreH22 : (((stride * (i - 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH23 : (0 <= ((stride * i ) + (j - 1 ) ))) (PreH24 : (((stride * i ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH25 : (n <= INT_MAX)) (PreH26 : (n >= INT_MIN)) (PreH27 : (j <= n)) (PreH28 : (stride = (n + 1 ))) (PreH29 : (0 <= n)) (PreH30 : (n <= 1000)) (PreH31 : (((@Zlength Z) (xs)) = n)) (PreH32 : (((@Zlength Z) (ys)) = n)) (PreH33 : (1 <= i)) (PreH34 : (i <= n)) (PreH35 : (1 <= j)) (PreH36 : (j <= (n + 1 ))) (PreH37 : (0 <= ((stride * i ) + j ))) (PreH38 : (((stride * i ) + j ) <= ((n + 1 ) * (n + 1 ) ))) (PreH39 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH40 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH41 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.mixed_seg ( &( "table" ) ) 0 (((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) ((@sublist (@option Z)) (0) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (mixed_table)) )
  **  (((( &( "table" ) ) + ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)))
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) + 1 ) (((n + 1 ) * i ) + j ) ((@sublist (@option Z)) (((((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) + 1 )) ((((n + 1 ) * i ) + j )) (mixed_table)) )
  **  (IntArray.undef_seg ( &( "table" ) ) (((n + 1 ) * i ) + j ) ((((n + 1 ) * i ) + j ) + 1 ) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * i ) + j ) + 1 ) ((n + 1 ) * (n + 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * i ) + j ) + 1 )) (((n + 1 ) * (n + 1 ) )) (mixed_table)) )
  **  (IntArray.full y n ys )
  **  (IntArray.full x n xs )
  **  ((( &( "stride" ) )) # Int  |-> stride)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "above" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  “ (((stride * (i - 1 ) ) + (j - 1 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((stride * (i - 1 ) ) + (j - 1 ) )) ”
.

Definition longest_common_sequence_safety_wit_22 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z) (j: Z)  (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH6 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH7 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))) (PreH8 : (((@Znth (@option Z)) ((((n + 1 ) * i ) + j )) (mixed_table) ((@None Z))) = (@None Z))) (PreH9 : (((@Znth (@option Z)) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)))))) (PreH10 : (0 <= ((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)))) (PreH11 : (((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)) <= n)) (PreH12 : ((Znth (i - 1 ) xs 0) = (Znth (j - 1 ) ys 0))) (PreH13 : (0 <= (i - 1 ))) (PreH14 : ((i - 1 ) < n)) (PreH15 : (0 <= (j - 1 ))) (PreH16 : ((j - 1 ) < n)) (PreH17 : (0 <= ((stride * i ) + j ))) (PreH18 : (((stride * i ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH19 : (0 <= ((stride * (i - 1 ) ) + (j - 1 ) ))) (PreH20 : (((stride * (i - 1 ) ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH21 : (0 <= ((stride * (i - 1 ) ) + j ))) (PreH22 : (((stride * (i - 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH23 : (0 <= ((stride * i ) + (j - 1 ) ))) (PreH24 : (((stride * i ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH25 : (n <= INT_MAX)) (PreH26 : (n >= INT_MIN)) (PreH27 : (j <= n)) (PreH28 : (stride = (n + 1 ))) (PreH29 : (0 <= n)) (PreH30 : (n <= 1000)) (PreH31 : (((@Zlength Z) (xs)) = n)) (PreH32 : (((@Zlength Z) (ys)) = n)) (PreH33 : (1 <= i)) (PreH34 : (i <= n)) (PreH35 : (1 <= j)) (PreH36 : (j <= (n + 1 ))) (PreH37 : (0 <= ((stride * i ) + j ))) (PreH38 : (((stride * i ) + j ) <= ((n + 1 ) * (n + 1 ) ))) (PreH39 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH40 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH41 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.mixed_seg ( &( "table" ) ) 0 (((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) ((@sublist (@option Z)) (0) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (mixed_table)) )
  **  (((( &( "table" ) ) + ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)))
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) + 1 ) (((n + 1 ) * i ) + j ) ((@sublist (@option Z)) (((((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) + 1 )) ((((n + 1 ) * i ) + j )) (mixed_table)) )
  **  (IntArray.undef_seg ( &( "table" ) ) (((n + 1 ) * i ) + j ) ((((n + 1 ) * i ) + j ) + 1 ) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * i ) + j ) + 1 ) ((n + 1 ) * (n + 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * i ) + j ) + 1 )) (((n + 1 ) * (n + 1 ) )) (mixed_table)) )
  **  (IntArray.full y n ys )
  **  (IntArray.full x n xs )
  **  ((( &( "stride" ) )) # Int  |-> stride)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "above" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  “ ((j - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition longest_common_sequence_safety_wit_23 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z) (j: Z)  (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH6 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH7 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))) (PreH8 : (((@Znth (@option Z)) ((((n + 1 ) * i ) + j )) (mixed_table) ((@None Z))) = (@None Z))) (PreH9 : (((@Znth (@option Z)) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)))))) (PreH10 : (0 <= ((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)))) (PreH11 : (((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)) <= n)) (PreH12 : ((Znth (i - 1 ) xs 0) = (Znth (j - 1 ) ys 0))) (PreH13 : (0 <= (i - 1 ))) (PreH14 : ((i - 1 ) < n)) (PreH15 : (0 <= (j - 1 ))) (PreH16 : ((j - 1 ) < n)) (PreH17 : (0 <= ((stride * i ) + j ))) (PreH18 : (((stride * i ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH19 : (0 <= ((stride * (i - 1 ) ) + (j - 1 ) ))) (PreH20 : (((stride * (i - 1 ) ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH21 : (0 <= ((stride * (i - 1 ) ) + j ))) (PreH22 : (((stride * (i - 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH23 : (0 <= ((stride * i ) + (j - 1 ) ))) (PreH24 : (((stride * i ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH25 : (n <= INT_MAX)) (PreH26 : (n >= INT_MIN)) (PreH27 : (j <= n)) (PreH28 : (stride = (n + 1 ))) (PreH29 : (0 <= n)) (PreH30 : (n <= 1000)) (PreH31 : (((@Zlength Z) (xs)) = n)) (PreH32 : (((@Zlength Z) (ys)) = n)) (PreH33 : (1 <= i)) (PreH34 : (i <= n)) (PreH35 : (1 <= j)) (PreH36 : (j <= (n + 1 ))) (PreH37 : (0 <= ((stride * i ) + j ))) (PreH38 : (((stride * i ) + j ) <= ((n + 1 ) * (n + 1 ) ))) (PreH39 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH40 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH41 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.mixed_seg ( &( "table" ) ) 0 (((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) ((@sublist (@option Z)) (0) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (mixed_table)) )
  **  (((( &( "table" ) ) + ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)))
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) + 1 ) (((n + 1 ) * i ) + j ) ((@sublist (@option Z)) (((((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) + 1 )) ((((n + 1 ) * i ) + j )) (mixed_table)) )
  **  (IntArray.undef_seg ( &( "table" ) ) (((n + 1 ) * i ) + j ) ((((n + 1 ) * i ) + j ) + 1 ) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * i ) + j ) + 1 ) ((n + 1 ) * (n + 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * i ) + j ) + 1 )) (((n + 1 ) * (n + 1 ) )) (mixed_table)) )
  **  (IntArray.full y n ys )
  **  (IntArray.full x n xs )
  **  ((( &( "stride" ) )) # Int  |-> stride)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "above" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  “ ((stride * (i - 1 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (stride * (i - 1 ) )) ”
.

Definition longest_common_sequence_safety_wit_24 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z) (j: Z)  (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH6 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH7 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))) (PreH8 : (((@Znth (@option Z)) ((((n + 1 ) * i ) + j )) (mixed_table) ((@None Z))) = (@None Z))) (PreH9 : (((@Znth (@option Z)) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)))))) (PreH10 : (0 <= ((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)))) (PreH11 : (((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)) <= n)) (PreH12 : ((Znth (i - 1 ) xs 0) = (Znth (j - 1 ) ys 0))) (PreH13 : (0 <= (i - 1 ))) (PreH14 : ((i - 1 ) < n)) (PreH15 : (0 <= (j - 1 ))) (PreH16 : ((j - 1 ) < n)) (PreH17 : (0 <= ((stride * i ) + j ))) (PreH18 : (((stride * i ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH19 : (0 <= ((stride * (i - 1 ) ) + (j - 1 ) ))) (PreH20 : (((stride * (i - 1 ) ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH21 : (0 <= ((stride * (i - 1 ) ) + j ))) (PreH22 : (((stride * (i - 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH23 : (0 <= ((stride * i ) + (j - 1 ) ))) (PreH24 : (((stride * i ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH25 : (n <= INT_MAX)) (PreH26 : (n >= INT_MIN)) (PreH27 : (j <= n)) (PreH28 : (stride = (n + 1 ))) (PreH29 : (0 <= n)) (PreH30 : (n <= 1000)) (PreH31 : (((@Zlength Z) (xs)) = n)) (PreH32 : (((@Zlength Z) (ys)) = n)) (PreH33 : (1 <= i)) (PreH34 : (i <= n)) (PreH35 : (1 <= j)) (PreH36 : (j <= (n + 1 ))) (PreH37 : (0 <= ((stride * i ) + j ))) (PreH38 : (((stride * i ) + j ) <= ((n + 1 ) * (n + 1 ) ))) (PreH39 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH40 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH41 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.mixed_seg ( &( "table" ) ) 0 (((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) ((@sublist (@option Z)) (0) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (mixed_table)) )
  **  (((( &( "table" ) ) + ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)))
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) + 1 ) (((n + 1 ) * i ) + j ) ((@sublist (@option Z)) (((((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) + 1 )) ((((n + 1 ) * i ) + j )) (mixed_table)) )
  **  (IntArray.undef_seg ( &( "table" ) ) (((n + 1 ) * i ) + j ) ((((n + 1 ) * i ) + j ) + 1 ) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * i ) + j ) + 1 ) ((n + 1 ) * (n + 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * i ) + j ) + 1 )) (((n + 1 ) * (n + 1 ) )) (mixed_table)) )
  **  (IntArray.full y n ys )
  **  (IntArray.full x n xs )
  **  ((( &( "stride" ) )) # Int  |-> stride)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "above" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition longest_common_sequence_safety_wit_25 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z) (j: Z)  (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH6 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH7 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))) (PreH8 : (((@Znth (@option Z)) ((((n + 1 ) * i ) + j )) (mixed_table) ((@None Z))) = (@None Z))) (PreH9 : (((@Znth (@option Z)) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)))))) (PreH10 : (0 <= ((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)))) (PreH11 : (((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)) <= n)) (PreH12 : ((Znth (i - 1 ) xs 0) = (Znth (j - 1 ) ys 0))) (PreH13 : (0 <= (i - 1 ))) (PreH14 : ((i - 1 ) < n)) (PreH15 : (0 <= (j - 1 ))) (PreH16 : ((j - 1 ) < n)) (PreH17 : (0 <= ((stride * i ) + j ))) (PreH18 : (((stride * i ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH19 : (0 <= ((stride * (i - 1 ) ) + (j - 1 ) ))) (PreH20 : (((stride * (i - 1 ) ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH21 : (0 <= ((stride * (i - 1 ) ) + j ))) (PreH22 : (((stride * (i - 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH23 : (0 <= ((stride * i ) + (j - 1 ) ))) (PreH24 : (((stride * i ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH25 : (n <= INT_MAX)) (PreH26 : (n >= INT_MIN)) (PreH27 : (j <= n)) (PreH28 : (stride = (n + 1 ))) (PreH29 : (0 <= n)) (PreH30 : (n <= 1000)) (PreH31 : (((@Zlength Z) (xs)) = n)) (PreH32 : (((@Zlength Z) (ys)) = n)) (PreH33 : (1 <= i)) (PreH34 : (i <= n)) (PreH35 : (1 <= j)) (PreH36 : (j <= (n + 1 ))) (PreH37 : (0 <= ((stride * i ) + j ))) (PreH38 : (((stride * i ) + j ) <= ((n + 1 ) * (n + 1 ) ))) (PreH39 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH40 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH41 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.mixed_seg ( &( "table" ) ) 0 (((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) ((@sublist (@option Z)) (0) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (mixed_table)) )
  **  (((( &( "table" ) ) + ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)))
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) + 1 ) (((n + 1 ) * i ) + j ) ((@sublist (@option Z)) (((((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) + 1 )) ((((n + 1 ) * i ) + j )) (mixed_table)) )
  **  (IntArray.undef_seg ( &( "table" ) ) (((n + 1 ) * i ) + j ) ((((n + 1 ) * i ) + j ) + 1 ) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * i ) + j ) + 1 ) ((n + 1 ) * (n + 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * i ) + j ) + 1 )) (((n + 1 ) * (n + 1 ) )) (mixed_table)) )
  **  (IntArray.full y n ys )
  **  (IntArray.full x n xs )
  **  ((( &( "stride" ) )) # Int  |-> stride)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "above" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition longest_common_sequence_safety_wit_26 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z) (j: Z)  (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH6 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH7 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))) (PreH8 : (((@Znth (@option Z)) ((((n + 1 ) * i ) + j )) (mixed_table) ((@None Z))) = (@None Z))) (PreH9 : (((@Znth (@option Z)) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)))))) (PreH10 : (0 <= ((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)))) (PreH11 : (((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)) <= n)) (PreH12 : ((Znth (i - 1 ) xs 0) = (Znth (j - 1 ) ys 0))) (PreH13 : (0 <= (i - 1 ))) (PreH14 : ((i - 1 ) < n)) (PreH15 : (0 <= (j - 1 ))) (PreH16 : ((j - 1 ) < n)) (PreH17 : (0 <= ((stride * i ) + j ))) (PreH18 : (((stride * i ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH19 : (0 <= ((stride * (i - 1 ) ) + (j - 1 ) ))) (PreH20 : (((stride * (i - 1 ) ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH21 : (0 <= ((stride * (i - 1 ) ) + j ))) (PreH22 : (((stride * (i - 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH23 : (0 <= ((stride * i ) + (j - 1 ) ))) (PreH24 : (((stride * i ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH25 : (n <= INT_MAX)) (PreH26 : (n >= INT_MIN)) (PreH27 : (j <= n)) (PreH28 : (stride = (n + 1 ))) (PreH29 : (0 <= n)) (PreH30 : (n <= 1000)) (PreH31 : (((@Zlength Z) (xs)) = n)) (PreH32 : (((@Zlength Z) (ys)) = n)) (PreH33 : (1 <= i)) (PreH34 : (i <= n)) (PreH35 : (1 <= j)) (PreH36 : (j <= (n + 1 ))) (PreH37 : (0 <= ((stride * i ) + j ))) (PreH38 : (((stride * i ) + j ) <= ((n + 1 ) * (n + 1 ) ))) (PreH39 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH40 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH41 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.mixed_seg ( &( "table" ) ) 0 (((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) ((@sublist (@option Z)) (0) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (mixed_table)) )
  **  (((( &( "table" ) ) + ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)))
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) + 1 ) (((n + 1 ) * i ) + j ) ((@sublist (@option Z)) (((((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) + 1 )) ((((n + 1 ) * i ) + j )) (mixed_table)) )
  **  (IntArray.undef_seg ( &( "table" ) ) (((n + 1 ) * i ) + j ) ((((n + 1 ) * i ) + j ) + 1 ) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * i ) + j ) + 1 ) ((n + 1 ) * (n + 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * i ) + j ) + 1 )) (((n + 1 ) * (n + 1 ) )) (mixed_table)) )
  **  (IntArray.full y n ys )
  **  (IntArray.full x n xs )
  **  ((( &( "stride" ) )) # Int  |-> stride)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "above" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition longest_common_sequence_safety_wit_27 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z) (j: Z)  (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH6 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH7 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))) (PreH8 : (((@Znth (@option Z)) ((((n + 1 ) * i ) + j )) (mixed_table) ((@None Z))) = (@None Z))) (PreH9 : (((@Znth (@option Z)) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)))))) (PreH10 : (0 <= ((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)))) (PreH11 : (((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)) <= n)) (PreH12 : ((Znth (i - 1 ) xs 0) = (Znth (j - 1 ) ys 0))) (PreH13 : (0 <= (i - 1 ))) (PreH14 : ((i - 1 ) < n)) (PreH15 : (0 <= (j - 1 ))) (PreH16 : ((j - 1 ) < n)) (PreH17 : (0 <= ((stride * i ) + j ))) (PreH18 : (((stride * i ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH19 : (0 <= ((stride * (i - 1 ) ) + (j - 1 ) ))) (PreH20 : (((stride * (i - 1 ) ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH21 : (0 <= ((stride * (i - 1 ) ) + j ))) (PreH22 : (((stride * (i - 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH23 : (0 <= ((stride * i ) + (j - 1 ) ))) (PreH24 : (((stride * i ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH25 : (n <= INT_MAX)) (PreH26 : (n >= INT_MIN)) (PreH27 : (j <= n)) (PreH28 : (stride = (n + 1 ))) (PreH29 : (0 <= n)) (PreH30 : (n <= 1000)) (PreH31 : (((@Zlength Z) (xs)) = n)) (PreH32 : (((@Zlength Z) (ys)) = n)) (PreH33 : (1 <= i)) (PreH34 : (i <= n)) (PreH35 : (1 <= j)) (PreH36 : (j <= (n + 1 ))) (PreH37 : (0 <= ((stride * i ) + j ))) (PreH38 : (((stride * i ) + j ) <= ((n + 1 ) * (n + 1 ) ))) (PreH39 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH40 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH41 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  (((( &( "table" ) ) + (((stride * (i - 1 ) ) + (j - 1 ) ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.mixed_seg ( &( "table" ) ) 0 (((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) ((@sublist (@option Z)) (0) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (mixed_table)) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) + 1 ) (((n + 1 ) * i ) + j ) ((@sublist (@option Z)) (((((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) + 1 )) ((((n + 1 ) * i ) + j )) (mixed_table)) )
  **  (IntArray.undef_seg ( &( "table" ) ) (((n + 1 ) * i ) + j ) ((((n + 1 ) * i ) + j ) + 1 ) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * i ) + j ) + 1 ) ((n + 1 ) * (n + 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * i ) + j ) + 1 )) (((n + 1 ) * (n + 1 ) )) (mixed_table)) )
  **  (IntArray.full y n ys )
  **  (IntArray.full x n xs )
  **  ((( &( "stride" ) )) # Int  |-> stride)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "above" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition longest_common_sequence_safety_wit_28 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z) (j: Z)  (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH6 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH7 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))) (PreH8 : (((@Znth (@option Z)) ((((n + 1 ) * i ) + j )) (mixed_table) ((@None Z))) = (@None Z))) (PreH9 : (((@Znth (@option Z)) ((((n + 1 ) * (i - 1 ) ) + j )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + j )) (table_l) (0)))))) (PreH10 : (((@Znth (@option Z)) ((((n + 1 ) * i ) + (j - 1 ) )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * i ) + (j - 1 ) )) (table_l) (0)))))) (PreH11 : ((Znth (i - 1 ) xs 0) <> (Znth (j - 1 ) ys 0))) (PreH12 : (0 <= (i - 1 ))) (PreH13 : ((i - 1 ) < n)) (PreH14 : (0 <= (j - 1 ))) (PreH15 : ((j - 1 ) < n)) (PreH16 : (0 <= ((stride * i ) + j ))) (PreH17 : (((stride * i ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH18 : (0 <= ((stride * (i - 1 ) ) + (j - 1 ) ))) (PreH19 : (((stride * (i - 1 ) ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH20 : (0 <= ((stride * (i - 1 ) ) + j ))) (PreH21 : (((stride * (i - 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH22 : (0 <= ((stride * i ) + (j - 1 ) ))) (PreH23 : (((stride * i ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH24 : (n <= INT_MAX)) (PreH25 : (n >= INT_MIN)) (PreH26 : (j <= n)) (PreH27 : (stride = (n + 1 ))) (PreH28 : (0 <= n)) (PreH29 : (n <= 1000)) (PreH30 : (((@Zlength Z) (xs)) = n)) (PreH31 : (((@Zlength Z) (ys)) = n)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= (n + 1 ))) (PreH36 : (0 <= ((stride * i ) + j ))) (PreH37 : (((stride * i ) + j ) <= ((n + 1 ) * (n + 1 ) ))) (PreH38 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH39 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH40 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.mixed_seg ( &( "table" ) ) 0 (((n + 1 ) * (i - 1 ) ) + j ) ((@sublist (@option Z)) (0) ((((n + 1 ) * (i - 1 ) ) + j )) (mixed_table)) )
  **  (((( &( "table" ) ) + ((((n + 1 ) * (i - 1 ) ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + j )) (table_l) (0)))
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * (i - 1 ) ) + j ) + 1 ) (((n + 1 ) * i ) + (j - 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * (i - 1 ) ) + j ) + 1 )) ((((n + 1 ) * i ) + (j - 1 ) )) (mixed_table)) )
  **  (((( &( "table" ) ) + ((((n + 1 ) * i ) + (j - 1 ) ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((n + 1 ) * i ) + (j - 1 ) )) (table_l) (0)))
  **  (IntArray.undef_seg ( &( "table" ) ) (((n + 1 ) * i ) + j ) ((((n + 1 ) * i ) + j ) + 1 ) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * i ) + j ) + 1 ) ((n + 1 ) * (n + 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * i ) + j ) + 1 )) (((n + 1 ) * (n + 1 ) )) (mixed_table)) )
  **  (IntArray.full y n ys )
  **  (IntArray.full x n xs )
  **  ((( &( "stride" ) )) # Int  |-> stride)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "above" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  “ (((stride * (i - 1 ) ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((stride * (i - 1 ) ) + j )) ”
.

Definition longest_common_sequence_safety_wit_29 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z) (j: Z)  (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH6 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH7 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))) (PreH8 : (((@Znth (@option Z)) ((((n + 1 ) * i ) + j )) (mixed_table) ((@None Z))) = (@None Z))) (PreH9 : (((@Znth (@option Z)) ((((n + 1 ) * (i - 1 ) ) + j )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + j )) (table_l) (0)))))) (PreH10 : (((@Znth (@option Z)) ((((n + 1 ) * i ) + (j - 1 ) )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * i ) + (j - 1 ) )) (table_l) (0)))))) (PreH11 : ((Znth (i - 1 ) xs 0) <> (Znth (j - 1 ) ys 0))) (PreH12 : (0 <= (i - 1 ))) (PreH13 : ((i - 1 ) < n)) (PreH14 : (0 <= (j - 1 ))) (PreH15 : ((j - 1 ) < n)) (PreH16 : (0 <= ((stride * i ) + j ))) (PreH17 : (((stride * i ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH18 : (0 <= ((stride * (i - 1 ) ) + (j - 1 ) ))) (PreH19 : (((stride * (i - 1 ) ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH20 : (0 <= ((stride * (i - 1 ) ) + j ))) (PreH21 : (((stride * (i - 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH22 : (0 <= ((stride * i ) + (j - 1 ) ))) (PreH23 : (((stride * i ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH24 : (n <= INT_MAX)) (PreH25 : (n >= INT_MIN)) (PreH26 : (j <= n)) (PreH27 : (stride = (n + 1 ))) (PreH28 : (0 <= n)) (PreH29 : (n <= 1000)) (PreH30 : (((@Zlength Z) (xs)) = n)) (PreH31 : (((@Zlength Z) (ys)) = n)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= (n + 1 ))) (PreH36 : (0 <= ((stride * i ) + j ))) (PreH37 : (((stride * i ) + j ) <= ((n + 1 ) * (n + 1 ) ))) (PreH38 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH39 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH40 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.mixed_seg ( &( "table" ) ) 0 (((n + 1 ) * (i - 1 ) ) + j ) ((@sublist (@option Z)) (0) ((((n + 1 ) * (i - 1 ) ) + j )) (mixed_table)) )
  **  (((( &( "table" ) ) + ((((n + 1 ) * (i - 1 ) ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + j )) (table_l) (0)))
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * (i - 1 ) ) + j ) + 1 ) (((n + 1 ) * i ) + (j - 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * (i - 1 ) ) + j ) + 1 )) ((((n + 1 ) * i ) + (j - 1 ) )) (mixed_table)) )
  **  (((( &( "table" ) ) + ((((n + 1 ) * i ) + (j - 1 ) ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((n + 1 ) * i ) + (j - 1 ) )) (table_l) (0)))
  **  (IntArray.undef_seg ( &( "table" ) ) (((n + 1 ) * i ) + j ) ((((n + 1 ) * i ) + j ) + 1 ) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * i ) + j ) + 1 ) ((n + 1 ) * (n + 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * i ) + j ) + 1 )) (((n + 1 ) * (n + 1 ) )) (mixed_table)) )
  **  (IntArray.full y n ys )
  **  (IntArray.full x n xs )
  **  ((( &( "stride" ) )) # Int  |-> stride)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "above" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  “ ((stride * (i - 1 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (stride * (i - 1 ) )) ”
.

Definition longest_common_sequence_safety_wit_30 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z) (j: Z)  (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH6 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH7 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))) (PreH8 : (((@Znth (@option Z)) ((((n + 1 ) * i ) + j )) (mixed_table) ((@None Z))) = (@None Z))) (PreH9 : (((@Znth (@option Z)) ((((n + 1 ) * (i - 1 ) ) + j )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + j )) (table_l) (0)))))) (PreH10 : (((@Znth (@option Z)) ((((n + 1 ) * i ) + (j - 1 ) )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * i ) + (j - 1 ) )) (table_l) (0)))))) (PreH11 : ((Znth (i - 1 ) xs 0) <> (Znth (j - 1 ) ys 0))) (PreH12 : (0 <= (i - 1 ))) (PreH13 : ((i - 1 ) < n)) (PreH14 : (0 <= (j - 1 ))) (PreH15 : ((j - 1 ) < n)) (PreH16 : (0 <= ((stride * i ) + j ))) (PreH17 : (((stride * i ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH18 : (0 <= ((stride * (i - 1 ) ) + (j - 1 ) ))) (PreH19 : (((stride * (i - 1 ) ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH20 : (0 <= ((stride * (i - 1 ) ) + j ))) (PreH21 : (((stride * (i - 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH22 : (0 <= ((stride * i ) + (j - 1 ) ))) (PreH23 : (((stride * i ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH24 : (n <= INT_MAX)) (PreH25 : (n >= INT_MIN)) (PreH26 : (j <= n)) (PreH27 : (stride = (n + 1 ))) (PreH28 : (0 <= n)) (PreH29 : (n <= 1000)) (PreH30 : (((@Zlength Z) (xs)) = n)) (PreH31 : (((@Zlength Z) (ys)) = n)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= (n + 1 ))) (PreH36 : (0 <= ((stride * i ) + j ))) (PreH37 : (((stride * i ) + j ) <= ((n + 1 ) * (n + 1 ) ))) (PreH38 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH39 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH40 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.mixed_seg ( &( "table" ) ) 0 (((n + 1 ) * (i - 1 ) ) + j ) ((@sublist (@option Z)) (0) ((((n + 1 ) * (i - 1 ) ) + j )) (mixed_table)) )
  **  (((( &( "table" ) ) + ((((n + 1 ) * (i - 1 ) ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + j )) (table_l) (0)))
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * (i - 1 ) ) + j ) + 1 ) (((n + 1 ) * i ) + (j - 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * (i - 1 ) ) + j ) + 1 )) ((((n + 1 ) * i ) + (j - 1 ) )) (mixed_table)) )
  **  (((( &( "table" ) ) + ((((n + 1 ) * i ) + (j - 1 ) ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((n + 1 ) * i ) + (j - 1 ) )) (table_l) (0)))
  **  (IntArray.undef_seg ( &( "table" ) ) (((n + 1 ) * i ) + j ) ((((n + 1 ) * i ) + j ) + 1 ) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * i ) + j ) + 1 ) ((n + 1 ) * (n + 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * i ) + j ) + 1 )) (((n + 1 ) * (n + 1 ) )) (mixed_table)) )
  **  (IntArray.full y n ys )
  **  (IntArray.full x n xs )
  **  ((( &( "stride" ) )) # Int  |-> stride)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "above" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition longest_common_sequence_safety_wit_31 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z) (j: Z)  (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH6 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH7 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))) (PreH8 : (((@Znth (@option Z)) ((((n + 1 ) * i ) + j )) (mixed_table) ((@None Z))) = (@None Z))) (PreH9 : (((@Znth (@option Z)) ((((n + 1 ) * (i - 1 ) ) + j )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + j )) (table_l) (0)))))) (PreH10 : (((@Znth (@option Z)) ((((n + 1 ) * i ) + (j - 1 ) )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * i ) + (j - 1 ) )) (table_l) (0)))))) (PreH11 : ((Znth (i - 1 ) xs 0) <> (Znth (j - 1 ) ys 0))) (PreH12 : (0 <= (i - 1 ))) (PreH13 : ((i - 1 ) < n)) (PreH14 : (0 <= (j - 1 ))) (PreH15 : ((j - 1 ) < n)) (PreH16 : (0 <= ((stride * i ) + j ))) (PreH17 : (((stride * i ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH18 : (0 <= ((stride * (i - 1 ) ) + (j - 1 ) ))) (PreH19 : (((stride * (i - 1 ) ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH20 : (0 <= ((stride * (i - 1 ) ) + j ))) (PreH21 : (((stride * (i - 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH22 : (0 <= ((stride * i ) + (j - 1 ) ))) (PreH23 : (((stride * i ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH24 : (n <= INT_MAX)) (PreH25 : (n >= INT_MIN)) (PreH26 : (j <= n)) (PreH27 : (stride = (n + 1 ))) (PreH28 : (0 <= n)) (PreH29 : (n <= 1000)) (PreH30 : (((@Zlength Z) (xs)) = n)) (PreH31 : (((@Zlength Z) (ys)) = n)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= (n + 1 ))) (PreH36 : (0 <= ((stride * i ) + j ))) (PreH37 : (((stride * i ) + j ) <= ((n + 1 ) * (n + 1 ) ))) (PreH38 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH39 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH40 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.mixed_seg ( &( "table" ) ) 0 (((n + 1 ) * (i - 1 ) ) + j ) ((@sublist (@option Z)) (0) ((((n + 1 ) * (i - 1 ) ) + j )) (mixed_table)) )
  **  (((( &( "table" ) ) + ((((n + 1 ) * (i - 1 ) ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + j )) (table_l) (0)))
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * (i - 1 ) ) + j ) + 1 ) (((n + 1 ) * i ) + (j - 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * (i - 1 ) ) + j ) + 1 )) ((((n + 1 ) * i ) + (j - 1 ) )) (mixed_table)) )
  **  (((( &( "table" ) ) + ((((n + 1 ) * i ) + (j - 1 ) ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((n + 1 ) * i ) + (j - 1 ) )) (table_l) (0)))
  **  (IntArray.undef_seg ( &( "table" ) ) (((n + 1 ) * i ) + j ) ((((n + 1 ) * i ) + j ) + 1 ) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * i ) + j ) + 1 ) ((n + 1 ) * (n + 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * i ) + j ) + 1 )) (((n + 1 ) * (n + 1 ) )) (mixed_table)) )
  **  (IntArray.full y n ys )
  **  (IntArray.full x n xs )
  **  ((( &( "stride" ) )) # Int  |-> stride)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "above" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition longest_common_sequence_safety_wit_32 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z) (j: Z)  (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH6 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH7 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))) (PreH8 : (((@Znth (@option Z)) ((((n + 1 ) * i ) + j )) (mixed_table) ((@None Z))) = (@None Z))) (PreH9 : (((@Znth (@option Z)) ((((n + 1 ) * (i - 1 ) ) + j )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + j )) (table_l) (0)))))) (PreH10 : (((@Znth (@option Z)) ((((n + 1 ) * i ) + (j - 1 ) )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * i ) + (j - 1 ) )) (table_l) (0)))))) (PreH11 : ((Znth (i - 1 ) xs 0) <> (Znth (j - 1 ) ys 0))) (PreH12 : (0 <= (i - 1 ))) (PreH13 : ((i - 1 ) < n)) (PreH14 : (0 <= (j - 1 ))) (PreH15 : ((j - 1 ) < n)) (PreH16 : (0 <= ((stride * i ) + j ))) (PreH17 : (((stride * i ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH18 : (0 <= ((stride * (i - 1 ) ) + (j - 1 ) ))) (PreH19 : (((stride * (i - 1 ) ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH20 : (0 <= ((stride * (i - 1 ) ) + j ))) (PreH21 : (((stride * (i - 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH22 : (0 <= ((stride * i ) + (j - 1 ) ))) (PreH23 : (((stride * i ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH24 : (n <= INT_MAX)) (PreH25 : (n >= INT_MIN)) (PreH26 : (j <= n)) (PreH27 : (stride = (n + 1 ))) (PreH28 : (0 <= n)) (PreH29 : (n <= 1000)) (PreH30 : (((@Zlength Z) (xs)) = n)) (PreH31 : (((@Zlength Z) (ys)) = n)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= (n + 1 ))) (PreH36 : (0 <= ((stride * i ) + j ))) (PreH37 : (((stride * i ) + j ) <= ((n + 1 ) * (n + 1 ) ))) (PreH38 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH39 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH40 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  (((( &( "table" ) ) + (((stride * (i - 1 ) ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * (i - 1 ) ) + j )) (table_l) (0)))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.mixed_seg ( &( "table" ) ) 0 (((n + 1 ) * (i - 1 ) ) + j ) ((@sublist (@option Z)) (0) ((((n + 1 ) * (i - 1 ) ) + j )) (mixed_table)) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * (i - 1 ) ) + j ) + 1 ) (((n + 1 ) * i ) + (j - 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * (i - 1 ) ) + j ) + 1 )) ((((n + 1 ) * i ) + (j - 1 ) )) (mixed_table)) )
  **  (((( &( "table" ) ) + ((((n + 1 ) * i ) + (j - 1 ) ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((n + 1 ) * i ) + (j - 1 ) )) (table_l) (0)))
  **  (IntArray.undef_seg ( &( "table" ) ) (((n + 1 ) * i ) + j ) ((((n + 1 ) * i ) + j ) + 1 ) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * i ) + j ) + 1 ) ((n + 1 ) * (n + 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * i ) + j ) + 1 )) (((n + 1 ) * (n + 1 ) )) (mixed_table)) )
  **  (IntArray.full y n ys )
  **  (IntArray.full x n xs )
  **  ((( &( "stride" ) )) # Int  |-> stride)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "above" ) )) # Int  |-> ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * (i - 1 ) ) + j )) (table_l) (0)))
  **  ((( &( "left" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  “ (((stride * i ) + (j - 1 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((stride * i ) + (j - 1 ) )) ”
.

Definition longest_common_sequence_safety_wit_33 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z) (j: Z)  (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH6 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH7 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))) (PreH8 : (((@Znth (@option Z)) ((((n + 1 ) * i ) + j )) (mixed_table) ((@None Z))) = (@None Z))) (PreH9 : (((@Znth (@option Z)) ((((n + 1 ) * (i - 1 ) ) + j )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + j )) (table_l) (0)))))) (PreH10 : (((@Znth (@option Z)) ((((n + 1 ) * i ) + (j - 1 ) )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * i ) + (j - 1 ) )) (table_l) (0)))))) (PreH11 : ((Znth (i - 1 ) xs 0) <> (Znth (j - 1 ) ys 0))) (PreH12 : (0 <= (i - 1 ))) (PreH13 : ((i - 1 ) < n)) (PreH14 : (0 <= (j - 1 ))) (PreH15 : ((j - 1 ) < n)) (PreH16 : (0 <= ((stride * i ) + j ))) (PreH17 : (((stride * i ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH18 : (0 <= ((stride * (i - 1 ) ) + (j - 1 ) ))) (PreH19 : (((stride * (i - 1 ) ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH20 : (0 <= ((stride * (i - 1 ) ) + j ))) (PreH21 : (((stride * (i - 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH22 : (0 <= ((stride * i ) + (j - 1 ) ))) (PreH23 : (((stride * i ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH24 : (n <= INT_MAX)) (PreH25 : (n >= INT_MIN)) (PreH26 : (j <= n)) (PreH27 : (stride = (n + 1 ))) (PreH28 : (0 <= n)) (PreH29 : (n <= 1000)) (PreH30 : (((@Zlength Z) (xs)) = n)) (PreH31 : (((@Zlength Z) (ys)) = n)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= (n + 1 ))) (PreH36 : (0 <= ((stride * i ) + j ))) (PreH37 : (((stride * i ) + j ) <= ((n + 1 ) * (n + 1 ) ))) (PreH38 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH39 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH40 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  (((( &( "table" ) ) + (((stride * (i - 1 ) ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * (i - 1 ) ) + j )) (table_l) (0)))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.mixed_seg ( &( "table" ) ) 0 (((n + 1 ) * (i - 1 ) ) + j ) ((@sublist (@option Z)) (0) ((((n + 1 ) * (i - 1 ) ) + j )) (mixed_table)) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * (i - 1 ) ) + j ) + 1 ) (((n + 1 ) * i ) + (j - 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * (i - 1 ) ) + j ) + 1 )) ((((n + 1 ) * i ) + (j - 1 ) )) (mixed_table)) )
  **  (((( &( "table" ) ) + ((((n + 1 ) * i ) + (j - 1 ) ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((n + 1 ) * i ) + (j - 1 ) )) (table_l) (0)))
  **  (IntArray.undef_seg ( &( "table" ) ) (((n + 1 ) * i ) + j ) ((((n + 1 ) * i ) + j ) + 1 ) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * i ) + j ) + 1 ) ((n + 1 ) * (n + 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * i ) + j ) + 1 )) (((n + 1 ) * (n + 1 ) )) (mixed_table)) )
  **  (IntArray.full y n ys )
  **  (IntArray.full x n xs )
  **  ((( &( "stride" ) )) # Int  |-> stride)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "above" ) )) # Int  |-> ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * (i - 1 ) ) + j )) (table_l) (0)))
  **  ((( &( "left" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  “ ((j - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition longest_common_sequence_safety_wit_34 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z) (j: Z)  (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH6 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH7 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))) (PreH8 : (((@Znth (@option Z)) ((((n + 1 ) * i ) + j )) (mixed_table) ((@None Z))) = (@None Z))) (PreH9 : (((@Znth (@option Z)) ((((n + 1 ) * (i - 1 ) ) + j )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + j )) (table_l) (0)))))) (PreH10 : (((@Znth (@option Z)) ((((n + 1 ) * i ) + (j - 1 ) )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * i ) + (j - 1 ) )) (table_l) (0)))))) (PreH11 : ((Znth (i - 1 ) xs 0) <> (Znth (j - 1 ) ys 0))) (PreH12 : (0 <= (i - 1 ))) (PreH13 : ((i - 1 ) < n)) (PreH14 : (0 <= (j - 1 ))) (PreH15 : ((j - 1 ) < n)) (PreH16 : (0 <= ((stride * i ) + j ))) (PreH17 : (((stride * i ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH18 : (0 <= ((stride * (i - 1 ) ) + (j - 1 ) ))) (PreH19 : (((stride * (i - 1 ) ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH20 : (0 <= ((stride * (i - 1 ) ) + j ))) (PreH21 : (((stride * (i - 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH22 : (0 <= ((stride * i ) + (j - 1 ) ))) (PreH23 : (((stride * i ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH24 : (n <= INT_MAX)) (PreH25 : (n >= INT_MIN)) (PreH26 : (j <= n)) (PreH27 : (stride = (n + 1 ))) (PreH28 : (0 <= n)) (PreH29 : (n <= 1000)) (PreH30 : (((@Zlength Z) (xs)) = n)) (PreH31 : (((@Zlength Z) (ys)) = n)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= (n + 1 ))) (PreH36 : (0 <= ((stride * i ) + j ))) (PreH37 : (((stride * i ) + j ) <= ((n + 1 ) * (n + 1 ) ))) (PreH38 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH39 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH40 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  (((( &( "table" ) ) + (((stride * (i - 1 ) ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * (i - 1 ) ) + j )) (table_l) (0)))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.mixed_seg ( &( "table" ) ) 0 (((n + 1 ) * (i - 1 ) ) + j ) ((@sublist (@option Z)) (0) ((((n + 1 ) * (i - 1 ) ) + j )) (mixed_table)) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * (i - 1 ) ) + j ) + 1 ) (((n + 1 ) * i ) + (j - 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * (i - 1 ) ) + j ) + 1 )) ((((n + 1 ) * i ) + (j - 1 ) )) (mixed_table)) )
  **  (((( &( "table" ) ) + ((((n + 1 ) * i ) + (j - 1 ) ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((n + 1 ) * i ) + (j - 1 ) )) (table_l) (0)))
  **  (IntArray.undef_seg ( &( "table" ) ) (((n + 1 ) * i ) + j ) ((((n + 1 ) * i ) + j ) + 1 ) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * i ) + j ) + 1 ) ((n + 1 ) * (n + 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * i ) + j ) + 1 )) (((n + 1 ) * (n + 1 ) )) (mixed_table)) )
  **  (IntArray.full y n ys )
  **  (IntArray.full x n xs )
  **  ((( &( "stride" ) )) # Int  |-> stride)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "above" ) )) # Int  |-> ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * (i - 1 ) ) + j )) (table_l) (0)))
  **  ((( &( "left" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  “ ((stride * i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (stride * i )) ”
.

Definition longest_common_sequence_safety_wit_35 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z) (j: Z)  (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH6 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH7 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))) (PreH8 : (((@Znth (@option Z)) ((((n + 1 ) * i ) + j )) (mixed_table) ((@None Z))) = (@None Z))) (PreH9 : (((@Znth (@option Z)) ((((n + 1 ) * (i - 1 ) ) + j )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + j )) (table_l) (0)))))) (PreH10 : (((@Znth (@option Z)) ((((n + 1 ) * i ) + (j - 1 ) )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * i ) + (j - 1 ) )) (table_l) (0)))))) (PreH11 : ((Znth (i - 1 ) xs 0) <> (Znth (j - 1 ) ys 0))) (PreH12 : (0 <= (i - 1 ))) (PreH13 : ((i - 1 ) < n)) (PreH14 : (0 <= (j - 1 ))) (PreH15 : ((j - 1 ) < n)) (PreH16 : (0 <= ((stride * i ) + j ))) (PreH17 : (((stride * i ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH18 : (0 <= ((stride * (i - 1 ) ) + (j - 1 ) ))) (PreH19 : (((stride * (i - 1 ) ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH20 : (0 <= ((stride * (i - 1 ) ) + j ))) (PreH21 : (((stride * (i - 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH22 : (0 <= ((stride * i ) + (j - 1 ) ))) (PreH23 : (((stride * i ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH24 : (n <= INT_MAX)) (PreH25 : (n >= INT_MIN)) (PreH26 : (j <= n)) (PreH27 : (stride = (n + 1 ))) (PreH28 : (0 <= n)) (PreH29 : (n <= 1000)) (PreH30 : (((@Zlength Z) (xs)) = n)) (PreH31 : (((@Zlength Z) (ys)) = n)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= (n + 1 ))) (PreH36 : (0 <= ((stride * i ) + j ))) (PreH37 : (((stride * i ) + j ) <= ((n + 1 ) * (n + 1 ) ))) (PreH38 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH39 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH40 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  (((( &( "table" ) ) + (((stride * (i - 1 ) ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * (i - 1 ) ) + j )) (table_l) (0)))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.mixed_seg ( &( "table" ) ) 0 (((n + 1 ) * (i - 1 ) ) + j ) ((@sublist (@option Z)) (0) ((((n + 1 ) * (i - 1 ) ) + j )) (mixed_table)) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * (i - 1 ) ) + j ) + 1 ) (((n + 1 ) * i ) + (j - 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * (i - 1 ) ) + j ) + 1 )) ((((n + 1 ) * i ) + (j - 1 ) )) (mixed_table)) )
  **  (((( &( "table" ) ) + ((((n + 1 ) * i ) + (j - 1 ) ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((n + 1 ) * i ) + (j - 1 ) )) (table_l) (0)))
  **  (IntArray.undef_seg ( &( "table" ) ) (((n + 1 ) * i ) + j ) ((((n + 1 ) * i ) + j ) + 1 ) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * i ) + j ) + 1 ) ((n + 1 ) * (n + 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * i ) + j ) + 1 )) (((n + 1 ) * (n + 1 ) )) (mixed_table)) )
  **  (IntArray.full y n ys )
  **  (IntArray.full x n xs )
  **  ((( &( "stride" ) )) # Int  |-> stride)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "above" ) )) # Int  |-> ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * (i - 1 ) ) + j )) (table_l) (0)))
  **  ((( &( "left" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition longest_common_sequence_safety_wit_36 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z) (j: Z)  (PreH1 : (((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * (i - 1 ) ) + j )) (table_l) (0)) >= ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * i ) + (j - 1 ) )) (table_l) (0)))) (PreH2 : (1 <= i)) (PreH3 : (i <= n)) (PreH4 : (1 <= j)) (PreH5 : (j <= n)) (PreH6 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH7 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH8 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))) (PreH9 : (((@Znth (@option Z)) ((((n + 1 ) * i ) + j )) (mixed_table) ((@None Z))) = (@None Z))) (PreH10 : (((@Znth (@option Z)) ((((n + 1 ) * (i - 1 ) ) + j )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + j )) (table_l) (0)))))) (PreH11 : (((@Znth (@option Z)) ((((n + 1 ) * i ) + (j - 1 ) )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * i ) + (j - 1 ) )) (table_l) (0)))))) (PreH12 : ((Znth (i - 1 ) xs 0) <> (Znth (j - 1 ) ys 0))) (PreH13 : (0 <= (i - 1 ))) (PreH14 : ((i - 1 ) < n)) (PreH15 : (0 <= (j - 1 ))) (PreH16 : ((j - 1 ) < n)) (PreH17 : (0 <= ((stride * i ) + j ))) (PreH18 : (((stride * i ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH19 : (0 <= ((stride * (i - 1 ) ) + (j - 1 ) ))) (PreH20 : (((stride * (i - 1 ) ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH21 : (0 <= ((stride * (i - 1 ) ) + j ))) (PreH22 : (((stride * (i - 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH23 : (0 <= ((stride * i ) + (j - 1 ) ))) (PreH24 : (((stride * i ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH25 : (n <= INT_MAX)) (PreH26 : (n >= INT_MIN)) (PreH27 : (j <= n)) (PreH28 : (stride = (n + 1 ))) (PreH29 : (0 <= n)) (PreH30 : (n <= 1000)) (PreH31 : (((@Zlength Z) (xs)) = n)) (PreH32 : (((@Zlength Z) (ys)) = n)) (PreH33 : (1 <= i)) (PreH34 : (i <= n)) (PreH35 : (1 <= j)) (PreH36 : (j <= (n + 1 ))) (PreH37 : (0 <= ((stride * i ) + j ))) (PreH38 : (((stride * i ) + j ) <= ((n + 1 ) * (n + 1 ) ))) (PreH39 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH40 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH41 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  (((( &( "table" ) ) + (((stride * i ) + (j - 1 ) ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * i ) + (j - 1 ) )) (table_l) (0)))
  **  (((( &( "table" ) ) + (((stride * (i - 1 ) ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * (i - 1 ) ) + j )) (table_l) (0)))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.mixed_seg ( &( "table" ) ) 0 (((n + 1 ) * (i - 1 ) ) + j ) ((@sublist (@option Z)) (0) ((((n + 1 ) * (i - 1 ) ) + j )) (mixed_table)) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * (i - 1 ) ) + j ) + 1 ) (((n + 1 ) * i ) + (j - 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * (i - 1 ) ) + j ) + 1 )) ((((n + 1 ) * i ) + (j - 1 ) )) (mixed_table)) )
  **  (IntArray.undef_seg ( &( "table" ) ) (((n + 1 ) * i ) + j ) ((((n + 1 ) * i ) + j ) + 1 ) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * i ) + j ) + 1 ) ((n + 1 ) * (n + 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * i ) + j ) + 1 )) (((n + 1 ) * (n + 1 ) )) (mixed_table)) )
  **  (IntArray.full y n ys )
  **  (IntArray.full x n xs )
  **  ((( &( "stride" ) )) # Int  |-> stride)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "above" ) )) # Int  |-> ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * (i - 1 ) ) + j )) (table_l) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * i ) + (j - 1 ) )) (table_l) (0)))
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  “ (((stride * i ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((stride * i ) + j )) ”
.

Definition longest_common_sequence_safety_wit_37 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z) (j: Z)  (PreH1 : (((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * (i - 1 ) ) + j )) (table_l) (0)) >= ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * i ) + (j - 1 ) )) (table_l) (0)))) (PreH2 : (1 <= i)) (PreH3 : (i <= n)) (PreH4 : (1 <= j)) (PreH5 : (j <= n)) (PreH6 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH7 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH8 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))) (PreH9 : (((@Znth (@option Z)) ((((n + 1 ) * i ) + j )) (mixed_table) ((@None Z))) = (@None Z))) (PreH10 : (((@Znth (@option Z)) ((((n + 1 ) * (i - 1 ) ) + j )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + j )) (table_l) (0)))))) (PreH11 : (((@Znth (@option Z)) ((((n + 1 ) * i ) + (j - 1 ) )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * i ) + (j - 1 ) )) (table_l) (0)))))) (PreH12 : ((Znth (i - 1 ) xs 0) <> (Znth (j - 1 ) ys 0))) (PreH13 : (0 <= (i - 1 ))) (PreH14 : ((i - 1 ) < n)) (PreH15 : (0 <= (j - 1 ))) (PreH16 : ((j - 1 ) < n)) (PreH17 : (0 <= ((stride * i ) + j ))) (PreH18 : (((stride * i ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH19 : (0 <= ((stride * (i - 1 ) ) + (j - 1 ) ))) (PreH20 : (((stride * (i - 1 ) ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH21 : (0 <= ((stride * (i - 1 ) ) + j ))) (PreH22 : (((stride * (i - 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH23 : (0 <= ((stride * i ) + (j - 1 ) ))) (PreH24 : (((stride * i ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH25 : (n <= INT_MAX)) (PreH26 : (n >= INT_MIN)) (PreH27 : (j <= n)) (PreH28 : (stride = (n + 1 ))) (PreH29 : (0 <= n)) (PreH30 : (n <= 1000)) (PreH31 : (((@Zlength Z) (xs)) = n)) (PreH32 : (((@Zlength Z) (ys)) = n)) (PreH33 : (1 <= i)) (PreH34 : (i <= n)) (PreH35 : (1 <= j)) (PreH36 : (j <= (n + 1 ))) (PreH37 : (0 <= ((stride * i ) + j ))) (PreH38 : (((stride * i ) + j ) <= ((n + 1 ) * (n + 1 ) ))) (PreH39 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH40 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH41 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  (((( &( "table" ) ) + (((stride * i ) + (j - 1 ) ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * i ) + (j - 1 ) )) (table_l) (0)))
  **  (((( &( "table" ) ) + (((stride * (i - 1 ) ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * (i - 1 ) ) + j )) (table_l) (0)))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.mixed_seg ( &( "table" ) ) 0 (((n + 1 ) * (i - 1 ) ) + j ) ((@sublist (@option Z)) (0) ((((n + 1 ) * (i - 1 ) ) + j )) (mixed_table)) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * (i - 1 ) ) + j ) + 1 ) (((n + 1 ) * i ) + (j - 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * (i - 1 ) ) + j ) + 1 )) ((((n + 1 ) * i ) + (j - 1 ) )) (mixed_table)) )
  **  (IntArray.undef_seg ( &( "table" ) ) (((n + 1 ) * i ) + j ) ((((n + 1 ) * i ) + j ) + 1 ) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * i ) + j ) + 1 ) ((n + 1 ) * (n + 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * i ) + j ) + 1 )) (((n + 1 ) * (n + 1 ) )) (mixed_table)) )
  **  (IntArray.full y n ys )
  **  (IntArray.full x n xs )
  **  ((( &( "stride" ) )) # Int  |-> stride)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "above" ) )) # Int  |-> ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * (i - 1 ) ) + j )) (table_l) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * i ) + (j - 1 ) )) (table_l) (0)))
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  “ ((stride * i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (stride * i )) ”
.

Definition longest_common_sequence_safety_wit_38 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z) (j: Z)  (PreH1 : (((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * (i - 1 ) ) + j )) (table_l) (0)) < ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * i ) + (j - 1 ) )) (table_l) (0)))) (PreH2 : (1 <= i)) (PreH3 : (i <= n)) (PreH4 : (1 <= j)) (PreH5 : (j <= n)) (PreH6 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH7 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH8 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))) (PreH9 : (((@Znth (@option Z)) ((((n + 1 ) * i ) + j )) (mixed_table) ((@None Z))) = (@None Z))) (PreH10 : (((@Znth (@option Z)) ((((n + 1 ) * (i - 1 ) ) + j )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + j )) (table_l) (0)))))) (PreH11 : (((@Znth (@option Z)) ((((n + 1 ) * i ) + (j - 1 ) )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * i ) + (j - 1 ) )) (table_l) (0)))))) (PreH12 : ((Znth (i - 1 ) xs 0) <> (Znth (j - 1 ) ys 0))) (PreH13 : (0 <= (i - 1 ))) (PreH14 : ((i - 1 ) < n)) (PreH15 : (0 <= (j - 1 ))) (PreH16 : ((j - 1 ) < n)) (PreH17 : (0 <= ((stride * i ) + j ))) (PreH18 : (((stride * i ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH19 : (0 <= ((stride * (i - 1 ) ) + (j - 1 ) ))) (PreH20 : (((stride * (i - 1 ) ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH21 : (0 <= ((stride * (i - 1 ) ) + j ))) (PreH22 : (((stride * (i - 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH23 : (0 <= ((stride * i ) + (j - 1 ) ))) (PreH24 : (((stride * i ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH25 : (n <= INT_MAX)) (PreH26 : (n >= INT_MIN)) (PreH27 : (j <= n)) (PreH28 : (stride = (n + 1 ))) (PreH29 : (0 <= n)) (PreH30 : (n <= 1000)) (PreH31 : (((@Zlength Z) (xs)) = n)) (PreH32 : (((@Zlength Z) (ys)) = n)) (PreH33 : (1 <= i)) (PreH34 : (i <= n)) (PreH35 : (1 <= j)) (PreH36 : (j <= (n + 1 ))) (PreH37 : (0 <= ((stride * i ) + j ))) (PreH38 : (((stride * i ) + j ) <= ((n + 1 ) * (n + 1 ) ))) (PreH39 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH40 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH41 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  (((( &( "table" ) ) + (((stride * i ) + (j - 1 ) ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * i ) + (j - 1 ) )) (table_l) (0)))
  **  (((( &( "table" ) ) + (((stride * (i - 1 ) ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * (i - 1 ) ) + j )) (table_l) (0)))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.mixed_seg ( &( "table" ) ) 0 (((n + 1 ) * (i - 1 ) ) + j ) ((@sublist (@option Z)) (0) ((((n + 1 ) * (i - 1 ) ) + j )) (mixed_table)) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * (i - 1 ) ) + j ) + 1 ) (((n + 1 ) * i ) + (j - 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * (i - 1 ) ) + j ) + 1 )) ((((n + 1 ) * i ) + (j - 1 ) )) (mixed_table)) )
  **  (IntArray.undef_seg ( &( "table" ) ) (((n + 1 ) * i ) + j ) ((((n + 1 ) * i ) + j ) + 1 ) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * i ) + j ) + 1 ) ((n + 1 ) * (n + 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * i ) + j ) + 1 )) (((n + 1 ) * (n + 1 ) )) (mixed_table)) )
  **  (IntArray.full y n ys )
  **  (IntArray.full x n xs )
  **  ((( &( "stride" ) )) # Int  |-> stride)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "above" ) )) # Int  |-> ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * (i - 1 ) ) + j )) (table_l) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * i ) + (j - 1 ) )) (table_l) (0)))
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  “ (((stride * i ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((stride * i ) + j )) ”
.

Definition longest_common_sequence_safety_wit_39 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z) (j: Z)  (PreH1 : (((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * (i - 1 ) ) + j )) (table_l) (0)) < ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * i ) + (j - 1 ) )) (table_l) (0)))) (PreH2 : (1 <= i)) (PreH3 : (i <= n)) (PreH4 : (1 <= j)) (PreH5 : (j <= n)) (PreH6 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH7 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH8 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))) (PreH9 : (((@Znth (@option Z)) ((((n + 1 ) * i ) + j )) (mixed_table) ((@None Z))) = (@None Z))) (PreH10 : (((@Znth (@option Z)) ((((n + 1 ) * (i - 1 ) ) + j )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + j )) (table_l) (0)))))) (PreH11 : (((@Znth (@option Z)) ((((n + 1 ) * i ) + (j - 1 ) )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * i ) + (j - 1 ) )) (table_l) (0)))))) (PreH12 : ((Znth (i - 1 ) xs 0) <> (Znth (j - 1 ) ys 0))) (PreH13 : (0 <= (i - 1 ))) (PreH14 : ((i - 1 ) < n)) (PreH15 : (0 <= (j - 1 ))) (PreH16 : ((j - 1 ) < n)) (PreH17 : (0 <= ((stride * i ) + j ))) (PreH18 : (((stride * i ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH19 : (0 <= ((stride * (i - 1 ) ) + (j - 1 ) ))) (PreH20 : (((stride * (i - 1 ) ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH21 : (0 <= ((stride * (i - 1 ) ) + j ))) (PreH22 : (((stride * (i - 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH23 : (0 <= ((stride * i ) + (j - 1 ) ))) (PreH24 : (((stride * i ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH25 : (n <= INT_MAX)) (PreH26 : (n >= INT_MIN)) (PreH27 : (j <= n)) (PreH28 : (stride = (n + 1 ))) (PreH29 : (0 <= n)) (PreH30 : (n <= 1000)) (PreH31 : (((@Zlength Z) (xs)) = n)) (PreH32 : (((@Zlength Z) (ys)) = n)) (PreH33 : (1 <= i)) (PreH34 : (i <= n)) (PreH35 : (1 <= j)) (PreH36 : (j <= (n + 1 ))) (PreH37 : (0 <= ((stride * i ) + j ))) (PreH38 : (((stride * i ) + j ) <= ((n + 1 ) * (n + 1 ) ))) (PreH39 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH40 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH41 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  (((( &( "table" ) ) + (((stride * i ) + (j - 1 ) ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * i ) + (j - 1 ) )) (table_l) (0)))
  **  (((( &( "table" ) ) + (((stride * (i - 1 ) ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * (i - 1 ) ) + j )) (table_l) (0)))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.mixed_seg ( &( "table" ) ) 0 (((n + 1 ) * (i - 1 ) ) + j ) ((@sublist (@option Z)) (0) ((((n + 1 ) * (i - 1 ) ) + j )) (mixed_table)) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * (i - 1 ) ) + j ) + 1 ) (((n + 1 ) * i ) + (j - 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * (i - 1 ) ) + j ) + 1 )) ((((n + 1 ) * i ) + (j - 1 ) )) (mixed_table)) )
  **  (IntArray.undef_seg ( &( "table" ) ) (((n + 1 ) * i ) + j ) ((((n + 1 ) * i ) + j ) + 1 ) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * i ) + j ) + 1 ) ((n + 1 ) * (n + 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * i ) + j ) + 1 )) (((n + 1 ) * (n + 1 ) )) (mixed_table)) )
  **  (IntArray.full y n ys )
  **  (IntArray.full x n xs )
  **  ((( &( "stride" ) )) # Int  |-> stride)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "above" ) )) # Int  |-> ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * (i - 1 ) ) + j )) (table_l) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * i ) + (j - 1 ) )) (table_l) (0)))
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  “ ((stride * i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (stride * i )) ”
.

Definition longest_common_sequence_safety_wit_40 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z) (j: Z)  (PreH1 : (stride = (n + 1 ))) (PreH2 : (0 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Z) (xs)) = n)) (PreH5 : (((@Zlength Z) (ys)) = n)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= n)) (PreH10 : (1 <= (j + 1 ))) (PreH11 : ((j + 1 ) <= (n + 1 ))) (PreH12 : (0 <= ((stride * i ) + (j + 1 ) ))) (PreH13 : (((stride * i ) + (j + 1 ) ) <= ((n + 1 ) * (n + 1 ) ))) (PreH14 : (LCSNRowProgress xs ys mixed_table table_l n i (j + 1 ) )) (PreH15 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH16 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "stride" ) )) # Int  |-> stride)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) mixed_table )
  **  ((( &( "above" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition longest_common_sequence_safety_wit_41 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z) (j: Z)  (PreH1 : (stride = (n + 1 ))) (PreH2 : (0 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Z) (xs)) = n)) (PreH5 : (((@Zlength Z) (ys)) = n)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= n)) (PreH10 : (1 <= (j + 1 ))) (PreH11 : ((j + 1 ) <= (n + 1 ))) (PreH12 : (0 <= ((stride * i ) + (j + 1 ) ))) (PreH13 : (((stride * i ) + (j + 1 ) ) <= ((n + 1 ) * (n + 1 ) ))) (PreH14 : (LCSNRowProgress xs ys mixed_table table_l n i (j + 1 ) )) (PreH15 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH16 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "stride" ) )) # Int  |-> stride)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) mixed_table )
  **  ((( &( "above" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition longest_common_sequence_safety_wit_42 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z) (j: Z)  (PreH1 : (j > n)) (PreH2 : (stride = (n + 1 ))) (PreH3 : (0 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (xs)) = n)) (PreH6 : (((@Zlength Z) (ys)) = n)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= (n + 1 ))) (PreH11 : (0 <= ((stride * i ) + j ))) (PreH12 : (((stride * i ) + j ) <= ((n + 1 ) * (n + 1 ) ))) (PreH13 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH14 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH15 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "stride" ) )) # Int  |-> stride)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) mixed_table )
  **  ((( &( "above" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition longest_common_sequence_safety_wit_43 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z) (j: Z)  (PreH1 : (j > n)) (PreH2 : (stride = (n + 1 ))) (PreH3 : (0 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (xs)) = n)) (PreH6 : (((@Zlength Z) (ys)) = n)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= (n + 1 ))) (PreH11 : (0 <= ((stride * i ) + j ))) (PreH12 : (((stride * i ) + j ) <= ((n + 1 ) * (n + 1 ) ))) (PreH13 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH14 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH15 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "stride" ) )) # Int  |-> stride)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) mixed_table )
  **  ((( &( "above" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition longest_common_sequence_safety_wit_44 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z)  (PreH1 : (stride = (n + 1 ))) (PreH2 : (0 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Z) (xs)) = n)) (PreH5 : (((@Zlength Z) (ys)) = n)) (PreH6 : (LCSNRowsProgress xs ys mixed_table table_l n (n + 1 ) )) (PreH7 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH8 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))) (PreH9 : (LCSNTableResult xs ys n table_l )) (PreH10 : (0 <= ((stride * n ) + n ))) (PreH11 : (((stride * n ) + n ) < ((n + 1 ) * (n + 1 ) ))),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "stride" ) )) # Int  |-> stride)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) table_l )
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "above" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  “ (((stride * n ) + n ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((stride * n ) + n )) ”
.

Definition longest_common_sequence_safety_wit_45 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z)  (PreH1 : (stride = (n + 1 ))) (PreH2 : (0 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Z) (xs)) = n)) (PreH5 : (((@Zlength Z) (ys)) = n)) (PreH6 : (LCSNRowsProgress xs ys mixed_table table_l n (n + 1 ) )) (PreH7 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH8 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))) (PreH9 : (LCSNTableResult xs ys n table_l )) (PreH10 : (0 <= ((stride * n ) + n ))) (PreH11 : (((stride * n ) + n ) < ((n + 1 ) * (n + 1 ) ))),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "stride" ) )) # Int  |-> stride)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) table_l )
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "above" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  “ ((stride * n ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (stride * n )) ”
.

Definition longest_common_sequence_entail_wit_1 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (((@Zlength Z) (xs)) = n)) (PreH4 : (((@Zlength Z) (ys)) = n)),
  (IntArray.undef_full ( &( "table" ) ) 1002001 )
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
|--
  EX (mixed_table: (@list (@option Z)))  (table_l: (@list Z)) ,
  “ ((n + 1 ) = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (xs)) = n) ”
  &&  “ (((@Zlength Z) (ys)) = n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (n + 1 )) ”
  &&  “ (0 <= ((n + 1 ) * 0 )) ”
  &&  “ (((n + 1 ) * 0 ) <= ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (LCSNColumnProgress mixed_table table_l n 0 ) ”
  &&  “ (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) mixed_table )
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (((@Zlength Z) (xs)) = n)) (PreH4 : (((@Zlength Z) (ys)) = n)),
  (IntArray.undef_full ( &( "table" ) ) 1002001 )
|--
  EX (mixed_table: (@list (@option Z)))  (table_l: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (xs)) = n) ”
  &&  “ (((@Zlength Z) (ys)) = n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (n + 1 )) ”
  &&  “ (0 <= ((n + 1 ) * 0 )) ”
  &&  “ (((n + 1 ) * 0 ) <= ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (LCSNColumnProgress mixed_table table_l n 0 ) ”
  &&  “ (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) mixed_table )
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
).

Definition longest_common_sequence_entail_wit_2 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z)  (PreH1 : (i <= n)) (PreH2 : (stride = (n + 1 ))) (PreH3 : (0 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (xs)) = n)) (PreH6 : (((@Zlength Z) (ys)) = n)) (PreH7 : (0 <= i)) (PreH8 : (i <= (n + 1 ))) (PreH9 : (0 <= (stride * i ))) (PreH10 : ((stride * i ) <= ((n + 1 ) * (n + 1 ) ))) (PreH11 : (LCSNColumnProgress mixed_table table_l n i )) (PreH12 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH13 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "stride" ) )) # Int  |-> stride)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) mixed_table )
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "above" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  “ (0 <= (stride * i )) ”
  &&  “ ((stride * i ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (i <= n) ”
  &&  “ (stride = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (xs)) = n) ”
  &&  “ (((@Zlength Z) (ys)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n + 1 )) ”
  &&  “ (0 <= (stride * i )) ”
  &&  “ ((stride * i ) <= ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (LCSNColumnProgress mixed_table table_l n i ) ”
  &&  “ (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  ((( &( "stride" ) )) # Int  |-> stride)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) mixed_table )
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "above" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z)  (PreH1 : (i <= INT_MAX)) (PreH2 : (stride <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (i >= INT_MIN)) (PreH5 : (stride >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (i <= n)) (PreH8 : (stride = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (((@Zlength Z) (xs)) = n)) (PreH12 : (((@Zlength Z) (ys)) = n)) (PreH13 : (0 <= i)) (PreH14 : (i <= (n + 1 ))) (PreH15 : (0 <= (stride * i ))) (PreH16 : ((stride * i ) <= ((n + 1 ) * (n + 1 ) ))) (PreH17 : (LCSNColumnProgress mixed_table table_l n i )) (PreH18 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH19 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  TT && emp 
|--
  “ (((n + 1 ) * i ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  emp
).

Definition longest_common_sequence_entail_wit_2_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z)  (PreH1 : (i <= INT_MAX)) (PreH2 : (stride <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (i >= INT_MIN)) (PreH5 : (stride >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (i <= n)) (PreH8 : (stride = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (((@Zlength Z) (xs)) = n)) (PreH12 : (((@Zlength Z) (ys)) = n)) (PreH13 : (0 <= i)) (PreH14 : (i <= (n + 1 ))) (PreH15 : (0 <= (stride * i ))) (PreH16 : ((stride * i ) <= ((n + 1 ) * (n + 1 ) ))) (PreH17 : (LCSNColumnProgress mixed_table table_l n i )) (PreH18 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH19 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  (((n + 1 ) * i ) < ((n + 1 ) * (n + 1 ) ))
.

Definition longest_common_sequence_entail_wit_3 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z)  (PreH1 : (0 <= (stride * i ))) (PreH2 : ((stride * i ) < ((n + 1 ) * (n + 1 ) ))) (PreH3 : (n <= INT_MAX)) (PreH4 : (n >= INT_MIN)) (PreH5 : (i <= n)) (PreH6 : (stride = (n + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (((@Zlength Z) (xs)) = n)) (PreH10 : (((@Zlength Z) (ys)) = n)) (PreH11 : (0 <= i)) (PreH12 : (i <= (n + 1 ))) (PreH13 : (0 <= (stride * i ))) (PreH14 : ((stride * i ) <= ((n + 1 ) * (n + 1 ) ))) (PreH15 : (LCSNColumnProgress mixed_table table_l n i )) (PreH16 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH17 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) ((@replace_Znth (@option Z)) ((stride * i )) (((@Some Z) (0))) (mixed_table)) )
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  EX (mixed_table_2: (@list (@option Z)))  (table_l_2: (@list Z)) ,
  “ (stride = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (xs)) = n) ”
  &&  “ (((@Zlength Z) (ys)) = n) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (n + 1 )) ”
  &&  “ (0 <= (stride * (i + 1 ) )) ”
  &&  “ ((stride * (i + 1 ) ) <= ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (LCSNColumnProgress mixed_table_2 table_l_2 n (i + 1 ) ) ”
  &&  “ (((@Zlength (@option Z)) (mixed_table_2)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (((@Zlength Z) (table_l_2)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) mixed_table_2 )
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z)  (PreH1 : (0 <= (stride * i ))) (PreH2 : ((stride * i ) < ((n + 1 ) * (n + 1 ) ))) (PreH3 : (n <= INT_MAX)) (PreH4 : (n >= INT_MIN)) (PreH5 : (i <= n)) (PreH6 : (stride = (n + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (((@Zlength Z) (xs)) = n)) (PreH10 : (((@Zlength Z) (ys)) = n)) (PreH11 : (0 <= i)) (PreH12 : (i <= (n + 1 ))) (PreH13 : (0 <= (stride * i ))) (PreH14 : ((stride * i ) <= ((n + 1 ) * (n + 1 ) ))) (PreH15 : (LCSNColumnProgress mixed_table table_l n i )) (PreH16 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH17 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  TT && emp 
|--
  EX (table_l_2: (@list Z)) ,
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (((@Zlength Z) (xs)) + 1 )) ”
  &&  “ (0 <= ((((@Zlength Z) (xs)) + 1 ) * (i + 1 ) )) ”
  &&  “ (((((@Zlength Z) (xs)) + 1 ) * (i + 1 ) ) <= ((((@Zlength Z) (xs)) + 1 ) * (((@Zlength Z) (xs)) + 1 ) )) ”
  &&  “ (LCSNColumnProgress ((@replace_Znth (@option Z)) (((((@Zlength Z) (xs)) + 1 ) * i )) (((@Some Z) (0))) (mixed_table)) table_l_2 ((@Zlength Z) (xs)) (i + 1 ) ) ”
  &&  “ (((@Zlength (@option Z)) (((@replace_Znth (@option Z)) (((((@Zlength Z) (xs)) + 1 ) * i )) (((@Some Z) (0))) (mixed_table)))) = ((((@Zlength Z) (xs)) + 1 ) * (((@Zlength Z) (xs)) + 1 ) )) ”
  &&  “ (((@Zlength Z) (table_l_2)) = ((((@Zlength Z) (xs)) + 1 ) * (((@Zlength Z) (xs)) + 1 ) )) ”
  &&  emp
).

Definition longest_common_sequence_entail_wit_4 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z)  (PreH1 : (i > n)) (PreH2 : (stride = (n + 1 ))) (PreH3 : (0 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (xs)) = n)) (PreH6 : (((@Zlength Z) (ys)) = n)) (PreH7 : (0 <= i)) (PreH8 : (i <= (n + 1 ))) (PreH9 : (0 <= (stride * i ))) (PreH10 : ((stride * i ) <= ((n + 1 ) * (n + 1 ) ))) (PreH11 : (LCSNColumnProgress mixed_table table_l n i )) (PreH12 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH13 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) mixed_table )
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  EX (mixed_table_2: (@list (@option Z)))  (table_l_2: (@list Z)) ,
  “ (stride = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (xs)) = n) ”
  &&  “ (((@Zlength Z) (ys)) = n) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (n + 1 )) ”
  &&  “ (LCSNBoundaryProgress mixed_table_2 table_l_2 n 1 ) ”
  &&  “ (((@Zlength (@option Z)) (mixed_table_2)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (((@Zlength Z) (table_l_2)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) mixed_table_2 )
  **  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z)  (PreH1 : (i > n)) (PreH2 : (stride = (n + 1 ))) (PreH3 : (0 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (xs)) = n)) (PreH6 : (((@Zlength Z) (ys)) = n)) (PreH7 : (0 <= i)) (PreH8 : (i <= (n + 1 ))) (PreH9 : (0 <= (stride * i ))) (PreH10 : ((stride * i ) <= ((n + 1 ) * (n + 1 ) ))) (PreH11 : (LCSNColumnProgress mixed_table table_l n i )) (PreH12 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH13 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  TT && emp 
|--
  EX (table_l_2: (@list Z)) ,
  “ (1 <= 1) ”
  &&  “ (1 <= (((@Zlength Z) (xs)) + 1 )) ”
  &&  “ (LCSNBoundaryProgress mixed_table table_l_2 ((@Zlength Z) (xs)) 1 ) ”
  &&  “ (((@Zlength Z) (table_l_2)) = ((((@Zlength Z) (xs)) + 1 ) * (((@Zlength Z) (xs)) + 1 ) )) ”
  &&  emp
).

Definition longest_common_sequence_entail_wit_5 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (j: Z)  (PreH1 : (j <= n)) (PreH2 : (stride = (n + 1 ))) (PreH3 : (0 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (xs)) = n)) (PreH6 : (((@Zlength Z) (ys)) = n)) (PreH7 : (1 <= j)) (PreH8 : (j <= (n + 1 ))) (PreH9 : (LCSNBoundaryProgress mixed_table table_l n j )) (PreH10 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH11 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) ((@replace_Znth (@option Z)) (j) (((@Some Z) (0))) (mixed_table)) )
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  EX (mixed_table_2: (@list (@option Z)))  (table_l_2: (@list Z)) ,
  “ (stride = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (xs)) = n) ”
  &&  “ (((@Zlength Z) (ys)) = n) ”
  &&  “ (1 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= (n + 1 )) ”
  &&  “ (LCSNBoundaryProgress mixed_table_2 table_l_2 n (j + 1 ) ) ”
  &&  “ (((@Zlength (@option Z)) (mixed_table_2)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (((@Zlength Z) (table_l_2)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) mixed_table_2 )
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (j: Z)  (PreH1 : (j <= n)) (PreH2 : (stride = (n + 1 ))) (PreH3 : (0 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (xs)) = n)) (PreH6 : (((@Zlength Z) (ys)) = n)) (PreH7 : (1 <= j)) (PreH8 : (j <= (n + 1 ))) (PreH9 : (LCSNBoundaryProgress mixed_table table_l n j )) (PreH10 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH11 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  TT && emp 
|--
  EX (table_l_2: (@list Z)) ,
  “ (1 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= (((@Zlength Z) (xs)) + 1 )) ”
  &&  “ (LCSNBoundaryProgress ((@replace_Znth (@option Z)) (j) (((@Some Z) (0))) (mixed_table)) table_l_2 ((@Zlength Z) (xs)) (j + 1 ) ) ”
  &&  “ (((@Zlength (@option Z)) (((@replace_Znth (@option Z)) (j) (((@Some Z) (0))) (mixed_table)))) = ((((@Zlength Z) (xs)) + 1 ) * (((@Zlength Z) (xs)) + 1 ) )) ”
  &&  “ (((@Zlength Z) (table_l_2)) = ((((@Zlength Z) (xs)) + 1 ) * (((@Zlength Z) (xs)) + 1 ) )) ”
  &&  emp
).

Definition longest_common_sequence_entail_wit_6 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (j: Z)  (PreH1 : (j > n)) (PreH2 : (stride = (n + 1 ))) (PreH3 : (0 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (xs)) = n)) (PreH6 : (((@Zlength Z) (ys)) = n)) (PreH7 : (1 <= j)) (PreH8 : (j <= (n + 1 ))) (PreH9 : (LCSNBoundaryProgress mixed_table table_l n j )) (PreH10 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH11 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) mixed_table )
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  EX (mixed_table_2: (@list (@option Z)))  (table_l_2: (@list Z)) ,
  “ (stride = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (xs)) = n) ”
  &&  “ (((@Zlength Z) (ys)) = n) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (n + 1 )) ”
  &&  “ (0 <= (stride * 1 )) ”
  &&  “ ((stride * 1 ) <= ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (LCSNRowsProgress xs ys mixed_table_2 table_l_2 n 1 ) ”
  &&  “ (((@Zlength (@option Z)) (mixed_table_2)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (((@Zlength Z) (table_l_2)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) mixed_table_2 )
  **  ((( &( "j" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (j: Z)  (PreH1 : (j > n)) (PreH2 : (stride = (n + 1 ))) (PreH3 : (0 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (xs)) = n)) (PreH6 : (((@Zlength Z) (ys)) = n)) (PreH7 : (1 <= j)) (PreH8 : (j <= (n + 1 ))) (PreH9 : (LCSNBoundaryProgress mixed_table table_l n j )) (PreH10 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH11 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  TT && emp 
|--
  EX (table_l_2: (@list Z)) ,
  “ (1 <= 1) ”
  &&  “ (1 <= (((@Zlength Z) (xs)) + 1 )) ”
  &&  “ (0 <= ((((@Zlength Z) (xs)) + 1 ) * 1 )) ”
  &&  “ (((((@Zlength Z) (xs)) + 1 ) * 1 ) <= ((((@Zlength Z) (xs)) + 1 ) * (((@Zlength Z) (xs)) + 1 ) )) ”
  &&  “ (LCSNRowsProgress xs ys mixed_table table_l_2 ((@Zlength Z) (xs)) 1 ) ”
  &&  “ (((@Zlength Z) (table_l_2)) = ((((@Zlength Z) (xs)) + 1 ) * (((@Zlength Z) (xs)) + 1 ) )) ”
  &&  emp
).

Definition longest_common_sequence_entail_wit_7 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z)  (PreH1 : (i <= n)) (PreH2 : (stride = (n + 1 ))) (PreH3 : (0 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (xs)) = n)) (PreH6 : (((@Zlength Z) (ys)) = n)) (PreH7 : (1 <= i)) (PreH8 : (i <= (n + 1 ))) (PreH9 : (0 <= (stride * i ))) (PreH10 : ((stride * i ) <= ((n + 1 ) * (n + 1 ) ))) (PreH11 : (LCSNRowsProgress xs ys mixed_table table_l n i )) (PreH12 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH13 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) mixed_table )
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  EX (mixed_table_2: (@list (@option Z)))  (table_l_2: (@list Z)) ,
  “ (stride = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (xs)) = n) ”
  &&  “ (((@Zlength Z) (ys)) = n) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (n + 1 )) ”
  &&  “ (0 <= ((stride * i ) + 1 )) ”
  &&  “ (((stride * i ) + 1 ) <= ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (LCSNRowProgress xs ys mixed_table_2 table_l_2 n i 1 ) ”
  &&  “ (((@Zlength (@option Z)) (mixed_table_2)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (((@Zlength Z) (table_l_2)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) mixed_table_2 )
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z)  (PreH1 : (i <= n)) (PreH2 : (stride = (n + 1 ))) (PreH3 : (0 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (xs)) = n)) (PreH6 : (((@Zlength Z) (ys)) = n)) (PreH7 : (1 <= i)) (PreH8 : (i <= (n + 1 ))) (PreH9 : (0 <= (stride * i ))) (PreH10 : ((stride * i ) <= ((n + 1 ) * (n + 1 ) ))) (PreH11 : (LCSNRowsProgress xs ys mixed_table table_l n i )) (PreH12 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH13 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  TT && emp 
|--
  EX (table_l_2: (@list Z)) ,
  “ (1 <= 1) ”
  &&  “ (1 <= (((@Zlength Z) (xs)) + 1 )) ”
  &&  “ (0 <= (((((@Zlength Z) (xs)) + 1 ) * i ) + 1 )) ”
  &&  “ ((((((@Zlength Z) (xs)) + 1 ) * i ) + 1 ) <= ((((@Zlength Z) (xs)) + 1 ) * (((@Zlength Z) (xs)) + 1 ) )) ”
  &&  “ (LCSNRowProgress xs ys mixed_table table_l_2 ((@Zlength Z) (xs)) i 1 ) ”
  &&  “ (((@Zlength Z) (table_l_2)) = ((((@Zlength Z) (xs)) + 1 ) * (((@Zlength Z) (xs)) + 1 ) )) ”
  &&  emp
).

Definition longest_common_sequence_entail_wit_8 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z) (j: Z)  (PreH1 : (j <= n)) (PreH2 : (stride = (n + 1 ))) (PreH3 : (0 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (xs)) = n)) (PreH6 : (((@Zlength Z) (ys)) = n)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= (n + 1 ))) (PreH11 : (0 <= ((stride * i ) + j ))) (PreH12 : (((stride * i ) + j ) <= ((n + 1 ) * (n + 1 ) ))) (PreH13 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH14 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH15 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "stride" ) )) # Int  |-> stride)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) mixed_table )
  **  ((( &( "above" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  “ (0 <= (i - 1 )) ”
  &&  “ ((i - 1 ) < n) ”
  &&  “ (0 <= (j - 1 )) ”
  &&  “ ((j - 1 ) < n) ”
  &&  “ (0 <= ((stride * i ) + j )) ”
  &&  “ (((stride * i ) + j ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (0 <= ((stride * (i - 1 ) ) + (j - 1 ) )) ”
  &&  “ (((stride * (i - 1 ) ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (0 <= ((stride * (i - 1 ) ) + j )) ”
  &&  “ (((stride * (i - 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (0 <= ((stride * i ) + (j - 1 ) )) ”
  &&  “ (((stride * i ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (j <= n) ”
  &&  “ (stride = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (xs)) = n) ”
  &&  “ (((@Zlength Z) (ys)) = n) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= (n + 1 )) ”
  &&  “ (0 <= ((stride * i ) + j )) ”
  &&  “ (((stride * i ) + j ) <= ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (LCSNRowProgress xs ys mixed_table table_l n i j ) ”
  &&  “ (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "stride" ) )) # Int  |-> stride)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) mixed_table )
  **  ((( &( "above" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z) (j: Z)  (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (stride <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (j >= INT_MIN)) (PreH6 : (i >= INT_MIN)) (PreH7 : (stride >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (j <= n)) (PreH10 : (stride = (n + 1 ))) (PreH11 : (0 <= n)) (PreH12 : (n <= 1000)) (PreH13 : (((@Zlength Z) (xs)) = n)) (PreH14 : (((@Zlength Z) (ys)) = n)) (PreH15 : (1 <= i)) (PreH16 : (i <= n)) (PreH17 : (1 <= j)) (PreH18 : (j <= (n + 1 ))) (PreH19 : (0 <= ((stride * i ) + j ))) (PreH20 : (((stride * i ) + j ) <= ((n + 1 ) * (n + 1 ) ))) (PreH21 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH22 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH23 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  TT && emp 
|--
  “ ((((n + 1 ) * (i - 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  “ ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  “ ((((n + 1 ) * i ) + j ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  emp
).

Definition longest_common_sequence_entail_wit_8_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z) (j: Z)  (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (stride <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (j >= INT_MIN)) (PreH6 : (i >= INT_MIN)) (PreH7 : (stride >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (j <= n)) (PreH10 : (stride = (n + 1 ))) (PreH11 : (0 <= n)) (PreH12 : (n <= 1000)) (PreH13 : (((@Zlength Z) (xs)) = n)) (PreH14 : (((@Zlength Z) (ys)) = n)) (PreH15 : (1 <= i)) (PreH16 : (i <= n)) (PreH17 : (1 <= j)) (PreH18 : (j <= (n + 1 ))) (PreH19 : (0 <= ((stride * i ) + j ))) (PreH20 : (((stride * i ) + j ) <= ((n + 1 ) * (n + 1 ) ))) (PreH21 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH22 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH23 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  ((((n + 1 ) * (i - 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))
.

Definition longest_common_sequence_entail_wit_8_split_goal_2 :=
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z) (j: Z)  (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (stride <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (j >= INT_MIN)) (PreH6 : (i >= INT_MIN)) (PreH7 : (stride >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (j <= n)) (PreH10 : (stride = (n + 1 ))) (PreH11 : (0 <= n)) (PreH12 : (n <= 1000)) (PreH13 : (((@Zlength Z) (xs)) = n)) (PreH14 : (((@Zlength Z) (ys)) = n)) (PreH15 : (1 <= i)) (PreH16 : (i <= n)) (PreH17 : (1 <= j)) (PreH18 : (j <= (n + 1 ))) (PreH19 : (0 <= ((stride * i ) + j ))) (PreH20 : (((stride * i ) + j ) <= ((n + 1 ) * (n + 1 ) ))) (PreH21 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH22 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH23 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))
.

Definition longest_common_sequence_entail_wit_8_split_goal_3 :=
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z) (j: Z)  (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (stride <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (j >= INT_MIN)) (PreH6 : (i >= INT_MIN)) (PreH7 : (stride >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (j <= n)) (PreH10 : (stride = (n + 1 ))) (PreH11 : (0 <= n)) (PreH12 : (n <= 1000)) (PreH13 : (((@Zlength Z) (xs)) = n)) (PreH14 : (((@Zlength Z) (ys)) = n)) (PreH15 : (1 <= i)) (PreH16 : (i <= n)) (PreH17 : (1 <= j)) (PreH18 : (j <= (n + 1 ))) (PreH19 : (0 <= ((stride * i ) + j ))) (PreH20 : (((stride * i ) + j ) <= ((n + 1 ) * (n + 1 ) ))) (PreH21 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH22 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH23 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  ((((n + 1 ) * i ) + j ) < ((n + 1 ) * (n + 1 ) ))
.

Definition longest_common_sequence_entail_wit_9_1 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z) (j: Z)  (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH6 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH7 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))) (PreH8 : (((@Znth (@option Z)) ((((n + 1 ) * i ) + j )) (mixed_table) ((@None Z))) = (@None Z))) (PreH9 : (((@Znth (@option Z)) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)))))) (PreH10 : (0 <= ((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)))) (PreH11 : (((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)) <= n)) (PreH12 : ((Znth (i - 1 ) xs 0) = (Znth (j - 1 ) ys 0))) (PreH13 : (0 <= (i - 1 ))) (PreH14 : ((i - 1 ) < n)) (PreH15 : (0 <= (j - 1 ))) (PreH16 : ((j - 1 ) < n)) (PreH17 : (0 <= ((stride * i ) + j ))) (PreH18 : (((stride * i ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH19 : (0 <= ((stride * (i - 1 ) ) + (j - 1 ) ))) (PreH20 : (((stride * (i - 1 ) ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH21 : (0 <= ((stride * (i - 1 ) ) + j ))) (PreH22 : (((stride * (i - 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH23 : (0 <= ((stride * i ) + (j - 1 ) ))) (PreH24 : (((stride * i ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH25 : (n <= INT_MAX)) (PreH26 : (n >= INT_MIN)) (PreH27 : (j <= n)) (PreH28 : (stride = (n + 1 ))) (PreH29 : (0 <= n)) (PreH30 : (n <= 1000)) (PreH31 : (((@Zlength Z) (xs)) = n)) (PreH32 : (((@Zlength Z) (ys)) = n)) (PreH33 : (1 <= i)) (PreH34 : (i <= n)) (PreH35 : (1 <= j)) (PreH36 : (j <= (n + 1 ))) (PreH37 : (0 <= ((stride * i ) + j ))) (PreH38 : (((stride * i ) + j ) <= ((n + 1 ) * (n + 1 ) ))) (PreH39 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH40 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH41 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  (IntArray.undef_seg ( &( "table" ) ) ((((n + 1 ) * i ) + j ) + 1 ) ((((n + 1 ) * i ) + j ) + 1 ) )
  **  (((( &( "table" ) ) + (((stride * i ) + j ) * sizeof(INT)))) # Int  |-> (((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)) + 1 ))
  **  (((( &( "table" ) ) + (((stride * (i - 1 ) ) + (j - 1 ) ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)))
  **  (IntArray.mixed_seg ( &( "table" ) ) 0 (((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) ((@sublist (@option Z)) (0) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (mixed_table)) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) + 1 ) (((n + 1 ) * i ) + j ) ((@sublist (@option Z)) (((((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) + 1 )) ((((n + 1 ) * i ) + j )) (mixed_table)) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * i ) + j ) + 1 ) ((n + 1 ) * (n + 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * i ) + j ) + 1 )) (((n + 1 ) * (n + 1 ) )) (mixed_table)) )
  **  (IntArray.full y n ys )
  **  (IntArray.full x n xs )
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  EX (mixed_table_2: (@list (@option Z)))  (table_l_2: (@list Z)) ,
  “ (stride = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (xs)) = n) ”
  &&  “ (((@Zlength Z) (ys)) = n) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= n) ”
  &&  “ (1 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= (n + 1 )) ”
  &&  “ (0 <= ((stride * i ) + (j + 1 ) )) ”
  &&  “ (((stride * i ) + (j + 1 ) ) <= ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (LCSNRowProgress xs ys mixed_table_2 table_l_2 n i (j + 1 ) ) ”
  &&  “ (((@Zlength (@option Z)) (mixed_table_2)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (((@Zlength Z) (table_l_2)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) mixed_table_2 )
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z) (j: Z)  (PreH1 : (((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)) <= INT_MAX)) (PreH2 : ((((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)) + 1 ) <= INT_MAX)) (PreH3 : (((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)) >= INT_MIN)) (PreH4 : ((((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)) + 1 ) >= INT_MIN)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (1 <= j)) (PreH8 : (j <= n)) (PreH9 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH10 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH11 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))) (PreH12 : (((@Znth (@option Z)) ((((n + 1 ) * i ) + j )) (mixed_table) ((@None Z))) = (@None Z))) (PreH13 : (((@Znth (@option Z)) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)))))) (PreH14 : (0 <= ((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)))) (PreH15 : (((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)) <= n)) (PreH16 : ((Znth (i - 1 ) xs 0) = (Znth (j - 1 ) ys 0))) (PreH17 : (0 <= (i - 1 ))) (PreH18 : ((i - 1 ) < n)) (PreH19 : (0 <= (j - 1 ))) (PreH20 : ((j - 1 ) < n)) (PreH21 : (0 <= ((stride * i ) + j ))) (PreH22 : (((stride * i ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH23 : (0 <= ((stride * (i - 1 ) ) + (j - 1 ) ))) (PreH24 : (((stride * (i - 1 ) ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH25 : (0 <= ((stride * (i - 1 ) ) + j ))) (PreH26 : (((stride * (i - 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH27 : (0 <= ((stride * i ) + (j - 1 ) ))) (PreH28 : (((stride * i ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH29 : (n <= INT_MAX)) (PreH30 : (n >= INT_MIN)) (PreH31 : (j <= n)) (PreH32 : (stride = (n + 1 ))) (PreH33 : (0 <= n)) (PreH34 : (n <= 1000)) (PreH35 : (((@Zlength Z) (xs)) = n)) (PreH36 : (((@Zlength Z) (ys)) = n)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1 ))) (PreH41 : (0 <= ((stride * i ) + j ))) (PreH42 : (((stride * i ) + j ) <= ((n + 1 ) * (n + 1 ) ))) (PreH43 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH44 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH45 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  (((( &( "table" ) ) + (((stride * i ) + j ) * sizeof(INT)))) # Int  |-> (((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)) + 1 ))
  **  (((( &( "table" ) ) + (((stride * (i - 1 ) ) + (j - 1 ) ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)))
  **  (IntArray.mixed_seg ( &( "table" ) ) 0 (((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) ((@sublist (@option Z)) (0) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (mixed_table)) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) + 1 ) (((n + 1 ) * i ) + j ) ((@sublist (@option Z)) (((((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) + 1 )) ((((n + 1 ) * i ) + j )) (mixed_table)) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * i ) + j ) + 1 ) ((n + 1 ) * (n + 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * i ) + j ) + 1 )) (((n + 1 ) * (n + 1 ) )) (mixed_table)) )
|--
  EX (mixed_table_2: (@list (@option Z)))  (table_l_2: (@list Z)) ,
  “ (stride = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (xs)) = n) ”
  &&  “ (((@Zlength Z) (ys)) = n) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= n) ”
  &&  “ (1 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= (n + 1 )) ”
  &&  “ (0 <= ((stride * i ) + (j + 1 ) )) ”
  &&  “ (((stride * i ) + (j + 1 ) ) <= ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (LCSNRowProgress xs ys mixed_table_2 table_l_2 n i (j + 1 ) ) ”
  &&  “ (((@Zlength (@option Z)) (mixed_table_2)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (((@Zlength Z) (table_l_2)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) mixed_table_2 )
).

Definition longest_common_sequence_entail_wit_9_2 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z) (j: Z)  (PreH1 : (((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * (i - 1 ) ) + j )) (table_l) (0)) >= ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * i ) + (j - 1 ) )) (table_l) (0)))) (PreH2 : (1 <= i)) (PreH3 : (i <= n)) (PreH4 : (1 <= j)) (PreH5 : (j <= n)) (PreH6 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH7 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH8 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))) (PreH9 : (((@Znth (@option Z)) ((((n + 1 ) * i ) + j )) (mixed_table) ((@None Z))) = (@None Z))) (PreH10 : (((@Znth (@option Z)) ((((n + 1 ) * (i - 1 ) ) + j )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + j )) (table_l) (0)))))) (PreH11 : (((@Znth (@option Z)) ((((n + 1 ) * i ) + (j - 1 ) )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * i ) + (j - 1 ) )) (table_l) (0)))))) (PreH12 : ((Znth (i - 1 ) xs 0) <> (Znth (j - 1 ) ys 0))) (PreH13 : (0 <= (i - 1 ))) (PreH14 : ((i - 1 ) < n)) (PreH15 : (0 <= (j - 1 ))) (PreH16 : ((j - 1 ) < n)) (PreH17 : (0 <= ((stride * i ) + j ))) (PreH18 : (((stride * i ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH19 : (0 <= ((stride * (i - 1 ) ) + (j - 1 ) ))) (PreH20 : (((stride * (i - 1 ) ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH21 : (0 <= ((stride * (i - 1 ) ) + j ))) (PreH22 : (((stride * (i - 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH23 : (0 <= ((stride * i ) + (j - 1 ) ))) (PreH24 : (((stride * i ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH25 : (n <= INT_MAX)) (PreH26 : (n >= INT_MIN)) (PreH27 : (j <= n)) (PreH28 : (stride = (n + 1 ))) (PreH29 : (0 <= n)) (PreH30 : (n <= 1000)) (PreH31 : (((@Zlength Z) (xs)) = n)) (PreH32 : (((@Zlength Z) (ys)) = n)) (PreH33 : (1 <= i)) (PreH34 : (i <= n)) (PreH35 : (1 <= j)) (PreH36 : (j <= (n + 1 ))) (PreH37 : (0 <= ((stride * i ) + j ))) (PreH38 : (((stride * i ) + j ) <= ((n + 1 ) * (n + 1 ) ))) (PreH39 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH40 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH41 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  (IntArray.undef_seg ( &( "table" ) ) ((((n + 1 ) * i ) + j ) + 1 ) ((((n + 1 ) * i ) + j ) + 1 ) )
  **  (((( &( "table" ) ) + (((stride * i ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * (i - 1 ) ) + j )) (table_l) (0)))
  **  (((( &( "table" ) ) + (((stride * i ) + (j - 1 ) ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * i ) + (j - 1 ) )) (table_l) (0)))
  **  (((( &( "table" ) ) + (((stride * (i - 1 ) ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * (i - 1 ) ) + j )) (table_l) (0)))
  **  (IntArray.mixed_seg ( &( "table" ) ) 0 (((n + 1 ) * (i - 1 ) ) + j ) ((@sublist (@option Z)) (0) ((((n + 1 ) * (i - 1 ) ) + j )) (mixed_table)) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * (i - 1 ) ) + j ) + 1 ) (((n + 1 ) * i ) + (j - 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * (i - 1 ) ) + j ) + 1 )) ((((n + 1 ) * i ) + (j - 1 ) )) (mixed_table)) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * i ) + j ) + 1 ) ((n + 1 ) * (n + 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * i ) + j ) + 1 )) (((n + 1 ) * (n + 1 ) )) (mixed_table)) )
  **  (IntArray.full y n ys )
  **  (IntArray.full x n xs )
  **  ((( &( "above" ) )) # Int  |-> ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * (i - 1 ) ) + j )) (table_l) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * i ) + (j - 1 ) )) (table_l) (0)))
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  EX (mixed_table_2: (@list (@option Z)))  (table_l_2: (@list Z)) ,
  “ (stride = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (xs)) = n) ”
  &&  “ (((@Zlength Z) (ys)) = n) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= n) ”
  &&  “ (1 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= (n + 1 )) ”
  &&  “ (0 <= ((stride * i ) + (j + 1 ) )) ”
  &&  “ (((stride * i ) + (j + 1 ) ) <= ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (LCSNRowProgress xs ys mixed_table_2 table_l_2 n i (j + 1 ) ) ”
  &&  “ (((@Zlength (@option Z)) (mixed_table_2)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (((@Zlength Z) (table_l_2)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) mixed_table_2 )
  **  ((( &( "above" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z) (j: Z)  (PreH1 : (((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * i ) + (j - 1 ) )) (table_l) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * (i - 1 ) ) + j )) (table_l) (0)) <= INT_MAX)) (PreH3 : (((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * i ) + (j - 1 ) )) (table_l) (0)) >= INT_MIN)) (PreH4 : (((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * (i - 1 ) ) + j )) (table_l) (0)) >= INT_MIN)) (PreH5 : (((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * (i - 1 ) ) + j )) (table_l) (0)) >= ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * i ) + (j - 1 ) )) (table_l) (0)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= n)) (PreH10 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH11 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH12 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))) (PreH13 : (((@Znth (@option Z)) ((((n + 1 ) * i ) + j )) (mixed_table) ((@None Z))) = (@None Z))) (PreH14 : (((@Znth (@option Z)) ((((n + 1 ) * (i - 1 ) ) + j )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + j )) (table_l) (0)))))) (PreH15 : (((@Znth (@option Z)) ((((n + 1 ) * i ) + (j - 1 ) )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * i ) + (j - 1 ) )) (table_l) (0)))))) (PreH16 : ((Znth (i - 1 ) xs 0) <> (Znth (j - 1 ) ys 0))) (PreH17 : (0 <= (i - 1 ))) (PreH18 : ((i - 1 ) < n)) (PreH19 : (0 <= (j - 1 ))) (PreH20 : ((j - 1 ) < n)) (PreH21 : (0 <= ((stride * i ) + j ))) (PreH22 : (((stride * i ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH23 : (0 <= ((stride * (i - 1 ) ) + (j - 1 ) ))) (PreH24 : (((stride * (i - 1 ) ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH25 : (0 <= ((stride * (i - 1 ) ) + j ))) (PreH26 : (((stride * (i - 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH27 : (0 <= ((stride * i ) + (j - 1 ) ))) (PreH28 : (((stride * i ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH29 : (n <= INT_MAX)) (PreH30 : (n >= INT_MIN)) (PreH31 : (j <= n)) (PreH32 : (stride = (n + 1 ))) (PreH33 : (0 <= n)) (PreH34 : (n <= 1000)) (PreH35 : (((@Zlength Z) (xs)) = n)) (PreH36 : (((@Zlength Z) (ys)) = n)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1 ))) (PreH41 : (0 <= ((stride * i ) + j ))) (PreH42 : (((stride * i ) + j ) <= ((n + 1 ) * (n + 1 ) ))) (PreH43 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH44 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH45 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  (((( &( "table" ) ) + (((stride * i ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * (i - 1 ) ) + j )) (table_l) (0)))
  **  (((( &( "table" ) ) + (((stride * i ) + (j - 1 ) ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * i ) + (j - 1 ) )) (table_l) (0)))
  **  (((( &( "table" ) ) + (((stride * (i - 1 ) ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * (i - 1 ) ) + j )) (table_l) (0)))
  **  (IntArray.mixed_seg ( &( "table" ) ) 0 (((n + 1 ) * (i - 1 ) ) + j ) ((@sublist (@option Z)) (0) ((((n + 1 ) * (i - 1 ) ) + j )) (mixed_table)) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * (i - 1 ) ) + j ) + 1 ) (((n + 1 ) * i ) + (j - 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * (i - 1 ) ) + j ) + 1 )) ((((n + 1 ) * i ) + (j - 1 ) )) (mixed_table)) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * i ) + j ) + 1 ) ((n + 1 ) * (n + 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * i ) + j ) + 1 )) (((n + 1 ) * (n + 1 ) )) (mixed_table)) )
|--
  EX (mixed_table_2: (@list (@option Z)))  (table_l_2: (@list Z)) ,
  “ (stride = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (xs)) = n) ”
  &&  “ (((@Zlength Z) (ys)) = n) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= n) ”
  &&  “ (1 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= (n + 1 )) ”
  &&  “ (0 <= ((stride * i ) + (j + 1 ) )) ”
  &&  “ (((stride * i ) + (j + 1 ) ) <= ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (LCSNRowProgress xs ys mixed_table_2 table_l_2 n i (j + 1 ) ) ”
  &&  “ (((@Zlength (@option Z)) (mixed_table_2)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (((@Zlength Z) (table_l_2)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) mixed_table_2 )
).

Definition longest_common_sequence_entail_wit_9_3 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z) (j: Z)  (PreH1 : (((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * (i - 1 ) ) + j )) (table_l) (0)) < ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * i ) + (j - 1 ) )) (table_l) (0)))) (PreH2 : (1 <= i)) (PreH3 : (i <= n)) (PreH4 : (1 <= j)) (PreH5 : (j <= n)) (PreH6 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH7 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH8 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))) (PreH9 : (((@Znth (@option Z)) ((((n + 1 ) * i ) + j )) (mixed_table) ((@None Z))) = (@None Z))) (PreH10 : (((@Znth (@option Z)) ((((n + 1 ) * (i - 1 ) ) + j )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + j )) (table_l) (0)))))) (PreH11 : (((@Znth (@option Z)) ((((n + 1 ) * i ) + (j - 1 ) )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * i ) + (j - 1 ) )) (table_l) (0)))))) (PreH12 : ((Znth (i - 1 ) xs 0) <> (Znth (j - 1 ) ys 0))) (PreH13 : (0 <= (i - 1 ))) (PreH14 : ((i - 1 ) < n)) (PreH15 : (0 <= (j - 1 ))) (PreH16 : ((j - 1 ) < n)) (PreH17 : (0 <= ((stride * i ) + j ))) (PreH18 : (((stride * i ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH19 : (0 <= ((stride * (i - 1 ) ) + (j - 1 ) ))) (PreH20 : (((stride * (i - 1 ) ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH21 : (0 <= ((stride * (i - 1 ) ) + j ))) (PreH22 : (((stride * (i - 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH23 : (0 <= ((stride * i ) + (j - 1 ) ))) (PreH24 : (((stride * i ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH25 : (n <= INT_MAX)) (PreH26 : (n >= INT_MIN)) (PreH27 : (j <= n)) (PreH28 : (stride = (n + 1 ))) (PreH29 : (0 <= n)) (PreH30 : (n <= 1000)) (PreH31 : (((@Zlength Z) (xs)) = n)) (PreH32 : (((@Zlength Z) (ys)) = n)) (PreH33 : (1 <= i)) (PreH34 : (i <= n)) (PreH35 : (1 <= j)) (PreH36 : (j <= (n + 1 ))) (PreH37 : (0 <= ((stride * i ) + j ))) (PreH38 : (((stride * i ) + j ) <= ((n + 1 ) * (n + 1 ) ))) (PreH39 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH40 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH41 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  (IntArray.undef_seg ( &( "table" ) ) ((((n + 1 ) * i ) + j ) + 1 ) ((((n + 1 ) * i ) + j ) + 1 ) )
  **  (((( &( "table" ) ) + (((stride * i ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * i ) + (j - 1 ) )) (table_l) (0)))
  **  (((( &( "table" ) ) + (((stride * i ) + (j - 1 ) ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * i ) + (j - 1 ) )) (table_l) (0)))
  **  (((( &( "table" ) ) + (((stride * (i - 1 ) ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * (i - 1 ) ) + j )) (table_l) (0)))
  **  (IntArray.mixed_seg ( &( "table" ) ) 0 (((n + 1 ) * (i - 1 ) ) + j ) ((@sublist (@option Z)) (0) ((((n + 1 ) * (i - 1 ) ) + j )) (mixed_table)) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * (i - 1 ) ) + j ) + 1 ) (((n + 1 ) * i ) + (j - 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * (i - 1 ) ) + j ) + 1 )) ((((n + 1 ) * i ) + (j - 1 ) )) (mixed_table)) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * i ) + j ) + 1 ) ((n + 1 ) * (n + 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * i ) + j ) + 1 )) (((n + 1 ) * (n + 1 ) )) (mixed_table)) )
  **  (IntArray.full y n ys )
  **  (IntArray.full x n xs )
  **  ((( &( "above" ) )) # Int  |-> ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * (i - 1 ) ) + j )) (table_l) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * i ) + (j - 1 ) )) (table_l) (0)))
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  EX (mixed_table_2: (@list (@option Z)))  (table_l_2: (@list Z)) ,
  “ (stride = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (xs)) = n) ”
  &&  “ (((@Zlength Z) (ys)) = n) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= n) ”
  &&  “ (1 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= (n + 1 )) ”
  &&  “ (0 <= ((stride * i ) + (j + 1 ) )) ”
  &&  “ (((stride * i ) + (j + 1 ) ) <= ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (LCSNRowProgress xs ys mixed_table_2 table_l_2 n i (j + 1 ) ) ”
  &&  “ (((@Zlength (@option Z)) (mixed_table_2)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (((@Zlength Z) (table_l_2)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) mixed_table_2 )
  **  ((( &( "above" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z) (j: Z)  (PreH1 : (((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * (i - 1 ) ) + j )) (table_l) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * i ) + (j - 1 ) )) (table_l) (0)) <= INT_MAX)) (PreH3 : (((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * (i - 1 ) ) + j )) (table_l) (0)) >= INT_MIN)) (PreH4 : (((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * i ) + (j - 1 ) )) (table_l) (0)) >= INT_MIN)) (PreH5 : (((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * (i - 1 ) ) + j )) (table_l) (0)) < ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * i ) + (j - 1 ) )) (table_l) (0)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= n)) (PreH10 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH11 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH12 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))) (PreH13 : (((@Znth (@option Z)) ((((n + 1 ) * i ) + j )) (mixed_table) ((@None Z))) = (@None Z))) (PreH14 : (((@Znth (@option Z)) ((((n + 1 ) * (i - 1 ) ) + j )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + j )) (table_l) (0)))))) (PreH15 : (((@Znth (@option Z)) ((((n + 1 ) * i ) + (j - 1 ) )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * i ) + (j - 1 ) )) (table_l) (0)))))) (PreH16 : ((Znth (i - 1 ) xs 0) <> (Znth (j - 1 ) ys 0))) (PreH17 : (0 <= (i - 1 ))) (PreH18 : ((i - 1 ) < n)) (PreH19 : (0 <= (j - 1 ))) (PreH20 : ((j - 1 ) < n)) (PreH21 : (0 <= ((stride * i ) + j ))) (PreH22 : (((stride * i ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH23 : (0 <= ((stride * (i - 1 ) ) + (j - 1 ) ))) (PreH24 : (((stride * (i - 1 ) ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH25 : (0 <= ((stride * (i - 1 ) ) + j ))) (PreH26 : (((stride * (i - 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH27 : (0 <= ((stride * i ) + (j - 1 ) ))) (PreH28 : (((stride * i ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH29 : (n <= INT_MAX)) (PreH30 : (n >= INT_MIN)) (PreH31 : (j <= n)) (PreH32 : (stride = (n + 1 ))) (PreH33 : (0 <= n)) (PreH34 : (n <= 1000)) (PreH35 : (((@Zlength Z) (xs)) = n)) (PreH36 : (((@Zlength Z) (ys)) = n)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1 ))) (PreH41 : (0 <= ((stride * i ) + j ))) (PreH42 : (((stride * i ) + j ) <= ((n + 1 ) * (n + 1 ) ))) (PreH43 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH44 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH45 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  (((( &( "table" ) ) + (((stride * i ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * i ) + (j - 1 ) )) (table_l) (0)))
  **  (((( &( "table" ) ) + (((stride * i ) + (j - 1 ) ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * i ) + (j - 1 ) )) (table_l) (0)))
  **  (((( &( "table" ) ) + (((stride * (i - 1 ) ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * (i - 1 ) ) + j )) (table_l) (0)))
  **  (IntArray.mixed_seg ( &( "table" ) ) 0 (((n + 1 ) * (i - 1 ) ) + j ) ((@sublist (@option Z)) (0) ((((n + 1 ) * (i - 1 ) ) + j )) (mixed_table)) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * (i - 1 ) ) + j ) + 1 ) (((n + 1 ) * i ) + (j - 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * (i - 1 ) ) + j ) + 1 )) ((((n + 1 ) * i ) + (j - 1 ) )) (mixed_table)) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * i ) + j ) + 1 ) ((n + 1 ) * (n + 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * i ) + j ) + 1 )) (((n + 1 ) * (n + 1 ) )) (mixed_table)) )
|--
  EX (mixed_table_2: (@list (@option Z)))  (table_l_2: (@list Z)) ,
  “ (stride = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (xs)) = n) ”
  &&  “ (((@Zlength Z) (ys)) = n) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= n) ”
  &&  “ (1 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= (n + 1 )) ”
  &&  “ (0 <= ((stride * i ) + (j + 1 ) )) ”
  &&  “ (((stride * i ) + (j + 1 ) ) <= ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (LCSNRowProgress xs ys mixed_table_2 table_l_2 n i (j + 1 ) ) ”
  &&  “ (((@Zlength (@option Z)) (mixed_table_2)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (((@Zlength Z) (table_l_2)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) mixed_table_2 )
).

Definition longest_common_sequence_entail_wit_10 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z) (j: Z)  (PreH1 : (stride = (n + 1 ))) (PreH2 : (0 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Z) (xs)) = n)) (PreH5 : (((@Zlength Z) (ys)) = n)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= n)) (PreH10 : (1 <= (j + 1 ))) (PreH11 : ((j + 1 ) <= (n + 1 ))) (PreH12 : (0 <= ((stride * i ) + (j + 1 ) ))) (PreH13 : (((stride * i ) + (j + 1 ) ) <= ((n + 1 ) * (n + 1 ) ))) (PreH14 : (LCSNRowProgress xs ys mixed_table table_l n i (j + 1 ) )) (PreH15 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH16 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) mixed_table )
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  EX (mixed_table_2: (@list (@option Z)))  (table_l_2: (@list Z)) ,
  “ (stride = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (xs)) = n) ”
  &&  “ (((@Zlength Z) (ys)) = n) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= (n + 1 )) ”
  &&  “ (0 <= ((stride * i ) + (j + 1 ) )) ”
  &&  “ (((stride * i ) + (j + 1 ) ) <= ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (LCSNRowProgress xs ys mixed_table_2 table_l_2 n i (j + 1 ) ) ”
  &&  “ (((@Zlength (@option Z)) (mixed_table_2)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (((@Zlength Z) (table_l_2)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) mixed_table_2 )
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z) (j: Z)  (PreH1 : (stride = (n + 1 ))) (PreH2 : (0 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Z) (xs)) = n)) (PreH5 : (((@Zlength Z) (ys)) = n)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= n)) (PreH10 : (1 <= (j + 1 ))) (PreH11 : ((j + 1 ) <= (n + 1 ))) (PreH12 : (0 <= ((stride * i ) + (j + 1 ) ))) (PreH13 : (((stride * i ) + (j + 1 ) ) <= ((n + 1 ) * (n + 1 ) ))) (PreH14 : (LCSNRowProgress xs ys mixed_table table_l n i (j + 1 ) )) (PreH15 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH16 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  TT && emp 
|--
  EX (table_l_2: (@list Z)) ,
  “ (LCSNRowProgress xs ys mixed_table table_l_2 ((@Zlength Z) (xs)) i (j + 1 ) ) ”
  &&  “ (((@Zlength Z) (table_l_2)) = ((((@Zlength Z) (xs)) + 1 ) * (((@Zlength Z) (xs)) + 1 ) )) ”
  &&  emp
).

Definition longest_common_sequence_entail_wit_11 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z) (j: Z)  (PreH1 : (j > n)) (PreH2 : (stride = (n + 1 ))) (PreH3 : (0 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (xs)) = n)) (PreH6 : (((@Zlength Z) (ys)) = n)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= (n + 1 ))) (PreH11 : (0 <= ((stride * i ) + j ))) (PreH12 : (((stride * i ) + j ) <= ((n + 1 ) * (n + 1 ) ))) (PreH13 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH14 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH15 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) mixed_table )
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  EX (mixed_table_2: (@list (@option Z)))  (table_l_2: (@list Z)) ,
  “ (stride = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (xs)) = n) ”
  &&  “ (((@Zlength Z) (ys)) = n) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (n + 1 )) ”
  &&  “ (0 <= (stride * (i + 1 ) )) ”
  &&  “ ((stride * (i + 1 ) ) <= ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (LCSNRowsProgress xs ys mixed_table_2 table_l_2 n (i + 1 ) ) ”
  &&  “ (((@Zlength (@option Z)) (mixed_table_2)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (((@Zlength Z) (table_l_2)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) mixed_table_2 )
  **  ((( &( "j" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z) (j: Z)  (PreH1 : (j > n)) (PreH2 : (stride = (n + 1 ))) (PreH3 : (0 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (xs)) = n)) (PreH6 : (((@Zlength Z) (ys)) = n)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= (n + 1 ))) (PreH11 : (0 <= ((stride * i ) + j ))) (PreH12 : (((stride * i ) + j ) <= ((n + 1 ) * (n + 1 ) ))) (PreH13 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH14 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH15 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  TT && emp 
|--
  EX (table_l_2: (@list Z)) ,
  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (((@Zlength Z) (xs)) + 1 )) ”
  &&  “ (0 <= ((((@Zlength Z) (xs)) + 1 ) * (i + 1 ) )) ”
  &&  “ (((((@Zlength Z) (xs)) + 1 ) * (i + 1 ) ) <= ((((@Zlength Z) (xs)) + 1 ) * (((@Zlength Z) (xs)) + 1 ) )) ”
  &&  “ (LCSNRowsProgress xs ys mixed_table table_l_2 ((@Zlength Z) (xs)) (i + 1 ) ) ”
  &&  “ (((@Zlength Z) (table_l_2)) = ((((@Zlength Z) (xs)) + 1 ) * (((@Zlength Z) (xs)) + 1 ) )) ”
  &&  emp
).

Definition longest_common_sequence_entail_wit_12 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z)  (PreH1 : (i > n)) (PreH2 : (stride = (n + 1 ))) (PreH3 : (0 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (xs)) = n)) (PreH6 : (((@Zlength Z) (ys)) = n)) (PreH7 : (1 <= i)) (PreH8 : (i <= (n + 1 ))) (PreH9 : (0 <= (stride * i ))) (PreH10 : ((stride * i ) <= ((n + 1 ) * (n + 1 ) ))) (PreH11 : (LCSNRowsProgress xs ys mixed_table table_l n i )) (PreH12 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH13 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) mixed_table )
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  EX (mixed_table_2: (@list (@option Z)))  (table_l_2: (@list Z)) ,
  “ (stride = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (xs)) = n) ”
  &&  “ (((@Zlength Z) (ys)) = n) ”
  &&  “ (LCSNRowsProgress xs ys mixed_table_2 table_l_2 n (n + 1 ) ) ”
  &&  “ (((@Zlength (@option Z)) (mixed_table_2)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (((@Zlength Z) (table_l_2)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (LCSNTableResult xs ys n table_l_2 ) ”
  &&  “ (0 <= ((stride * n ) + n )) ”
  &&  “ (((stride * n ) + n ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) table_l_2 )
  **  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z)  (PreH1 : (i > n)) (PreH2 : (stride = (n + 1 ))) (PreH3 : (0 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (xs)) = n)) (PreH6 : (((@Zlength Z) (ys)) = n)) (PreH7 : (1 <= i)) (PreH8 : (i <= (n + 1 ))) (PreH9 : (0 <= (stride * i ))) (PreH10 : ((stride * i ) <= ((n + 1 ) * (n + 1 ) ))) (PreH11 : (LCSNRowsProgress xs ys mixed_table table_l n i )) (PreH12 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH13 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) mixed_table )
|--
  EX (mixed_table_2: (@list (@option Z)))  (table_l_2: (@list Z)) ,
  “ (stride = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (xs)) = n) ”
  &&  “ (((@Zlength Z) (ys)) = n) ”
  &&  “ (LCSNRowsProgress xs ys mixed_table_2 table_l_2 n (n + 1 ) ) ”
  &&  “ (((@Zlength (@option Z)) (mixed_table_2)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (((@Zlength Z) (table_l_2)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (LCSNTableResult xs ys n table_l_2 ) ”
  &&  “ (0 <= ((stride * n ) + n )) ”
  &&  “ (((stride * n ) + n ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  (IntArray.full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) table_l_2 )
).

Definition longest_common_sequence_entail_wit_13 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z)  (PreH1 : (stride = (n + 1 ))) (PreH2 : (0 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Z) (xs)) = n)) (PreH5 : (((@Zlength Z) (ys)) = n)) (PreH6 : (LCSNRowsProgress xs ys mixed_table table_l n (n + 1 ) )) (PreH7 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH8 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))) (PreH9 : (LCSNTableResult xs ys n table_l )) (PreH10 : (0 <= ((stride * n ) + n ))) (PreH11 : (((stride * n ) + n ) < ((n + 1 ) * (n + 1 ) ))),
  (IntArray.full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) table_l )
  **  ((( &( "stride" ) )) # Int  |-> stride)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  “ (LCSNLength xs ys (Znth ((stride * n ) + n ) table_l 0) ) ”
  &&  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.undef_full ( &( "table" ) ) 1002001 )
  **  ((( &( "stride" ) )) # Int  |->_)
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z)  (PreH1 : (stride = (n + 1 ))) (PreH2 : (0 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Z) (xs)) = n)) (PreH5 : (((@Zlength Z) (ys)) = n)) (PreH6 : (LCSNRowsProgress xs ys mixed_table table_l n (n + 1 ) )) (PreH7 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH8 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))) (PreH9 : (LCSNTableResult xs ys n table_l )) (PreH10 : (0 <= ((stride * n ) + n ))) (PreH11 : (((stride * n ) + n ) < ((n + 1 ) * (n + 1 ) ))),
  (IntArray.full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) table_l )
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  “ (LCSNLength xs ys (Znth (((n + 1 ) * n ) + n ) table_l 0) ) ”
  &&  (IntArray.undef_full ( &( "table" ) ) 1002001 )
).

Definition longest_common_sequence_entail_wit_13_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z)  (PreH1 : (stride = (n + 1 ))) (PreH2 : (0 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Z) (xs)) = n)) (PreH5 : (((@Zlength Z) (ys)) = n)) (PreH6 : (LCSNRowsProgress xs ys mixed_table table_l n (n + 1 ) )) (PreH7 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH8 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))) (PreH9 : (LCSNTableResult xs ys n table_l )) (PreH10 : (0 <= ((stride * n ) + n ))) (PreH11 : (((stride * n ) + n ) < ((n + 1 ) * (n + 1 ) ))),
  (IntArray.full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) table_l )
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  “ (LCSNLength xs ys (Znth (((n + 1 ) * n ) + n ) table_l 0) ) ”
.

Definition longest_common_sequence_entail_wit_13_split_goal_spatial :=
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z)  (PreH1 : (stride = (n + 1 ))) (PreH2 : (0 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Z) (xs)) = n)) (PreH5 : (((@Zlength Z) (ys)) = n)) (PreH6 : (LCSNRowsProgress xs ys mixed_table table_l n (n + 1 ) )) (PreH7 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH8 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))) (PreH9 : (LCSNTableResult xs ys n table_l )) (PreH10 : (0 <= ((stride * n ) + n ))) (PreH11 : (((stride * n ) + n ) < ((n + 1 ) * (n + 1 ) ))),
  (IntArray.full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) table_l )
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  (IntArray.undef_full ( &( "table" ) ) 1002001 )
.

Definition longest_common_sequence_return_wit_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (result: Z)  (PreH1 : (LCSNLength xs ys result )),
  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
|--
  “ (LCSNLength xs ys result ) ”
  &&  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
.

Definition longest_common_sequence_partial_solve_wit_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z)  (PreH1 : (0 <= (stride * i ))) (PreH2 : ((stride * i ) < ((n + 1 ) * (n + 1 ) ))) (PreH3 : (n <= INT_MAX)) (PreH4 : (n >= INT_MIN)) (PreH5 : (i <= n)) (PreH6 : (stride = (n + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (((@Zlength Z) (xs)) = n)) (PreH10 : (((@Zlength Z) (ys)) = n)) (PreH11 : (0 <= i)) (PreH12 : (i <= (n + 1 ))) (PreH13 : (0 <= (stride * i ))) (PreH14 : ((stride * i ) <= ((n + 1 ) * (n + 1 ) ))) (PreH15 : (LCSNColumnProgress mixed_table table_l n i )) (PreH16 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH17 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) mixed_table )
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  “ (0 <= (stride * i )) ”
  &&  “ ((stride * i ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (i <= n) ”
  &&  “ (stride = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (xs)) = n) ”
  &&  “ (((@Zlength Z) (ys)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n + 1 )) ”
  &&  “ (0 <= (stride * i )) ”
  &&  “ ((stride * i ) <= ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (LCSNColumnProgress mixed_table table_l n i ) ”
  &&  “ (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  (((( &( "table" ) ) + ((stride * i ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.mixed_missing_i ( &( "table" ) ) (stride * i ) 0 ((n + 1 ) * (n + 1 ) ) mixed_table )
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
.

Definition longest_common_sequence_partial_solve_wit_2 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (j: Z)  (PreH1 : (j <= n)) (PreH2 : (stride = (n + 1 ))) (PreH3 : (0 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (xs)) = n)) (PreH6 : (((@Zlength Z) (ys)) = n)) (PreH7 : (1 <= j)) (PreH8 : (j <= (n + 1 ))) (PreH9 : (LCSNBoundaryProgress mixed_table table_l n j )) (PreH10 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH11 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) mixed_table )
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  “ (j <= n) ”
  &&  “ (stride = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (xs)) = n) ”
  &&  “ (((@Zlength Z) (ys)) = n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= (n + 1 )) ”
  &&  “ (LCSNBoundaryProgress mixed_table table_l n j ) ”
  &&  “ (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  (((( &( "table" ) ) + (j * sizeof(INT)))) # Int  |->_)
  **  (IntArray.mixed_missing_i ( &( "table" ) ) j 0 ((n + 1 ) * (n + 1 ) ) mixed_table )
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
.

Definition longest_common_sequence_partial_solve_wit_3 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z) (j: Z)  (PreH1 : (0 <= (i - 1 ))) (PreH2 : ((i - 1 ) < n)) (PreH3 : (0 <= (j - 1 ))) (PreH4 : ((j - 1 ) < n)) (PreH5 : (0 <= ((stride * i ) + j ))) (PreH6 : (((stride * i ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH7 : (0 <= ((stride * (i - 1 ) ) + (j - 1 ) ))) (PreH8 : (((stride * (i - 1 ) ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH9 : (0 <= ((stride * (i - 1 ) ) + j ))) (PreH10 : (((stride * (i - 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH11 : (0 <= ((stride * i ) + (j - 1 ) ))) (PreH12 : (((stride * i ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH13 : (n <= INT_MAX)) (PreH14 : (n >= INT_MIN)) (PreH15 : (j <= n)) (PreH16 : (stride = (n + 1 ))) (PreH17 : (0 <= n)) (PreH18 : (n <= 1000)) (PreH19 : (((@Zlength Z) (xs)) = n)) (PreH20 : (((@Zlength Z) (ys)) = n)) (PreH21 : (1 <= i)) (PreH22 : (i <= n)) (PreH23 : (1 <= j)) (PreH24 : (j <= (n + 1 ))) (PreH25 : (0 <= ((stride * i ) + j ))) (PreH26 : (((stride * i ) + j ) <= ((n + 1 ) * (n + 1 ) ))) (PreH27 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH28 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH29 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) mixed_table )
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  “ (0 <= (i - 1 )) ”
  &&  “ ((i - 1 ) < n) ”
  &&  “ (0 <= (j - 1 )) ”
  &&  “ ((j - 1 ) < n) ”
  &&  “ (0 <= ((stride * i ) + j )) ”
  &&  “ (((stride * i ) + j ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (0 <= ((stride * (i - 1 ) ) + (j - 1 ) )) ”
  &&  “ (((stride * (i - 1 ) ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (0 <= ((stride * (i - 1 ) ) + j )) ”
  &&  “ (((stride * (i - 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (0 <= ((stride * i ) + (j - 1 ) )) ”
  &&  “ (((stride * i ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (j <= n) ”
  &&  “ (stride = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (xs)) = n) ”
  &&  “ (((@Zlength Z) (ys)) = n) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= (n + 1 )) ”
  &&  “ (0 <= ((stride * i ) + j )) ”
  &&  “ (((stride * i ) + j ) <= ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (LCSNRowProgress xs ys mixed_table table_l n i j ) ”
  &&  “ (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  (((x + ((i - 1 ) * sizeof(INT)))) # Int  |-> (Znth (i - 1 ) xs 0))
  **  (IntArray.missing_i x (i - 1 ) 0 n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) mixed_table )
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
.

Definition longest_common_sequence_partial_solve_wit_4 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z) (j: Z)  (PreH1 : (0 <= (i - 1 ))) (PreH2 : ((i - 1 ) < n)) (PreH3 : (0 <= (j - 1 ))) (PreH4 : ((j - 1 ) < n)) (PreH5 : (0 <= ((stride * i ) + j ))) (PreH6 : (((stride * i ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH7 : (0 <= ((stride * (i - 1 ) ) + (j - 1 ) ))) (PreH8 : (((stride * (i - 1 ) ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH9 : (0 <= ((stride * (i - 1 ) ) + j ))) (PreH10 : (((stride * (i - 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH11 : (0 <= ((stride * i ) + (j - 1 ) ))) (PreH12 : (((stride * i ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH13 : (n <= INT_MAX)) (PreH14 : (n >= INT_MIN)) (PreH15 : (j <= n)) (PreH16 : (stride = (n + 1 ))) (PreH17 : (0 <= n)) (PreH18 : (n <= 1000)) (PreH19 : (((@Zlength Z) (xs)) = n)) (PreH20 : (((@Zlength Z) (ys)) = n)) (PreH21 : (1 <= i)) (PreH22 : (i <= n)) (PreH23 : (1 <= j)) (PreH24 : (j <= (n + 1 ))) (PreH25 : (0 <= ((stride * i ) + j ))) (PreH26 : (((stride * i ) + j ) <= ((n + 1 ) * (n + 1 ) ))) (PreH27 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH28 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH29 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) mixed_table )
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  “ (0 <= (i - 1 )) ”
  &&  “ ((i - 1 ) < n) ”
  &&  “ (0 <= (j - 1 )) ”
  &&  “ ((j - 1 ) < n) ”
  &&  “ (0 <= ((stride * i ) + j )) ”
  &&  “ (((stride * i ) + j ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (0 <= ((stride * (i - 1 ) ) + (j - 1 ) )) ”
  &&  “ (((stride * (i - 1 ) ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (0 <= ((stride * (i - 1 ) ) + j )) ”
  &&  “ (((stride * (i - 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (0 <= ((stride * i ) + (j - 1 ) )) ”
  &&  “ (((stride * i ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (j <= n) ”
  &&  “ (stride = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (xs)) = n) ”
  &&  “ (((@Zlength Z) (ys)) = n) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= (n + 1 )) ”
  &&  “ (0 <= ((stride * i ) + j )) ”
  &&  “ (((stride * i ) + j ) <= ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (LCSNRowProgress xs ys mixed_table table_l n i j ) ”
  &&  “ (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  (((y + ((j - 1 ) * sizeof(INT)))) # Int  |-> (Znth (j - 1 ) ys 0))
  **  (IntArray.missing_i y (j - 1 ) 0 n ys )
  **  (IntArray.full x n xs )
  **  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) mixed_table )
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
.

Definition longest_common_sequence_partial_solve_wit_5 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z) (j: Z)  (PreH1 : ((Znth (i - 1 ) xs 0) = (Znth (j - 1 ) ys 0))) (PreH2 : (0 <= (i - 1 ))) (PreH3 : ((i - 1 ) < n)) (PreH4 : (0 <= (j - 1 ))) (PreH5 : ((j - 1 ) < n)) (PreH6 : (0 <= ((stride * i ) + j ))) (PreH7 : (((stride * i ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH8 : (0 <= ((stride * (i - 1 ) ) + (j - 1 ) ))) (PreH9 : (((stride * (i - 1 ) ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH10 : (0 <= ((stride * (i - 1 ) ) + j ))) (PreH11 : (((stride * (i - 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH12 : (0 <= ((stride * i ) + (j - 1 ) ))) (PreH13 : (((stride * i ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH14 : (n <= INT_MAX)) (PreH15 : (n >= INT_MIN)) (PreH16 : (j <= n)) (PreH17 : (stride = (n + 1 ))) (PreH18 : (0 <= n)) (PreH19 : (n <= 1000)) (PreH20 : (((@Zlength Z) (xs)) = n)) (PreH21 : (((@Zlength Z) (ys)) = n)) (PreH22 : (1 <= i)) (PreH23 : (i <= n)) (PreH24 : (1 <= j)) (PreH25 : (j <= (n + 1 ))) (PreH26 : (0 <= ((stride * i ) + j ))) (PreH27 : (((stride * i ) + j ) <= ((n + 1 ) * (n + 1 ) ))) (PreH28 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH29 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH30 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  (IntArray.full y n ys )
  **  (IntArray.full x n xs )
  **  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) mixed_table )
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= n) ”
  &&  “ (LCSNRowProgress xs ys mixed_table table_l n i j ) ”
  &&  “ (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  “ ((Znth (i - 1 ) xs 0) = (Znth (j - 1 ) ys 0)) ”
  &&  “ (0 <= (i - 1 )) ”
  &&  “ ((i - 1 ) < n) ”
  &&  “ (0 <= (j - 1 )) ”
  &&  “ ((j - 1 ) < n) ”
  &&  “ (0 <= ((stride * i ) + j )) ”
  &&  “ (((stride * i ) + j ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (0 <= ((stride * (i - 1 ) ) + (j - 1 ) )) ”
  &&  “ (((stride * (i - 1 ) ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (0 <= ((stride * (i - 1 ) ) + j )) ”
  &&  “ (((stride * (i - 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (0 <= ((stride * i ) + (j - 1 ) )) ”
  &&  “ (((stride * i ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (j <= n) ”
  &&  “ (stride = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (xs)) = n) ”
  &&  “ (((@Zlength Z) (ys)) = n) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= (n + 1 )) ”
  &&  “ (0 <= ((stride * i ) + j )) ”
  &&  “ (((stride * i ) + j ) <= ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (LCSNRowProgress xs ys mixed_table table_l n i j ) ”
  &&  “ (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) mixed_table )
  **  (IntArray.full y n ys )
  **  (IntArray.full x n xs )
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
.

Definition longest_common_sequence_partial_solve_wit_6 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z) (j: Z)  (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH6 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH7 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))) (PreH8 : (((@Znth (@option Z)) ((((n + 1 ) * i ) + j )) (mixed_table) ((@None Z))) = (@None Z))) (PreH9 : (((@Znth (@option Z)) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)))))) (PreH10 : (0 <= ((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)))) (PreH11 : (((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)) <= n)) (PreH12 : ((Znth (i - 1 ) xs 0) = (Znth (j - 1 ) ys 0))) (PreH13 : (0 <= (i - 1 ))) (PreH14 : ((i - 1 ) < n)) (PreH15 : (0 <= (j - 1 ))) (PreH16 : ((j - 1 ) < n)) (PreH17 : (0 <= ((stride * i ) + j ))) (PreH18 : (((stride * i ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH19 : (0 <= ((stride * (i - 1 ) ) + (j - 1 ) ))) (PreH20 : (((stride * (i - 1 ) ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH21 : (0 <= ((stride * (i - 1 ) ) + j ))) (PreH22 : (((stride * (i - 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH23 : (0 <= ((stride * i ) + (j - 1 ) ))) (PreH24 : (((stride * i ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH25 : (n <= INT_MAX)) (PreH26 : (n >= INT_MIN)) (PreH27 : (j <= n)) (PreH28 : (stride = (n + 1 ))) (PreH29 : (0 <= n)) (PreH30 : (n <= 1000)) (PreH31 : (((@Zlength Z) (xs)) = n)) (PreH32 : (((@Zlength Z) (ys)) = n)) (PreH33 : (1 <= i)) (PreH34 : (i <= n)) (PreH35 : (1 <= j)) (PreH36 : (j <= (n + 1 ))) (PreH37 : (0 <= ((stride * i ) + j ))) (PreH38 : (((stride * i ) + j ) <= ((n + 1 ) * (n + 1 ) ))) (PreH39 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH40 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH41 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  (IntArray.mixed_seg ( &( "table" ) ) 0 (((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) ((@sublist (@option Z)) (0) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (mixed_table)) )
  **  (((( &( "table" ) ) + ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)))
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) + 1 ) (((n + 1 ) * i ) + j ) ((@sublist (@option Z)) (((((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) + 1 )) ((((n + 1 ) * i ) + j )) (mixed_table)) )
  **  (IntArray.undef_seg ( &( "table" ) ) (((n + 1 ) * i ) + j ) ((((n + 1 ) * i ) + j ) + 1 ) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * i ) + j ) + 1 ) ((n + 1 ) * (n + 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * i ) + j ) + 1 )) (((n + 1 ) * (n + 1 ) )) (mixed_table)) )
  **  (IntArray.full y n ys )
  **  (IntArray.full x n xs )
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= n) ”
  &&  “ (LCSNRowProgress xs ys mixed_table table_l n i j ) ”
  &&  “ (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (((@Znth (@option Z)) ((((n + 1 ) * i ) + j )) (mixed_table) ((@None Z))) = (@None Z)) ”
  &&  “ (((@Znth (@option Z)) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0))))) ”
  &&  “ (0 <= ((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0))) ”
  &&  “ (((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)) <= n) ”
  &&  “ ((Znth (i - 1 ) xs 0) = (Znth (j - 1 ) ys 0)) ”
  &&  “ (0 <= (i - 1 )) ”
  &&  “ ((i - 1 ) < n) ”
  &&  “ (0 <= (j - 1 )) ”
  &&  “ ((j - 1 ) < n) ”
  &&  “ (0 <= ((stride * i ) + j )) ”
  &&  “ (((stride * i ) + j ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (0 <= ((stride * (i - 1 ) ) + (j - 1 ) )) ”
  &&  “ (((stride * (i - 1 ) ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (0 <= ((stride * (i - 1 ) ) + j )) ”
  &&  “ (((stride * (i - 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (0 <= ((stride * i ) + (j - 1 ) )) ”
  &&  “ (((stride * i ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (j <= n) ”
  &&  “ (stride = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (xs)) = n) ”
  &&  “ (((@Zlength Z) (ys)) = n) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= (n + 1 )) ”
  &&  “ (0 <= ((stride * i ) + j )) ”
  &&  “ (((stride * i ) + j ) <= ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (LCSNRowProgress xs ys mixed_table table_l n i j ) ”
  &&  “ (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  (((( &( "table" ) ) + (((stride * (i - 1 ) ) + (j - 1 ) ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)))
  **  (IntArray.mixed_seg ( &( "table" ) ) 0 (((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) ((@sublist (@option Z)) (0) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (mixed_table)) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) + 1 ) (((n + 1 ) * i ) + j ) ((@sublist (@option Z)) (((((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) + 1 )) ((((n + 1 ) * i ) + j )) (mixed_table)) )
  **  (IntArray.undef_seg ( &( "table" ) ) (((n + 1 ) * i ) + j ) ((((n + 1 ) * i ) + j ) + 1 ) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * i ) + j ) + 1 ) ((n + 1 ) * (n + 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * i ) + j ) + 1 )) (((n + 1 ) * (n + 1 ) )) (mixed_table)) )
  **  (IntArray.full y n ys )
  **  (IntArray.full x n xs )
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
.

Definition longest_common_sequence_partial_solve_wit_7 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z) (j: Z)  (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH6 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH7 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))) (PreH8 : (((@Znth (@option Z)) ((((n + 1 ) * i ) + j )) (mixed_table) ((@None Z))) = (@None Z))) (PreH9 : (((@Znth (@option Z)) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)))))) (PreH10 : (0 <= ((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)))) (PreH11 : (((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)) <= n)) (PreH12 : ((Znth (i - 1 ) xs 0) = (Znth (j - 1 ) ys 0))) (PreH13 : (0 <= (i - 1 ))) (PreH14 : ((i - 1 ) < n)) (PreH15 : (0 <= (j - 1 ))) (PreH16 : ((j - 1 ) < n)) (PreH17 : (0 <= ((stride * i ) + j ))) (PreH18 : (((stride * i ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH19 : (0 <= ((stride * (i - 1 ) ) + (j - 1 ) ))) (PreH20 : (((stride * (i - 1 ) ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH21 : (0 <= ((stride * (i - 1 ) ) + j ))) (PreH22 : (((stride * (i - 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH23 : (0 <= ((stride * i ) + (j - 1 ) ))) (PreH24 : (((stride * i ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH25 : (n <= INT_MAX)) (PreH26 : (n >= INT_MIN)) (PreH27 : (j <= n)) (PreH28 : (stride = (n + 1 ))) (PreH29 : (0 <= n)) (PreH30 : (n <= 1000)) (PreH31 : (((@Zlength Z) (xs)) = n)) (PreH32 : (((@Zlength Z) (ys)) = n)) (PreH33 : (1 <= i)) (PreH34 : (i <= n)) (PreH35 : (1 <= j)) (PreH36 : (j <= (n + 1 ))) (PreH37 : (0 <= ((stride * i ) + j ))) (PreH38 : (((stride * i ) + j ) <= ((n + 1 ) * (n + 1 ) ))) (PreH39 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH40 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH41 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  (((( &( "table" ) ) + (((stride * (i - 1 ) ) + (j - 1 ) ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)))
  **  (IntArray.mixed_seg ( &( "table" ) ) 0 (((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) ((@sublist (@option Z)) (0) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (mixed_table)) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) + 1 ) (((n + 1 ) * i ) + j ) ((@sublist (@option Z)) (((((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) + 1 )) ((((n + 1 ) * i ) + j )) (mixed_table)) )
  **  (IntArray.undef_seg ( &( "table" ) ) (((n + 1 ) * i ) + j ) ((((n + 1 ) * i ) + j ) + 1 ) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * i ) + j ) + 1 ) ((n + 1 ) * (n + 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * i ) + j ) + 1 )) (((n + 1 ) * (n + 1 ) )) (mixed_table)) )
  **  (IntArray.full y n ys )
  **  (IntArray.full x n xs )
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= n) ”
  &&  “ (LCSNRowProgress xs ys mixed_table table_l n i j ) ”
  &&  “ (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (((@Znth (@option Z)) ((((n + 1 ) * i ) + j )) (mixed_table) ((@None Z))) = (@None Z)) ”
  &&  “ (((@Znth (@option Z)) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0))))) ”
  &&  “ (0 <= ((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0))) ”
  &&  “ (((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)) <= n) ”
  &&  “ ((Znth (i - 1 ) xs 0) = (Znth (j - 1 ) ys 0)) ”
  &&  “ (0 <= (i - 1 )) ”
  &&  “ ((i - 1 ) < n) ”
  &&  “ (0 <= (j - 1 )) ”
  &&  “ ((j - 1 ) < n) ”
  &&  “ (0 <= ((stride * i ) + j )) ”
  &&  “ (((stride * i ) + j ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (0 <= ((stride * (i - 1 ) ) + (j - 1 ) )) ”
  &&  “ (((stride * (i - 1 ) ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (0 <= ((stride * (i - 1 ) ) + j )) ”
  &&  “ (((stride * (i - 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (0 <= ((stride * i ) + (j - 1 ) )) ”
  &&  “ (((stride * i ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (j <= n) ”
  &&  “ (stride = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (xs)) = n) ”
  &&  “ (((@Zlength Z) (ys)) = n) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= (n + 1 )) ”
  &&  “ (0 <= ((stride * i ) + j )) ”
  &&  “ (((stride * i ) + j ) <= ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (LCSNRowProgress xs ys mixed_table table_l n i j ) ”
  &&  “ (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  (((( &( "table" ) ) + (((stride * i ) + j ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_missing_i ( &( "table" ) ) ((stride * i ) + j ) (((n + 1 ) * i ) + j ) ((((n + 1 ) * i ) + j ) + 1 ) )
  **  (((( &( "table" ) ) + (((stride * (i - 1 ) ) + (j - 1 ) ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)))
  **  (IntArray.mixed_seg ( &( "table" ) ) 0 (((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) ((@sublist (@option Z)) (0) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (mixed_table)) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) + 1 ) (((n + 1 ) * i ) + j ) ((@sublist (@option Z)) (((((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) + 1 )) ((((n + 1 ) * i ) + j )) (mixed_table)) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * i ) + j ) + 1 ) ((n + 1 ) * (n + 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * i ) + j ) + 1 )) (((n + 1 ) * (n + 1 ) )) (mixed_table)) )
  **  (IntArray.full y n ys )
  **  (IntArray.full x n xs )
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
.

Definition longest_common_sequence_partial_solve_wit_8 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z) (j: Z)  (PreH1 : ((Znth (i - 1 ) xs 0) <> (Znth (j - 1 ) ys 0))) (PreH2 : (0 <= (i - 1 ))) (PreH3 : ((i - 1 ) < n)) (PreH4 : (0 <= (j - 1 ))) (PreH5 : ((j - 1 ) < n)) (PreH6 : (0 <= ((stride * i ) + j ))) (PreH7 : (((stride * i ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH8 : (0 <= ((stride * (i - 1 ) ) + (j - 1 ) ))) (PreH9 : (((stride * (i - 1 ) ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH10 : (0 <= ((stride * (i - 1 ) ) + j ))) (PreH11 : (((stride * (i - 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH12 : (0 <= ((stride * i ) + (j - 1 ) ))) (PreH13 : (((stride * i ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH14 : (n <= INT_MAX)) (PreH15 : (n >= INT_MIN)) (PreH16 : (j <= n)) (PreH17 : (stride = (n + 1 ))) (PreH18 : (0 <= n)) (PreH19 : (n <= 1000)) (PreH20 : (((@Zlength Z) (xs)) = n)) (PreH21 : (((@Zlength Z) (ys)) = n)) (PreH22 : (1 <= i)) (PreH23 : (i <= n)) (PreH24 : (1 <= j)) (PreH25 : (j <= (n + 1 ))) (PreH26 : (0 <= ((stride * i ) + j ))) (PreH27 : (((stride * i ) + j ) <= ((n + 1 ) * (n + 1 ) ))) (PreH28 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH29 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH30 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  (IntArray.full y n ys )
  **  (IntArray.full x n xs )
  **  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) mixed_table )
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= n) ”
  &&  “ (LCSNRowProgress xs ys mixed_table table_l n i j ) ”
  &&  “ (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  “ ((Znth (i - 1 ) xs 0) <> (Znth (j - 1 ) ys 0)) ”
  &&  “ (0 <= (i - 1 )) ”
  &&  “ ((i - 1 ) < n) ”
  &&  “ (0 <= (j - 1 )) ”
  &&  “ ((j - 1 ) < n) ”
  &&  “ (0 <= ((stride * i ) + j )) ”
  &&  “ (((stride * i ) + j ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (0 <= ((stride * (i - 1 ) ) + (j - 1 ) )) ”
  &&  “ (((stride * (i - 1 ) ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (0 <= ((stride * (i - 1 ) ) + j )) ”
  &&  “ (((stride * (i - 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (0 <= ((stride * i ) + (j - 1 ) )) ”
  &&  “ (((stride * i ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (j <= n) ”
  &&  “ (stride = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (xs)) = n) ”
  &&  “ (((@Zlength Z) (ys)) = n) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= (n + 1 )) ”
  &&  “ (0 <= ((stride * i ) + j )) ”
  &&  “ (((stride * i ) + j ) <= ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (LCSNRowProgress xs ys mixed_table table_l n i j ) ”
  &&  “ (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) mixed_table )
  **  (IntArray.full y n ys )
  **  (IntArray.full x n xs )
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
.

Definition longest_common_sequence_partial_solve_wit_9 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z) (j: Z)  (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH6 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH7 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))) (PreH8 : (((@Znth (@option Z)) ((((n + 1 ) * i ) + j )) (mixed_table) ((@None Z))) = (@None Z))) (PreH9 : (((@Znth (@option Z)) ((((n + 1 ) * (i - 1 ) ) + j )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + j )) (table_l) (0)))))) (PreH10 : (((@Znth (@option Z)) ((((n + 1 ) * i ) + (j - 1 ) )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * i ) + (j - 1 ) )) (table_l) (0)))))) (PreH11 : ((Znth (i - 1 ) xs 0) <> (Znth (j - 1 ) ys 0))) (PreH12 : (0 <= (i - 1 ))) (PreH13 : ((i - 1 ) < n)) (PreH14 : (0 <= (j - 1 ))) (PreH15 : ((j - 1 ) < n)) (PreH16 : (0 <= ((stride * i ) + j ))) (PreH17 : (((stride * i ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH18 : (0 <= ((stride * (i - 1 ) ) + (j - 1 ) ))) (PreH19 : (((stride * (i - 1 ) ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH20 : (0 <= ((stride * (i - 1 ) ) + j ))) (PreH21 : (((stride * (i - 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH22 : (0 <= ((stride * i ) + (j - 1 ) ))) (PreH23 : (((stride * i ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH24 : (n <= INT_MAX)) (PreH25 : (n >= INT_MIN)) (PreH26 : (j <= n)) (PreH27 : (stride = (n + 1 ))) (PreH28 : (0 <= n)) (PreH29 : (n <= 1000)) (PreH30 : (((@Zlength Z) (xs)) = n)) (PreH31 : (((@Zlength Z) (ys)) = n)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= (n + 1 ))) (PreH36 : (0 <= ((stride * i ) + j ))) (PreH37 : (((stride * i ) + j ) <= ((n + 1 ) * (n + 1 ) ))) (PreH38 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH39 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH40 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  (IntArray.mixed_seg ( &( "table" ) ) 0 (((n + 1 ) * (i - 1 ) ) + j ) ((@sublist (@option Z)) (0) ((((n + 1 ) * (i - 1 ) ) + j )) (mixed_table)) )
  **  (((( &( "table" ) ) + ((((n + 1 ) * (i - 1 ) ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + j )) (table_l) (0)))
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * (i - 1 ) ) + j ) + 1 ) (((n + 1 ) * i ) + (j - 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * (i - 1 ) ) + j ) + 1 )) ((((n + 1 ) * i ) + (j - 1 ) )) (mixed_table)) )
  **  (((( &( "table" ) ) + ((((n + 1 ) * i ) + (j - 1 ) ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((n + 1 ) * i ) + (j - 1 ) )) (table_l) (0)))
  **  (IntArray.undef_seg ( &( "table" ) ) (((n + 1 ) * i ) + j ) ((((n + 1 ) * i ) + j ) + 1 ) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * i ) + j ) + 1 ) ((n + 1 ) * (n + 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * i ) + j ) + 1 )) (((n + 1 ) * (n + 1 ) )) (mixed_table)) )
  **  (IntArray.full y n ys )
  **  (IntArray.full x n xs )
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= n) ”
  &&  “ (LCSNRowProgress xs ys mixed_table table_l n i j ) ”
  &&  “ (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (((@Znth (@option Z)) ((((n + 1 ) * i ) + j )) (mixed_table) ((@None Z))) = (@None Z)) ”
  &&  “ (((@Znth (@option Z)) ((((n + 1 ) * (i - 1 ) ) + j )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + j )) (table_l) (0))))) ”
  &&  “ (((@Znth (@option Z)) ((((n + 1 ) * i ) + (j - 1 ) )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * i ) + (j - 1 ) )) (table_l) (0))))) ”
  &&  “ ((Znth (i - 1 ) xs 0) <> (Znth (j - 1 ) ys 0)) ”
  &&  “ (0 <= (i - 1 )) ”
  &&  “ ((i - 1 ) < n) ”
  &&  “ (0 <= (j - 1 )) ”
  &&  “ ((j - 1 ) < n) ”
  &&  “ (0 <= ((stride * i ) + j )) ”
  &&  “ (((stride * i ) + j ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (0 <= ((stride * (i - 1 ) ) + (j - 1 ) )) ”
  &&  “ (((stride * (i - 1 ) ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (0 <= ((stride * (i - 1 ) ) + j )) ”
  &&  “ (((stride * (i - 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (0 <= ((stride * i ) + (j - 1 ) )) ”
  &&  “ (((stride * i ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (j <= n) ”
  &&  “ (stride = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (xs)) = n) ”
  &&  “ (((@Zlength Z) (ys)) = n) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= (n + 1 )) ”
  &&  “ (0 <= ((stride * i ) + j )) ”
  &&  “ (((stride * i ) + j ) <= ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (LCSNRowProgress xs ys mixed_table table_l n i j ) ”
  &&  “ (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  (((( &( "table" ) ) + (((stride * (i - 1 ) ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * (i - 1 ) ) + j )) (table_l) (0)))
  **  (IntArray.mixed_seg ( &( "table" ) ) 0 (((n + 1 ) * (i - 1 ) ) + j ) ((@sublist (@option Z)) (0) ((((n + 1 ) * (i - 1 ) ) + j )) (mixed_table)) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * (i - 1 ) ) + j ) + 1 ) (((n + 1 ) * i ) + (j - 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * (i - 1 ) ) + j ) + 1 )) ((((n + 1 ) * i ) + (j - 1 ) )) (mixed_table)) )
  **  (((( &( "table" ) ) + ((((n + 1 ) * i ) + (j - 1 ) ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((n + 1 ) * i ) + (j - 1 ) )) (table_l) (0)))
  **  (IntArray.undef_seg ( &( "table" ) ) (((n + 1 ) * i ) + j ) ((((n + 1 ) * i ) + j ) + 1 ) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * i ) + j ) + 1 ) ((n + 1 ) * (n + 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * i ) + j ) + 1 )) (((n + 1 ) * (n + 1 ) )) (mixed_table)) )
  **  (IntArray.full y n ys )
  **  (IntArray.full x n xs )
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
.

Definition longest_common_sequence_partial_solve_wit_10 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z) (j: Z)  (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH6 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH7 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))) (PreH8 : (((@Znth (@option Z)) ((((n + 1 ) * i ) + j )) (mixed_table) ((@None Z))) = (@None Z))) (PreH9 : (((@Znth (@option Z)) ((((n + 1 ) * (i - 1 ) ) + j )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + j )) (table_l) (0)))))) (PreH10 : (((@Znth (@option Z)) ((((n + 1 ) * i ) + (j - 1 ) )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * i ) + (j - 1 ) )) (table_l) (0)))))) (PreH11 : ((Znth (i - 1 ) xs 0) <> (Znth (j - 1 ) ys 0))) (PreH12 : (0 <= (i - 1 ))) (PreH13 : ((i - 1 ) < n)) (PreH14 : (0 <= (j - 1 ))) (PreH15 : ((j - 1 ) < n)) (PreH16 : (0 <= ((stride * i ) + j ))) (PreH17 : (((stride * i ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH18 : (0 <= ((stride * (i - 1 ) ) + (j - 1 ) ))) (PreH19 : (((stride * (i - 1 ) ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH20 : (0 <= ((stride * (i - 1 ) ) + j ))) (PreH21 : (((stride * (i - 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH22 : (0 <= ((stride * i ) + (j - 1 ) ))) (PreH23 : (((stride * i ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH24 : (n <= INT_MAX)) (PreH25 : (n >= INT_MIN)) (PreH26 : (j <= n)) (PreH27 : (stride = (n + 1 ))) (PreH28 : (0 <= n)) (PreH29 : (n <= 1000)) (PreH30 : (((@Zlength Z) (xs)) = n)) (PreH31 : (((@Zlength Z) (ys)) = n)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= (n + 1 ))) (PreH36 : (0 <= ((stride * i ) + j ))) (PreH37 : (((stride * i ) + j ) <= ((n + 1 ) * (n + 1 ) ))) (PreH38 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH39 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH40 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  (((( &( "table" ) ) + (((stride * (i - 1 ) ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * (i - 1 ) ) + j )) (table_l) (0)))
  **  (IntArray.mixed_seg ( &( "table" ) ) 0 (((n + 1 ) * (i - 1 ) ) + j ) ((@sublist (@option Z)) (0) ((((n + 1 ) * (i - 1 ) ) + j )) (mixed_table)) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * (i - 1 ) ) + j ) + 1 ) (((n + 1 ) * i ) + (j - 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * (i - 1 ) ) + j ) + 1 )) ((((n + 1 ) * i ) + (j - 1 ) )) (mixed_table)) )
  **  (((( &( "table" ) ) + ((((n + 1 ) * i ) + (j - 1 ) ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((n + 1 ) * i ) + (j - 1 ) )) (table_l) (0)))
  **  (IntArray.undef_seg ( &( "table" ) ) (((n + 1 ) * i ) + j ) ((((n + 1 ) * i ) + j ) + 1 ) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * i ) + j ) + 1 ) ((n + 1 ) * (n + 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * i ) + j ) + 1 )) (((n + 1 ) * (n + 1 ) )) (mixed_table)) )
  **  (IntArray.full y n ys )
  **  (IntArray.full x n xs )
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= n) ”
  &&  “ (LCSNRowProgress xs ys mixed_table table_l n i j ) ”
  &&  “ (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (((@Znth (@option Z)) ((((n + 1 ) * i ) + j )) (mixed_table) ((@None Z))) = (@None Z)) ”
  &&  “ (((@Znth (@option Z)) ((((n + 1 ) * (i - 1 ) ) + j )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + j )) (table_l) (0))))) ”
  &&  “ (((@Znth (@option Z)) ((((n + 1 ) * i ) + (j - 1 ) )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * i ) + (j - 1 ) )) (table_l) (0))))) ”
  &&  “ ((Znth (i - 1 ) xs 0) <> (Znth (j - 1 ) ys 0)) ”
  &&  “ (0 <= (i - 1 )) ”
  &&  “ ((i - 1 ) < n) ”
  &&  “ (0 <= (j - 1 )) ”
  &&  “ ((j - 1 ) < n) ”
  &&  “ (0 <= ((stride * i ) + j )) ”
  &&  “ (((stride * i ) + j ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (0 <= ((stride * (i - 1 ) ) + (j - 1 ) )) ”
  &&  “ (((stride * (i - 1 ) ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (0 <= ((stride * (i - 1 ) ) + j )) ”
  &&  “ (((stride * (i - 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (0 <= ((stride * i ) + (j - 1 ) )) ”
  &&  “ (((stride * i ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (j <= n) ”
  &&  “ (stride = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (xs)) = n) ”
  &&  “ (((@Zlength Z) (ys)) = n) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= (n + 1 )) ”
  &&  “ (0 <= ((stride * i ) + j )) ”
  &&  “ (((stride * i ) + j ) <= ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (LCSNRowProgress xs ys mixed_table table_l n i j ) ”
  &&  “ (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  (((( &( "table" ) ) + (((stride * i ) + (j - 1 ) ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * i ) + (j - 1 ) )) (table_l) (0)))
  **  (((( &( "table" ) ) + (((stride * (i - 1 ) ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * (i - 1 ) ) + j )) (table_l) (0)))
  **  (IntArray.mixed_seg ( &( "table" ) ) 0 (((n + 1 ) * (i - 1 ) ) + j ) ((@sublist (@option Z)) (0) ((((n + 1 ) * (i - 1 ) ) + j )) (mixed_table)) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * (i - 1 ) ) + j ) + 1 ) (((n + 1 ) * i ) + (j - 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * (i - 1 ) ) + j ) + 1 )) ((((n + 1 ) * i ) + (j - 1 ) )) (mixed_table)) )
  **  (IntArray.undef_seg ( &( "table" ) ) (((n + 1 ) * i ) + j ) ((((n + 1 ) * i ) + j ) + 1 ) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * i ) + j ) + 1 ) ((n + 1 ) * (n + 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * i ) + j ) + 1 )) (((n + 1 ) * (n + 1 ) )) (mixed_table)) )
  **  (IntArray.full y n ys )
  **  (IntArray.full x n xs )
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
.

Definition longest_common_sequence_partial_solve_wit_11 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z) (j: Z)  (PreH1 : (((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * (i - 1 ) ) + j )) (table_l) (0)) >= ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * i ) + (j - 1 ) )) (table_l) (0)))) (PreH2 : (1 <= i)) (PreH3 : (i <= n)) (PreH4 : (1 <= j)) (PreH5 : (j <= n)) (PreH6 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH7 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH8 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))) (PreH9 : (((@Znth (@option Z)) ((((n + 1 ) * i ) + j )) (mixed_table) ((@None Z))) = (@None Z))) (PreH10 : (((@Znth (@option Z)) ((((n + 1 ) * (i - 1 ) ) + j )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + j )) (table_l) (0)))))) (PreH11 : (((@Znth (@option Z)) ((((n + 1 ) * i ) + (j - 1 ) )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * i ) + (j - 1 ) )) (table_l) (0)))))) (PreH12 : ((Znth (i - 1 ) xs 0) <> (Znth (j - 1 ) ys 0))) (PreH13 : (0 <= (i - 1 ))) (PreH14 : ((i - 1 ) < n)) (PreH15 : (0 <= (j - 1 ))) (PreH16 : ((j - 1 ) < n)) (PreH17 : (0 <= ((stride * i ) + j ))) (PreH18 : (((stride * i ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH19 : (0 <= ((stride * (i - 1 ) ) + (j - 1 ) ))) (PreH20 : (((stride * (i - 1 ) ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH21 : (0 <= ((stride * (i - 1 ) ) + j ))) (PreH22 : (((stride * (i - 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH23 : (0 <= ((stride * i ) + (j - 1 ) ))) (PreH24 : (((stride * i ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH25 : (n <= INT_MAX)) (PreH26 : (n >= INT_MIN)) (PreH27 : (j <= n)) (PreH28 : (stride = (n + 1 ))) (PreH29 : (0 <= n)) (PreH30 : (n <= 1000)) (PreH31 : (((@Zlength Z) (xs)) = n)) (PreH32 : (((@Zlength Z) (ys)) = n)) (PreH33 : (1 <= i)) (PreH34 : (i <= n)) (PreH35 : (1 <= j)) (PreH36 : (j <= (n + 1 ))) (PreH37 : (0 <= ((stride * i ) + j ))) (PreH38 : (((stride * i ) + j ) <= ((n + 1 ) * (n + 1 ) ))) (PreH39 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH40 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH41 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  (((( &( "table" ) ) + (((stride * i ) + (j - 1 ) ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * i ) + (j - 1 ) )) (table_l) (0)))
  **  (((( &( "table" ) ) + (((stride * (i - 1 ) ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * (i - 1 ) ) + j )) (table_l) (0)))
  **  (IntArray.mixed_seg ( &( "table" ) ) 0 (((n + 1 ) * (i - 1 ) ) + j ) ((@sublist (@option Z)) (0) ((((n + 1 ) * (i - 1 ) ) + j )) (mixed_table)) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * (i - 1 ) ) + j ) + 1 ) (((n + 1 ) * i ) + (j - 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * (i - 1 ) ) + j ) + 1 )) ((((n + 1 ) * i ) + (j - 1 ) )) (mixed_table)) )
  **  (IntArray.undef_seg ( &( "table" ) ) (((n + 1 ) * i ) + j ) ((((n + 1 ) * i ) + j ) + 1 ) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * i ) + j ) + 1 ) ((n + 1 ) * (n + 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * i ) + j ) + 1 )) (((n + 1 ) * (n + 1 ) )) (mixed_table)) )
  **  (IntArray.full y n ys )
  **  (IntArray.full x n xs )
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  “ (((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * (i - 1 ) ) + j )) (table_l) (0)) >= ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * i ) + (j - 1 ) )) (table_l) (0))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= n) ”
  &&  “ (LCSNRowProgress xs ys mixed_table table_l n i j ) ”
  &&  “ (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (((@Znth (@option Z)) ((((n + 1 ) * i ) + j )) (mixed_table) ((@None Z))) = (@None Z)) ”
  &&  “ (((@Znth (@option Z)) ((((n + 1 ) * (i - 1 ) ) + j )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + j )) (table_l) (0))))) ”
  &&  “ (((@Znth (@option Z)) ((((n + 1 ) * i ) + (j - 1 ) )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * i ) + (j - 1 ) )) (table_l) (0))))) ”
  &&  “ ((Znth (i - 1 ) xs 0) <> (Znth (j - 1 ) ys 0)) ”
  &&  “ (0 <= (i - 1 )) ”
  &&  “ ((i - 1 ) < n) ”
  &&  “ (0 <= (j - 1 )) ”
  &&  “ ((j - 1 ) < n) ”
  &&  “ (0 <= ((stride * i ) + j )) ”
  &&  “ (((stride * i ) + j ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (0 <= ((stride * (i - 1 ) ) + (j - 1 ) )) ”
  &&  “ (((stride * (i - 1 ) ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (0 <= ((stride * (i - 1 ) ) + j )) ”
  &&  “ (((stride * (i - 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (0 <= ((stride * i ) + (j - 1 ) )) ”
  &&  “ (((stride * i ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (j <= n) ”
  &&  “ (stride = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (xs)) = n) ”
  &&  “ (((@Zlength Z) (ys)) = n) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= (n + 1 )) ”
  &&  “ (0 <= ((stride * i ) + j )) ”
  &&  “ (((stride * i ) + j ) <= ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (LCSNRowProgress xs ys mixed_table table_l n i j ) ”
  &&  “ (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  (((( &( "table" ) ) + (((stride * i ) + j ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_missing_i ( &( "table" ) ) ((stride * i ) + j ) (((n + 1 ) * i ) + j ) ((((n + 1 ) * i ) + j ) + 1 ) )
  **  (((( &( "table" ) ) + (((stride * i ) + (j - 1 ) ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * i ) + (j - 1 ) )) (table_l) (0)))
  **  (((( &( "table" ) ) + (((stride * (i - 1 ) ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * (i - 1 ) ) + j )) (table_l) (0)))
  **  (IntArray.mixed_seg ( &( "table" ) ) 0 (((n + 1 ) * (i - 1 ) ) + j ) ((@sublist (@option Z)) (0) ((((n + 1 ) * (i - 1 ) ) + j )) (mixed_table)) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * (i - 1 ) ) + j ) + 1 ) (((n + 1 ) * i ) + (j - 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * (i - 1 ) ) + j ) + 1 )) ((((n + 1 ) * i ) + (j - 1 ) )) (mixed_table)) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * i ) + j ) + 1 ) ((n + 1 ) * (n + 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * i ) + j ) + 1 )) (((n + 1 ) * (n + 1 ) )) (mixed_table)) )
  **  (IntArray.full y n ys )
  **  (IntArray.full x n xs )
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
.

Definition longest_common_sequence_partial_solve_wit_12 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z) (i: Z) (j: Z)  (PreH1 : (((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * (i - 1 ) ) + j )) (table_l) (0)) < ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * i ) + (j - 1 ) )) (table_l) (0)))) (PreH2 : (1 <= i)) (PreH3 : (i <= n)) (PreH4 : (1 <= j)) (PreH5 : (j <= n)) (PreH6 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH7 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH8 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))) (PreH9 : (((@Znth (@option Z)) ((((n + 1 ) * i ) + j )) (mixed_table) ((@None Z))) = (@None Z))) (PreH10 : (((@Znth (@option Z)) ((((n + 1 ) * (i - 1 ) ) + j )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + j )) (table_l) (0)))))) (PreH11 : (((@Znth (@option Z)) ((((n + 1 ) * i ) + (j - 1 ) )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * i ) + (j - 1 ) )) (table_l) (0)))))) (PreH12 : ((Znth (i - 1 ) xs 0) <> (Znth (j - 1 ) ys 0))) (PreH13 : (0 <= (i - 1 ))) (PreH14 : ((i - 1 ) < n)) (PreH15 : (0 <= (j - 1 ))) (PreH16 : ((j - 1 ) < n)) (PreH17 : (0 <= ((stride * i ) + j ))) (PreH18 : (((stride * i ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH19 : (0 <= ((stride * (i - 1 ) ) + (j - 1 ) ))) (PreH20 : (((stride * (i - 1 ) ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH21 : (0 <= ((stride * (i - 1 ) ) + j ))) (PreH22 : (((stride * (i - 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH23 : (0 <= ((stride * i ) + (j - 1 ) ))) (PreH24 : (((stride * i ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH25 : (n <= INT_MAX)) (PreH26 : (n >= INT_MIN)) (PreH27 : (j <= n)) (PreH28 : (stride = (n + 1 ))) (PreH29 : (0 <= n)) (PreH30 : (n <= 1000)) (PreH31 : (((@Zlength Z) (xs)) = n)) (PreH32 : (((@Zlength Z) (ys)) = n)) (PreH33 : (1 <= i)) (PreH34 : (i <= n)) (PreH35 : (1 <= j)) (PreH36 : (j <= (n + 1 ))) (PreH37 : (0 <= ((stride * i ) + j ))) (PreH38 : (((stride * i ) + j ) <= ((n + 1 ) * (n + 1 ) ))) (PreH39 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH40 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH41 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  (((( &( "table" ) ) + (((stride * i ) + (j - 1 ) ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * i ) + (j - 1 ) )) (table_l) (0)))
  **  (((( &( "table" ) ) + (((stride * (i - 1 ) ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * (i - 1 ) ) + j )) (table_l) (0)))
  **  (IntArray.mixed_seg ( &( "table" ) ) 0 (((n + 1 ) * (i - 1 ) ) + j ) ((@sublist (@option Z)) (0) ((((n + 1 ) * (i - 1 ) ) + j )) (mixed_table)) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * (i - 1 ) ) + j ) + 1 ) (((n + 1 ) * i ) + (j - 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * (i - 1 ) ) + j ) + 1 )) ((((n + 1 ) * i ) + (j - 1 ) )) (mixed_table)) )
  **  (IntArray.undef_seg ( &( "table" ) ) (((n + 1 ) * i ) + j ) ((((n + 1 ) * i ) + j ) + 1 ) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * i ) + j ) + 1 ) ((n + 1 ) * (n + 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * i ) + j ) + 1 )) (((n + 1 ) * (n + 1 ) )) (mixed_table)) )
  **  (IntArray.full y n ys )
  **  (IntArray.full x n xs )
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  “ (((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * (i - 1 ) ) + j )) (table_l) (0)) < ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * i ) + (j - 1 ) )) (table_l) (0))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= n) ”
  &&  “ (LCSNRowProgress xs ys mixed_table table_l n i j ) ”
  &&  “ (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (((@Znth (@option Z)) ((((n + 1 ) * i ) + j )) (mixed_table) ((@None Z))) = (@None Z)) ”
  &&  “ (((@Znth (@option Z)) ((((n + 1 ) * (i - 1 ) ) + j )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + j )) (table_l) (0))))) ”
  &&  “ (((@Znth (@option Z)) ((((n + 1 ) * i ) + (j - 1 ) )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * i ) + (j - 1 ) )) (table_l) (0))))) ”
  &&  “ ((Znth (i - 1 ) xs 0) <> (Znth (j - 1 ) ys 0)) ”
  &&  “ (0 <= (i - 1 )) ”
  &&  “ ((i - 1 ) < n) ”
  &&  “ (0 <= (j - 1 )) ”
  &&  “ ((j - 1 ) < n) ”
  &&  “ (0 <= ((stride * i ) + j )) ”
  &&  “ (((stride * i ) + j ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (0 <= ((stride * (i - 1 ) ) + (j - 1 ) )) ”
  &&  “ (((stride * (i - 1 ) ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (0 <= ((stride * (i - 1 ) ) + j )) ”
  &&  “ (((stride * (i - 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (0 <= ((stride * i ) + (j - 1 ) )) ”
  &&  “ (((stride * i ) + (j - 1 ) ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (j <= n) ”
  &&  “ (stride = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (xs)) = n) ”
  &&  “ (((@Zlength Z) (ys)) = n) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= (n + 1 )) ”
  &&  “ (0 <= ((stride * i ) + j )) ”
  &&  “ (((stride * i ) + j ) <= ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (LCSNRowProgress xs ys mixed_table table_l n i j ) ”
  &&  “ (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  (((( &( "table" ) ) + (((stride * i ) + j ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_missing_i ( &( "table" ) ) ((stride * i ) + j ) (((n + 1 ) * i ) + j ) ((((n + 1 ) * i ) + j ) + 1 ) )
  **  (((( &( "table" ) ) + (((stride * i ) + (j - 1 ) ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * i ) + (j - 1 ) )) (table_l) (0)))
  **  (((( &( "table" ) ) + (((stride * (i - 1 ) ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((((@Zlength Z) (xs)) + 1 ) * (i - 1 ) ) + j )) (table_l) (0)))
  **  (IntArray.mixed_seg ( &( "table" ) ) 0 (((n + 1 ) * (i - 1 ) ) + j ) ((@sublist (@option Z)) (0) ((((n + 1 ) * (i - 1 ) ) + j )) (mixed_table)) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * (i - 1 ) ) + j ) + 1 ) (((n + 1 ) * i ) + (j - 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * (i - 1 ) ) + j ) + 1 )) ((((n + 1 ) * i ) + (j - 1 ) )) (mixed_table)) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * i ) + j ) + 1 ) ((n + 1 ) * (n + 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * i ) + j ) + 1 )) (((n + 1 ) * (n + 1 ) )) (mixed_table)) )
  **  (IntArray.full y n ys )
  **  (IntArray.full x n xs )
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
.

Definition longest_common_sequence_partial_solve_wit_13 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (stride: Z)  (PreH1 : (stride = (n + 1 ))) (PreH2 : (0 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Z) (xs)) = n)) (PreH5 : (((@Zlength Z) (ys)) = n)) (PreH6 : (LCSNRowsProgress xs ys mixed_table table_l n (n + 1 ) )) (PreH7 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH8 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))) (PreH9 : (LCSNTableResult xs ys n table_l )) (PreH10 : (0 <= ((stride * n ) + n ))) (PreH11 : (((stride * n ) + n ) < ((n + 1 ) * (n + 1 ) ))),
  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) table_l )
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
|--
  “ (stride = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (xs)) = n) ”
  &&  “ (((@Zlength Z) (ys)) = n) ”
  &&  “ (LCSNRowsProgress xs ys mixed_table table_l n (n + 1 ) ) ”
  &&  “ (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (LCSNTableResult xs ys n table_l ) ”
  &&  “ (0 <= ((stride * n ) + n )) ”
  &&  “ (((stride * n ) + n ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  (((( &( "table" ) ) + (((stride * n ) + n ) * sizeof(INT)))) # Int  |-> (Znth ((stride * n ) + n ) table_l 0))
  **  (IntArray.missing_i ( &( "table" ) ) ((stride * n ) + n ) 0 ((n + 1 ) * (n + 1 ) ) table_l )
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.undef_seg ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) 1002001 )
.

Definition longest_common_sequence_which_implies_wit_1 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (i: Z) (j: Z)  (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH6 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH7 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) mixed_table )
|--
  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= n) ”
  &&  “ (LCSNRowProgress xs ys mixed_table table_l n i j ) ”
  &&  “ (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (((@Znth (@option Z)) ((((n + 1 ) * i ) + j )) (mixed_table) ((@None Z))) = (@None Z)) ”
  &&  “ (((@Znth (@option Z)) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0))))) ”
  &&  “ (0 <= ((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0))) ”
  &&  “ (((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)) <= n) ”
  &&  (IntArray.mixed_seg ( &( "table" ) ) 0 (((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) ((@sublist (@option Z)) (0) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (mixed_table)) )
  **  (((( &( "table" ) ) + ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)))
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) + 1 ) (((n + 1 ) * i ) + j ) ((@sublist (@option Z)) (((((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) + 1 )) ((((n + 1 ) * i ) + j )) (mixed_table)) )
  **  (IntArray.undef_seg ( &( "table" ) ) (((n + 1 ) * i ) + j ) ((((n + 1 ) * i ) + j ) + 1 ) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * i ) + j ) + 1 ) ((n + 1 ) * (n + 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * i ) + j ) + 1 )) (((n + 1 ) * (n + 1 ) )) (mixed_table)) )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (i: Z) (j: Z)  (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH6 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH7 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) mixed_table )
|--
  “ (((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)) <= n) ”
  &&  “ (0 <= ((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0))) ”
  &&  “ (((@Znth (@option Z)) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0))))) ”
  &&  “ (((@Znth (@option Z)) ((((n + 1 ) * i ) + j )) (mixed_table) ((@None Z))) = (@None Z)) ”
  &&  (IntArray.mixed_seg ( &( "table" ) ) 0 (((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) ((@sublist (@option Z)) (0) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (mixed_table)) )
  **  (((( &( "table" ) ) + ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)))
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) + 1 ) (((n + 1 ) * i ) + j ) ((@sublist (@option Z)) (((((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) + 1 )) ((((n + 1 ) * i ) + j )) (mixed_table)) )
  **  (IntArray.undef_seg ( &( "table" ) ) (((n + 1 ) * i ) + j ) ((((n + 1 ) * i ) + j ) + 1 ) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * i ) + j ) + 1 ) ((n + 1 ) * (n + 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * i ) + j ) + 1 )) (((n + 1 ) * (n + 1 ) )) (mixed_table)) )
).

Definition longest_common_sequence_which_implies_wit_1_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (i: Z) (j: Z)  (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH6 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH7 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) mixed_table )
|--
  “ (((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)) <= n) ”
.

Definition longest_common_sequence_which_implies_wit_1_split_goal_2 :=
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (i: Z) (j: Z)  (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH6 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH7 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) mixed_table )
|--
  “ (0 <= ((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0))) ”
.

Definition longest_common_sequence_which_implies_wit_1_split_goal_3 :=
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (i: Z) (j: Z)  (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH6 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH7 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) mixed_table )
|--
  “ (((@Znth (@option Z)) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0))))) ”
.

Definition longest_common_sequence_which_implies_wit_1_split_goal_4 :=
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (i: Z) (j: Z)  (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH6 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH7 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) mixed_table )
|--
  “ (((@Znth (@option Z)) ((((n + 1 ) * i ) + j )) (mixed_table) ((@None Z))) = (@None Z)) ”
.

Definition longest_common_sequence_which_implies_wit_1_split_goal_spatial :=
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (i: Z) (j: Z)  (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH6 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH7 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) mixed_table )
|--
  (IntArray.mixed_seg ( &( "table" ) ) 0 (((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) ((@sublist (@option Z)) (0) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (mixed_table)) )
  **  (((( &( "table" ) ) + ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) )) (table_l) (0)))
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) + 1 ) (((n + 1 ) * i ) + j ) ((@sublist (@option Z)) (((((n + 1 ) * (i - 1 ) ) + (j - 1 ) ) + 1 )) ((((n + 1 ) * i ) + j )) (mixed_table)) )
  **  (IntArray.undef_seg ( &( "table" ) ) (((n + 1 ) * i ) + j ) ((((n + 1 ) * i ) + j ) + 1 ) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * i ) + j ) + 1 ) ((n + 1 ) * (n + 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * i ) + j ) + 1 )) (((n + 1 ) * (n + 1 ) )) (mixed_table)) )
.

Definition longest_common_sequence_which_implies_wit_2 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (i: Z) (j: Z)  (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH6 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH7 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) mixed_table )
|--
  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= n) ”
  &&  “ (LCSNRowProgress xs ys mixed_table table_l n i j ) ”
  &&  “ (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (((@Znth (@option Z)) ((((n + 1 ) * i ) + j )) (mixed_table) ((@None Z))) = (@None Z)) ”
  &&  “ (((@Znth (@option Z)) ((((n + 1 ) * (i - 1 ) ) + j )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + j )) (table_l) (0))))) ”
  &&  “ (((@Znth (@option Z)) ((((n + 1 ) * i ) + (j - 1 ) )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * i ) + (j - 1 ) )) (table_l) (0))))) ”
  &&  (IntArray.mixed_seg ( &( "table" ) ) 0 (((n + 1 ) * (i - 1 ) ) + j ) ((@sublist (@option Z)) (0) ((((n + 1 ) * (i - 1 ) ) + j )) (mixed_table)) )
  **  (((( &( "table" ) ) + ((((n + 1 ) * (i - 1 ) ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + j )) (table_l) (0)))
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * (i - 1 ) ) + j ) + 1 ) (((n + 1 ) * i ) + (j - 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * (i - 1 ) ) + j ) + 1 )) ((((n + 1 ) * i ) + (j - 1 ) )) (mixed_table)) )
  **  (((( &( "table" ) ) + ((((n + 1 ) * i ) + (j - 1 ) ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((n + 1 ) * i ) + (j - 1 ) )) (table_l) (0)))
  **  (IntArray.undef_seg ( &( "table" ) ) (((n + 1 ) * i ) + j ) ((((n + 1 ) * i ) + j ) + 1 ) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * i ) + j ) + 1 ) ((n + 1 ) * (n + 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * i ) + j ) + 1 )) (((n + 1 ) * (n + 1 ) )) (mixed_table)) )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (i: Z) (j: Z)  (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH6 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH7 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) mixed_table )
|--
  “ (((@Znth (@option Z)) ((((n + 1 ) * i ) + (j - 1 ) )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * i ) + (j - 1 ) )) (table_l) (0))))) ”
  &&  “ (((@Znth (@option Z)) ((((n + 1 ) * (i - 1 ) ) + j )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + j )) (table_l) (0))))) ”
  &&  “ (((@Znth (@option Z)) ((((n + 1 ) * i ) + j )) (mixed_table) ((@None Z))) = (@None Z)) ”
  &&  (IntArray.mixed_seg ( &( "table" ) ) 0 (((n + 1 ) * (i - 1 ) ) + j ) ((@sublist (@option Z)) (0) ((((n + 1 ) * (i - 1 ) ) + j )) (mixed_table)) )
  **  (((( &( "table" ) ) + ((((n + 1 ) * (i - 1 ) ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + j )) (table_l) (0)))
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * (i - 1 ) ) + j ) + 1 ) (((n + 1 ) * i ) + (j - 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * (i - 1 ) ) + j ) + 1 )) ((((n + 1 ) * i ) + (j - 1 ) )) (mixed_table)) )
  **  (((( &( "table" ) ) + ((((n + 1 ) * i ) + (j - 1 ) ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((n + 1 ) * i ) + (j - 1 ) )) (table_l) (0)))
  **  (IntArray.undef_seg ( &( "table" ) ) (((n + 1 ) * i ) + j ) ((((n + 1 ) * i ) + j ) + 1 ) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * i ) + j ) + 1 ) ((n + 1 ) * (n + 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * i ) + j ) + 1 )) (((n + 1 ) * (n + 1 ) )) (mixed_table)) )
).

Definition longest_common_sequence_which_implies_wit_2_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (i: Z) (j: Z)  (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH6 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH7 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) mixed_table )
|--
  “ (((@Znth (@option Z)) ((((n + 1 ) * i ) + (j - 1 ) )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * i ) + (j - 1 ) )) (table_l) (0))))) ”
.

Definition longest_common_sequence_which_implies_wit_2_split_goal_2 :=
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (i: Z) (j: Z)  (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH6 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH7 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) mixed_table )
|--
  “ (((@Znth (@option Z)) ((((n + 1 ) * (i - 1 ) ) + j )) (mixed_table) ((@None Z))) = ((@Some Z) (((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + j )) (table_l) (0))))) ”
.

Definition longest_common_sequence_which_implies_wit_2_split_goal_3 :=
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (i: Z) (j: Z)  (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH6 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH7 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) mixed_table )
|--
  “ (((@Znth (@option Z)) ((((n + 1 ) * i ) + j )) (mixed_table) ((@None Z))) = (@None Z)) ”
.

Definition longest_common_sequence_which_implies_wit_2_split_goal_spatial :=
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (mixed_table: (@list (@option Z))) (table_l: (@list Z)) (i: Z) (j: Z)  (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j )) (PreH6 : (((@Zlength (@option Z)) (mixed_table)) = ((n + 1 ) * (n + 1 ) ))) (PreH7 : (((@Zlength Z) (table_l)) = ((n + 1 ) * (n + 1 ) ))),
  (IntArray.mixed_full ( &( "table" ) ) ((n + 1 ) * (n + 1 ) ) mixed_table )
|--
  (IntArray.mixed_seg ( &( "table" ) ) 0 (((n + 1 ) * (i - 1 ) ) + j ) ((@sublist (@option Z)) (0) ((((n + 1 ) * (i - 1 ) ) + j )) (mixed_table)) )
  **  (((( &( "table" ) ) + ((((n + 1 ) * (i - 1 ) ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((n + 1 ) * (i - 1 ) ) + j )) (table_l) (0)))
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * (i - 1 ) ) + j ) + 1 ) (((n + 1 ) * i ) + (j - 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * (i - 1 ) ) + j ) + 1 )) ((((n + 1 ) * i ) + (j - 1 ) )) (mixed_table)) )
  **  (((( &( "table" ) ) + ((((n + 1 ) * i ) + (j - 1 ) ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((((n + 1 ) * i ) + (j - 1 ) )) (table_l) (0)))
  **  (IntArray.undef_seg ( &( "table" ) ) (((n + 1 ) * i ) + j ) ((((n + 1 ) * i ) + j ) + 1 ) )
  **  (IntArray.mixed_seg ( &( "table" ) ) ((((n + 1 ) * i ) + j ) + 1 ) ((n + 1 ) * (n + 1 ) ) ((@sublist (@option Z)) (((((n + 1 ) * i ) + j ) + 1 )) (((n + 1 ) * (n + 1 ) )) (mixed_table)) )
.

Module Type VC_Correct.


Axiom proof_of_longest_common_sequence_safety_wit_1 : longest_common_sequence_safety_wit_1.
Axiom proof_of_longest_common_sequence_safety_wit_2 : longest_common_sequence_safety_wit_2.
Axiom proof_of_longest_common_sequence_safety_wit_3 : longest_common_sequence_safety_wit_3.
Axiom proof_of_longest_common_sequence_safety_wit_4 : longest_common_sequence_safety_wit_4.
Axiom proof_of_longest_common_sequence_safety_wit_5 : longest_common_sequence_safety_wit_5.
Axiom proof_of_longest_common_sequence_safety_wit_6 : longest_common_sequence_safety_wit_6.
Axiom proof_of_longest_common_sequence_safety_wit_7 : longest_common_sequence_safety_wit_7.
Axiom proof_of_longest_common_sequence_safety_wit_8 : longest_common_sequence_safety_wit_8.
Axiom proof_of_longest_common_sequence_safety_wit_9 : longest_common_sequence_safety_wit_9.
Axiom proof_of_longest_common_sequence_safety_wit_10 : longest_common_sequence_safety_wit_10.
Axiom proof_of_longest_common_sequence_safety_wit_11 : longest_common_sequence_safety_wit_11.
Axiom proof_of_longest_common_sequence_safety_wit_12 : longest_common_sequence_safety_wit_12.
Axiom proof_of_longest_common_sequence_safety_wit_13 : longest_common_sequence_safety_wit_13.
Axiom proof_of_longest_common_sequence_safety_wit_14 : longest_common_sequence_safety_wit_14.
Axiom proof_of_longest_common_sequence_safety_wit_15 : longest_common_sequence_safety_wit_15.
Axiom proof_of_longest_common_sequence_safety_wit_16 : longest_common_sequence_safety_wit_16.
Axiom proof_of_longest_common_sequence_safety_wit_17 : longest_common_sequence_safety_wit_17.
Axiom proof_of_longest_common_sequence_safety_wit_18 : longest_common_sequence_safety_wit_18.
Axiom proof_of_longest_common_sequence_safety_wit_19 : longest_common_sequence_safety_wit_19.
Axiom proof_of_longest_common_sequence_safety_wit_20 : longest_common_sequence_safety_wit_20.
Axiom proof_of_longest_common_sequence_safety_wit_21 : longest_common_sequence_safety_wit_21.
Axiom proof_of_longest_common_sequence_safety_wit_22 : longest_common_sequence_safety_wit_22.
Axiom proof_of_longest_common_sequence_safety_wit_23 : longest_common_sequence_safety_wit_23.
Axiom proof_of_longest_common_sequence_safety_wit_24 : longest_common_sequence_safety_wit_24.
Axiom proof_of_longest_common_sequence_safety_wit_25 : longest_common_sequence_safety_wit_25.
Axiom proof_of_longest_common_sequence_safety_wit_26 : longest_common_sequence_safety_wit_26.
Axiom proof_of_longest_common_sequence_safety_wit_27 : longest_common_sequence_safety_wit_27.
Axiom proof_of_longest_common_sequence_safety_wit_28 : longest_common_sequence_safety_wit_28.
Axiom proof_of_longest_common_sequence_safety_wit_29 : longest_common_sequence_safety_wit_29.
Axiom proof_of_longest_common_sequence_safety_wit_30 : longest_common_sequence_safety_wit_30.
Axiom proof_of_longest_common_sequence_safety_wit_31 : longest_common_sequence_safety_wit_31.
Axiom proof_of_longest_common_sequence_safety_wit_32 : longest_common_sequence_safety_wit_32.
Axiom proof_of_longest_common_sequence_safety_wit_33 : longest_common_sequence_safety_wit_33.
Axiom proof_of_longest_common_sequence_safety_wit_34 : longest_common_sequence_safety_wit_34.
Axiom proof_of_longest_common_sequence_safety_wit_35 : longest_common_sequence_safety_wit_35.
Axiom proof_of_longest_common_sequence_safety_wit_36 : longest_common_sequence_safety_wit_36.
Axiom proof_of_longest_common_sequence_safety_wit_37 : longest_common_sequence_safety_wit_37.
Axiom proof_of_longest_common_sequence_safety_wit_38 : longest_common_sequence_safety_wit_38.
Axiom proof_of_longest_common_sequence_safety_wit_39 : longest_common_sequence_safety_wit_39.
Axiom proof_of_longest_common_sequence_safety_wit_40 : longest_common_sequence_safety_wit_40.
Axiom proof_of_longest_common_sequence_safety_wit_41 : longest_common_sequence_safety_wit_41.
Axiom proof_of_longest_common_sequence_safety_wit_42 : longest_common_sequence_safety_wit_42.
Axiom proof_of_longest_common_sequence_safety_wit_43 : longest_common_sequence_safety_wit_43.
Axiom proof_of_longest_common_sequence_safety_wit_44 : longest_common_sequence_safety_wit_44.
Axiom proof_of_longest_common_sequence_safety_wit_45 : longest_common_sequence_safety_wit_45.
Axiom proof_of_longest_common_sequence_entail_wit_1 : longest_common_sequence_entail_wit_1.
Axiom proof_of_longest_common_sequence_entail_wit_2 : longest_common_sequence_entail_wit_2.
Axiom proof_of_longest_common_sequence_entail_wit_3 : longest_common_sequence_entail_wit_3.
Axiom proof_of_longest_common_sequence_entail_wit_4 : longest_common_sequence_entail_wit_4.
Axiom proof_of_longest_common_sequence_entail_wit_5 : longest_common_sequence_entail_wit_5.
Axiom proof_of_longest_common_sequence_entail_wit_6 : longest_common_sequence_entail_wit_6.
Axiom proof_of_longest_common_sequence_entail_wit_7 : longest_common_sequence_entail_wit_7.
Axiom proof_of_longest_common_sequence_entail_wit_8 : longest_common_sequence_entail_wit_8.
Axiom proof_of_longest_common_sequence_entail_wit_9_1 : longest_common_sequence_entail_wit_9_1.
Axiom proof_of_longest_common_sequence_entail_wit_9_2 : longest_common_sequence_entail_wit_9_2.
Axiom proof_of_longest_common_sequence_entail_wit_9_3 : longest_common_sequence_entail_wit_9_3.
Axiom proof_of_longest_common_sequence_entail_wit_10 : longest_common_sequence_entail_wit_10.
Axiom proof_of_longest_common_sequence_entail_wit_11 : longest_common_sequence_entail_wit_11.
Axiom proof_of_longest_common_sequence_entail_wit_12 : longest_common_sequence_entail_wit_12.
Axiom proof_of_longest_common_sequence_entail_wit_13 : longest_common_sequence_entail_wit_13.
Axiom proof_of_longest_common_sequence_return_wit_1 : longest_common_sequence_return_wit_1.
Axiom proof_of_longest_common_sequence_partial_solve_wit_1 : longest_common_sequence_partial_solve_wit_1.
Axiom proof_of_longest_common_sequence_partial_solve_wit_2 : longest_common_sequence_partial_solve_wit_2.
Axiom proof_of_longest_common_sequence_partial_solve_wit_3 : longest_common_sequence_partial_solve_wit_3.
Axiom proof_of_longest_common_sequence_partial_solve_wit_4 : longest_common_sequence_partial_solve_wit_4.
Axiom proof_of_longest_common_sequence_partial_solve_wit_5 : longest_common_sequence_partial_solve_wit_5.
Axiom proof_of_longest_common_sequence_partial_solve_wit_6 : longest_common_sequence_partial_solve_wit_6.
Axiom proof_of_longest_common_sequence_partial_solve_wit_7 : longest_common_sequence_partial_solve_wit_7.
Axiom proof_of_longest_common_sequence_partial_solve_wit_8 : longest_common_sequence_partial_solve_wit_8.
Axiom proof_of_longest_common_sequence_partial_solve_wit_9 : longest_common_sequence_partial_solve_wit_9.
Axiom proof_of_longest_common_sequence_partial_solve_wit_10 : longest_common_sequence_partial_solve_wit_10.
Axiom proof_of_longest_common_sequence_partial_solve_wit_11 : longest_common_sequence_partial_solve_wit_11.
Axiom proof_of_longest_common_sequence_partial_solve_wit_12 : longest_common_sequence_partial_solve_wit_12.
Axiom proof_of_longest_common_sequence_partial_solve_wit_13 : longest_common_sequence_partial_solve_wit_13.
Axiom proof_of_longest_common_sequence_which_implies_wit_1 : longest_common_sequence_which_implies_wit_1.
Axiom proof_of_longest_common_sequence_which_implies_wit_2 : longest_common_sequence_which_implies_wit_2.

End VC_Correct.
