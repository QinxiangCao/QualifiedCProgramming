From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_lib.
Local Open Scope sac.
From SimpleC.Verification Require Import array2_strategy_goal.
From SimpleC.Verification Require Import array2_strategy_proof.

Module Specs.
Module concatenating_numbers_dp.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32;  * i32;  * i32],  * i32)%ctype :=
  fun F =>
ALL (rows: (@list (@list Z))),
ALL (lens: (@list Z)),
ALL (flat: (@list Z)),
HoareFun ([ * i32; i32; i32;  * i32;  * i32],  * i32)%ctype
  (fun '((_ as numbers), ((_ as count), ((_ as number_width), ((_ as lengths), (_ as result))))) =>
  (“ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (2 <= (Z.shiftl (1) (count))) ”
  &&  “ ((Z.shiftl (1) (count)) <= 1048576) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (((@Zlength Z) (lens)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ (flat = ((@concat Z) (rows))) ”
  &&  “ ((@Forall Z) (Z.ge (1000000000)) (DecimalRowValues (rows) (lens)) ) ”
  &&  (IntArray2.full numbers count number_width rows )
  **  (IntArray.full lengths count lens )
  **  (IntArray.undef_full result (sum (lens)) )))
  (fun '((_ as numbers), ((_ as count), ((_ as number_width), ((_ as lengths), (_ as result))))) retval =>
  (EX (output: (@list Z)) ,
  “ (retval = result) ”
  &&  “ (LargestConcatenation rows lens output ) ”
  &&  (IntArray2.full numbers count number_width rows )
  **  (IntArray.full lengths count lens )
  **  (IntArray.full result (sum (lens)) output )))
  F.
End concatenating_numbers_dp.
Module compare_concatenated_order.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32; i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (rows: (@list (@list Z))),
ALL (lens: (@list Z)),
ALL (flat: (@list Z)),
ALL (count: Z),
HoareFun ([ * i32;  * i32; i32; i32; i32], i32)%ctype
  (fun '((_ as numbers), ((_ as lengths), ((_ as number_width), ((_ as left), (_ as right))))) =>
  (“ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (0 <= left) ”
  &&  “ (left < count) ”
  &&  “ (0 <= right) ”
  &&  “ (right < count) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (((@Zlength Z) (lens)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ (FlatRows flat rows count number_width ) ”
  &&  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )))
  (fun '((_ as numbers), ((_ as lengths), ((_ as number_width), ((_ as left), (_ as right))))) retval =>
  (“ (ConcatCompareSignOutcome rows lens left right retval ) ”
  &&  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )))
  F.
End compare_concatenated_order.
End Specs.

Module FnPtrSpec.
Module concatenating_numbers_dp.
Definition default : Assertion :=
  func_ptr_spec ( &( "concatenating_numbers_dp" ) ) Specs.concatenating_numbers_dp.default.
End concatenating_numbers_dp.
Module compare_concatenated_order.
Definition default : Assertion :=
  func_ptr_spec ( &( "compare_concatenated_order" ) ) Specs.compare_concatenated_order.default.
End compare_concatenated_order.
End FnPtrSpec.

(*----- Function compare_concatenated_order -----*)

Definition compare_concatenated_order_safety_wit_1 :=
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (numbers: Z) (lengths: Z) (number_width: Z) (left: Z) (right: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : (0 <= left)) (PreH6 : (left < count)) (PreH7 : (0 <= right)) (PreH8 : (right < count)) (PreH9 : (((@Zlength (@list Z)) (rows)) = count)) (PreH10 : (((@Zlength Z) (lens)) = count)) (PreH11 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH12 : ((@Forall Z) (Z.le (1)) lens )) (PreH13 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH14 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH15 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH16 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH17 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH18 : (FlatRows flat rows count number_width )),
  ((( &( "total_length" ) )) # Int  |->_)
  **  (IntArray.full lengths count lens )
  **  ((( &( "right_length" ) )) # Int  |-> (Znth right lens 0))
  **  ((( &( "left_length" ) )) # Int  |-> (Znth left lens 0))
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  (IntArray.full numbers (count * number_width ) flat )
|--
  “ (((Znth left lens 0) + (Znth right lens 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth left lens 0) + (Znth right lens 0) )) ”
) \/
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (numbers: Z) (lengths: Z) (number_width: Z) (left: Z) (right: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : (0 <= left)) (PreH6 : (left < count)) (PreH7 : (0 <= right)) (PreH8 : (right < count)) (PreH9 : (((@Zlength (@list Z)) (rows)) = count)) (PreH10 : (((@Zlength Z) (lens)) = count)) (PreH11 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH12 : ((@Forall Z) (Z.le (1)) lens )) (PreH13 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH14 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH15 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH16 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH17 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH18 : (FlatRows flat rows count number_width )),
  ((( &( "total_length" ) )) # Int  |->_)
  **  (IntArray.full lengths count lens )
  **  ((( &( "right_length" ) )) # Int  |-> (Znth right lens 0))
  **  ((( &( "left_length" ) )) # Int  |-> (Znth left lens 0))
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  (IntArray.full numbers (count * number_width ) flat )
|--
  “ (((Znth left lens 0) + (Znth right lens 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth left lens 0) + (Znth right lens 0) )) ”
).

Definition compare_concatenated_order_safety_wit_1_split_goal_1 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (numbers: Z) (lengths: Z) (number_width: Z) (left: Z) (right: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : (0 <= left)) (PreH6 : (left < count)) (PreH7 : (0 <= right)) (PreH8 : (right < count)) (PreH9 : (((@Zlength (@list Z)) (rows)) = count)) (PreH10 : (((@Zlength Z) (lens)) = count)) (PreH11 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH12 : ((@Forall Z) (Z.le (1)) lens )) (PreH13 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH14 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH15 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH16 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH17 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH18 : (FlatRows flat rows count number_width )),
  ((( &( "total_length" ) )) # Int  |->_)
  **  (IntArray.full lengths count lens )
  **  ((( &( "right_length" ) )) # Int  |-> (Znth right lens 0))
  **  ((( &( "left_length" ) )) # Int  |-> (Znth left lens 0))
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  (IntArray.full numbers (count * number_width ) flat )
|--
  “ (((Znth left lens 0) + (Znth right lens 0) ) <= INT_MAX) ”
.

Definition compare_concatenated_order_safety_wit_1_split_goal_2 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (numbers: Z) (lengths: Z) (number_width: Z) (left: Z) (right: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : (0 <= left)) (PreH6 : (left < count)) (PreH7 : (0 <= right)) (PreH8 : (right < count)) (PreH9 : (((@Zlength (@list Z)) (rows)) = count)) (PreH10 : (((@Zlength Z) (lens)) = count)) (PreH11 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH12 : ((@Forall Z) (Z.le (1)) lens )) (PreH13 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH14 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH15 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH16 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH17 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH18 : (FlatRows flat rows count number_width )),
  ((( &( "total_length" ) )) # Int  |->_)
  **  (IntArray.full lengths count lens )
  **  ((( &( "right_length" ) )) # Int  |-> (Znth right lens 0))
  **  ((( &( "left_length" ) )) # Int  |-> (Znth left lens 0))
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  (IntArray.full numbers (count * number_width ) flat )
|--
  “ ((INT_MIN) <= ((Znth left lens 0) + (Znth right lens 0) )) ”
.

Definition compare_concatenated_order_safety_wit_2 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (numbers: Z) (lengths: Z) (number_width: Z) (left: Z) (right: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : (0 <= left)) (PreH6 : (left < count)) (PreH7 : (0 <= right)) (PreH8 : (right < count)) (PreH9 : (((@Zlength (@list Z)) (rows)) = count)) (PreH10 : (((@Zlength Z) (lens)) = count)) (PreH11 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH12 : ((@Forall Z) (Z.le (1)) lens )) (PreH13 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH14 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH15 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH16 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH17 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH18 : (FlatRows flat rows count number_width )),
  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "total_length" ) )) # Int  |-> ((Znth left lens 0) + (Znth right lens 0) ))
  **  (IntArray.full lengths count lens )
  **  ((( &( "right_length" ) )) # Int  |-> (Znth right lens 0))
  **  ((( &( "left_length" ) )) # Int  |-> (Znth left lens 0))
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  (IntArray.full numbers (count * number_width ) flat )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition compare_concatenated_order_safety_wit_3 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (numbers: Z) (lengths: Z) (number_width: Z) (left: Z) (right: Z) (left_length: Z) (right_length: Z) (total_length: Z) (position: Z)  (PreH1 : (0 <= position)) (PreH2 : (position < number_width)) (PreH3 : (0 <= ((left * number_width ) + position ))) (PreH4 : (((left * number_width ) + position ) < (count * number_width ))) (PreH5 : (total_length <= INT_MAX)) (PreH6 : (right_length <= INT_MAX)) (PreH7 : (left_length <= INT_MAX)) (PreH8 : (right <= INT_MAX)) (PreH9 : (total_length >= INT_MIN)) (PreH10 : (right_length >= INT_MIN)) (PreH11 : (left_length >= INT_MIN)) (PreH12 : (right >= INT_MIN)) (PreH13 : (position < left_length)) (PreH14 : (position < total_length)) (PreH15 : (1 <= count)) (PreH16 : (count <= 20)) (PreH17 : (1 <= number_width)) (PreH18 : (number_width <= 10)) (PreH19 : (0 <= left)) (PreH20 : (left < count)) (PreH21 : (0 <= right)) (PreH22 : (right < count)) (PreH23 : (1 <= left_length)) (PreH24 : (left_length <= number_width)) (PreH25 : (1 <= right_length)) (PreH26 : (right_length <= number_width)) (PreH27 : (total_length = (left_length + right_length ))) (PreH28 : (0 <= position)) (PreH29 : (position <= total_length)) (PreH30 : (((@Zlength (@list Z)) (rows)) = count)) (PreH31 : (((@Zlength Z) (lens)) = count)) (PreH32 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH33 : ((@Forall Z) (Z.le (1)) lens )) (PreH34 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH35 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH36 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH37 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH38 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH39 : (FlatRows flat rows count number_width )) (PreH40 : (ConcatCompareLoopState rows lens left right left_length right_length position )),
  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right_then_left" ) )) # Int  |->_)
  **  ((( &( "left_then_right" ) )) # Int  |->_)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "left_length" ) )) # Int  |-> left_length)
  **  ((( &( "right_length" ) )) # Int  |-> right_length)
  **  ((( &( "total_length" ) )) # Int  |-> total_length)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
|--
  “ (((left * number_width ) + position ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((left * number_width ) + position )) ”
.

Definition compare_concatenated_order_safety_wit_4 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (numbers: Z) (lengths: Z) (number_width: Z) (left: Z) (right: Z) (left_length: Z) (right_length: Z) (total_length: Z) (position: Z)  (PreH1 : (0 <= position)) (PreH2 : (position < number_width)) (PreH3 : (0 <= ((left * number_width ) + position ))) (PreH4 : (((left * number_width ) + position ) < (count * number_width ))) (PreH5 : (total_length <= INT_MAX)) (PreH6 : (right_length <= INT_MAX)) (PreH7 : (left_length <= INT_MAX)) (PreH8 : (right <= INT_MAX)) (PreH9 : (total_length >= INT_MIN)) (PreH10 : (right_length >= INT_MIN)) (PreH11 : (left_length >= INT_MIN)) (PreH12 : (right >= INT_MIN)) (PreH13 : (position < left_length)) (PreH14 : (position < total_length)) (PreH15 : (1 <= count)) (PreH16 : (count <= 20)) (PreH17 : (1 <= number_width)) (PreH18 : (number_width <= 10)) (PreH19 : (0 <= left)) (PreH20 : (left < count)) (PreH21 : (0 <= right)) (PreH22 : (right < count)) (PreH23 : (1 <= left_length)) (PreH24 : (left_length <= number_width)) (PreH25 : (1 <= right_length)) (PreH26 : (right_length <= number_width)) (PreH27 : (total_length = (left_length + right_length ))) (PreH28 : (0 <= position)) (PreH29 : (position <= total_length)) (PreH30 : (((@Zlength (@list Z)) (rows)) = count)) (PreH31 : (((@Zlength Z) (lens)) = count)) (PreH32 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH33 : ((@Forall Z) (Z.le (1)) lens )) (PreH34 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH35 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH36 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH37 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH38 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH39 : (FlatRows flat rows count number_width )) (PreH40 : (ConcatCompareLoopState rows lens left right left_length right_length position )),
  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right_then_left" ) )) # Int  |->_)
  **  ((( &( "left_then_right" ) )) # Int  |->_)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "left_length" ) )) # Int  |-> left_length)
  **  ((( &( "right_length" ) )) # Int  |-> right_length)
  **  ((( &( "total_length" ) )) # Int  |-> total_length)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
|--
  “ ((left * number_width ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (left * number_width )) ”
.

Definition compare_concatenated_order_safety_wit_5 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (numbers: Z) (lengths: Z) (number_width: Z) (left: Z) (right: Z) (left_length: Z) (right_length: Z) (total_length: Z) (position: Z)  (PreH1 : (0 <= (position - left_length ))) (PreH2 : ((position - left_length ) < number_width)) (PreH3 : (0 <= (((right * number_width ) + position ) - left_length ))) (PreH4 : ((((right * number_width ) + position ) - left_length ) < (count * number_width ))) (PreH5 : (total_length <= INT_MAX)) (PreH6 : (right_length <= INT_MAX)) (PreH7 : (left <= INT_MAX)) (PreH8 : (total_length >= INT_MIN)) (PreH9 : (right_length >= INT_MIN)) (PreH10 : (left >= INT_MIN)) (PreH11 : (position >= left_length)) (PreH12 : (position < total_length)) (PreH13 : (1 <= count)) (PreH14 : (count <= 20)) (PreH15 : (1 <= number_width)) (PreH16 : (number_width <= 10)) (PreH17 : (0 <= left)) (PreH18 : (left < count)) (PreH19 : (0 <= right)) (PreH20 : (right < count)) (PreH21 : (1 <= left_length)) (PreH22 : (left_length <= number_width)) (PreH23 : (1 <= right_length)) (PreH24 : (right_length <= number_width)) (PreH25 : (total_length = (left_length + right_length ))) (PreH26 : (0 <= position)) (PreH27 : (position <= total_length)) (PreH28 : (((@Zlength (@list Z)) (rows)) = count)) (PreH29 : (((@Zlength Z) (lens)) = count)) (PreH30 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH31 : ((@Forall Z) (Z.le (1)) lens )) (PreH32 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH33 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH34 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH35 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH36 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH37 : (FlatRows flat rows count number_width )) (PreH38 : (ConcatCompareLoopState rows lens left right left_length right_length position )),
  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "left_length" ) )) # Int  |-> left_length)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "right_then_left" ) )) # Int  |->_)
  **  ((( &( "left_then_right" ) )) # Int  |->_)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right_length" ) )) # Int  |-> right_length)
  **  ((( &( "total_length" ) )) # Int  |-> total_length)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
|--
  “ ((((right * number_width ) + position ) - left_length ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((right * number_width ) + position ) - left_length )) ”
.

Definition compare_concatenated_order_safety_wit_6 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (numbers: Z) (lengths: Z) (number_width: Z) (left: Z) (right: Z) (left_length: Z) (right_length: Z) (total_length: Z) (position: Z)  (PreH1 : (0 <= (position - left_length ))) (PreH2 : ((position - left_length ) < number_width)) (PreH3 : (0 <= (((right * number_width ) + position ) - left_length ))) (PreH4 : ((((right * number_width ) + position ) - left_length ) < (count * number_width ))) (PreH5 : (total_length <= INT_MAX)) (PreH6 : (right_length <= INT_MAX)) (PreH7 : (left <= INT_MAX)) (PreH8 : (total_length >= INT_MIN)) (PreH9 : (right_length >= INT_MIN)) (PreH10 : (left >= INT_MIN)) (PreH11 : (position >= left_length)) (PreH12 : (position < total_length)) (PreH13 : (1 <= count)) (PreH14 : (count <= 20)) (PreH15 : (1 <= number_width)) (PreH16 : (number_width <= 10)) (PreH17 : (0 <= left)) (PreH18 : (left < count)) (PreH19 : (0 <= right)) (PreH20 : (right < count)) (PreH21 : (1 <= left_length)) (PreH22 : (left_length <= number_width)) (PreH23 : (1 <= right_length)) (PreH24 : (right_length <= number_width)) (PreH25 : (total_length = (left_length + right_length ))) (PreH26 : (0 <= position)) (PreH27 : (position <= total_length)) (PreH28 : (((@Zlength (@list Z)) (rows)) = count)) (PreH29 : (((@Zlength Z) (lens)) = count)) (PreH30 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH31 : ((@Forall Z) (Z.le (1)) lens )) (PreH32 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH33 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH34 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH35 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH36 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH37 : (FlatRows flat rows count number_width )) (PreH38 : (ConcatCompareLoopState rows lens left right left_length right_length position )),
  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "left_length" ) )) # Int  |-> left_length)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "right_then_left" ) )) # Int  |->_)
  **  ((( &( "left_then_right" ) )) # Int  |->_)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right_length" ) )) # Int  |-> right_length)
  **  ((( &( "total_length" ) )) # Int  |-> total_length)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
|--
  “ (((right * number_width ) + position ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((right * number_width ) + position )) ”
.

Definition compare_concatenated_order_safety_wit_7 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (numbers: Z) (lengths: Z) (number_width: Z) (left: Z) (right: Z) (left_length: Z) (right_length: Z) (total_length: Z) (position: Z)  (PreH1 : (0 <= (position - left_length ))) (PreH2 : ((position - left_length ) < number_width)) (PreH3 : (0 <= (((right * number_width ) + position ) - left_length ))) (PreH4 : ((((right * number_width ) + position ) - left_length ) < (count * number_width ))) (PreH5 : (total_length <= INT_MAX)) (PreH6 : (right_length <= INT_MAX)) (PreH7 : (left <= INT_MAX)) (PreH8 : (total_length >= INT_MIN)) (PreH9 : (right_length >= INT_MIN)) (PreH10 : (left >= INT_MIN)) (PreH11 : (position >= left_length)) (PreH12 : (position < total_length)) (PreH13 : (1 <= count)) (PreH14 : (count <= 20)) (PreH15 : (1 <= number_width)) (PreH16 : (number_width <= 10)) (PreH17 : (0 <= left)) (PreH18 : (left < count)) (PreH19 : (0 <= right)) (PreH20 : (right < count)) (PreH21 : (1 <= left_length)) (PreH22 : (left_length <= number_width)) (PreH23 : (1 <= right_length)) (PreH24 : (right_length <= number_width)) (PreH25 : (total_length = (left_length + right_length ))) (PreH26 : (0 <= position)) (PreH27 : (position <= total_length)) (PreH28 : (((@Zlength (@list Z)) (rows)) = count)) (PreH29 : (((@Zlength Z) (lens)) = count)) (PreH30 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH31 : ((@Forall Z) (Z.le (1)) lens )) (PreH32 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH33 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH34 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH35 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH36 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH37 : (FlatRows flat rows count number_width )) (PreH38 : (ConcatCompareLoopState rows lens left right left_length right_length position )),
  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "left_length" ) )) # Int  |-> left_length)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "right_then_left" ) )) # Int  |->_)
  **  ((( &( "left_then_right" ) )) # Int  |->_)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right_length" ) )) # Int  |-> right_length)
  **  ((( &( "total_length" ) )) # Int  |-> total_length)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
|--
  “ ((right * number_width ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (right * number_width )) ”
.

Definition compare_concatenated_order_safety_wit_8 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (numbers: Z) (lengths: Z) (number_width: Z) (left: Z) (right: Z) (left_length: Z) (right_length: Z) (total_length: Z) (position: Z) (left_then_right: Z)  (PreH1 : (0 <= position)) (PreH2 : (position < number_width)) (PreH3 : (0 <= ((right * number_width ) + position ))) (PreH4 : (((right * number_width ) + position ) < (count * number_width ))) (PreH5 : (left_then_right <= INT_MAX)) (PreH6 : (total_length <= INT_MAX)) (PreH7 : (right_length <= INT_MAX)) (PreH8 : (left_length <= INT_MAX)) (PreH9 : (left <= INT_MAX)) (PreH10 : (left_then_right >= INT_MIN)) (PreH11 : (total_length >= INT_MIN)) (PreH12 : (right_length >= INT_MIN)) (PreH13 : (left_length >= INT_MIN)) (PreH14 : (left >= INT_MIN)) (PreH15 : (position < right_length)) (PreH16 : (1 <= count)) (PreH17 : (count <= 20)) (PreH18 : (1 <= number_width)) (PreH19 : (number_width <= 10)) (PreH20 : (0 <= left)) (PreH21 : (left < count)) (PreH22 : (0 <= right)) (PreH23 : (right < count)) (PreH24 : (1 <= left_length)) (PreH25 : (left_length <= number_width)) (PreH26 : (1 <= right_length)) (PreH27 : (right_length <= number_width)) (PreH28 : (total_length = (left_length + right_length ))) (PreH29 : (0 <= position)) (PreH30 : (position < total_length)) (PreH31 : (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))) (PreH32 : (((@Zlength (@list Z)) (rows)) = count)) (PreH33 : (((@Zlength Z) (lens)) = count)) (PreH34 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH35 : ((@Forall Z) (Z.le (1)) lens )) (PreH36 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH37 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH38 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH39 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH40 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH41 : (FlatRows flat rows count number_width )) (PreH42 : (ConcatCompareLoopState rows lens left right left_length right_length position )),
  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "left_length" ) )) # Int  |-> left_length)
  **  ((( &( "right_length" ) )) # Int  |-> right_length)
  **  ((( &( "total_length" ) )) # Int  |-> total_length)
  **  ((( &( "left_then_right" ) )) # Int  |-> left_then_right)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  ((( &( "right_then_left" ) )) # Int  |->_)
|--
  “ (((right * number_width ) + position ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((right * number_width ) + position )) ”
.

Definition compare_concatenated_order_safety_wit_9 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (numbers: Z) (lengths: Z) (number_width: Z) (left: Z) (right: Z) (left_length: Z) (right_length: Z) (total_length: Z) (position: Z) (left_then_right: Z)  (PreH1 : (0 <= position)) (PreH2 : (position < number_width)) (PreH3 : (0 <= ((right * number_width ) + position ))) (PreH4 : (((right * number_width ) + position ) < (count * number_width ))) (PreH5 : (left_then_right <= INT_MAX)) (PreH6 : (total_length <= INT_MAX)) (PreH7 : (right_length <= INT_MAX)) (PreH8 : (left_length <= INT_MAX)) (PreH9 : (left <= INT_MAX)) (PreH10 : (left_then_right >= INT_MIN)) (PreH11 : (total_length >= INT_MIN)) (PreH12 : (right_length >= INT_MIN)) (PreH13 : (left_length >= INT_MIN)) (PreH14 : (left >= INT_MIN)) (PreH15 : (position < right_length)) (PreH16 : (1 <= count)) (PreH17 : (count <= 20)) (PreH18 : (1 <= number_width)) (PreH19 : (number_width <= 10)) (PreH20 : (0 <= left)) (PreH21 : (left < count)) (PreH22 : (0 <= right)) (PreH23 : (right < count)) (PreH24 : (1 <= left_length)) (PreH25 : (left_length <= number_width)) (PreH26 : (1 <= right_length)) (PreH27 : (right_length <= number_width)) (PreH28 : (total_length = (left_length + right_length ))) (PreH29 : (0 <= position)) (PreH30 : (position < total_length)) (PreH31 : (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))) (PreH32 : (((@Zlength (@list Z)) (rows)) = count)) (PreH33 : (((@Zlength Z) (lens)) = count)) (PreH34 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH35 : ((@Forall Z) (Z.le (1)) lens )) (PreH36 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH37 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH38 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH39 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH40 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH41 : (FlatRows flat rows count number_width )) (PreH42 : (ConcatCompareLoopState rows lens left right left_length right_length position )),
  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "left_length" ) )) # Int  |-> left_length)
  **  ((( &( "right_length" ) )) # Int  |-> right_length)
  **  ((( &( "total_length" ) )) # Int  |-> total_length)
  **  ((( &( "left_then_right" ) )) # Int  |-> left_then_right)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  ((( &( "right_then_left" ) )) # Int  |->_)
|--
  “ ((right * number_width ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (right * number_width )) ”
.

Definition compare_concatenated_order_safety_wit_10 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (numbers: Z) (lengths: Z) (number_width: Z) (left: Z) (right: Z) (left_length: Z) (right_length: Z) (total_length: Z) (position: Z) (left_then_right: Z)  (PreH1 : (0 <= (position - right_length ))) (PreH2 : ((position - right_length ) < number_width)) (PreH3 : (0 <= (((left * number_width ) + position ) - right_length ))) (PreH4 : ((((left * number_width ) + position ) - right_length ) < (count * number_width ))) (PreH5 : (left_then_right <= INT_MAX)) (PreH6 : (total_length <= INT_MAX)) (PreH7 : (left_length <= INT_MAX)) (PreH8 : (right <= INT_MAX)) (PreH9 : (left_then_right >= INT_MIN)) (PreH10 : (total_length >= INT_MIN)) (PreH11 : (left_length >= INT_MIN)) (PreH12 : (right >= INT_MIN)) (PreH13 : (position >= right_length)) (PreH14 : (1 <= count)) (PreH15 : (count <= 20)) (PreH16 : (1 <= number_width)) (PreH17 : (number_width <= 10)) (PreH18 : (0 <= left)) (PreH19 : (left < count)) (PreH20 : (0 <= right)) (PreH21 : (right < count)) (PreH22 : (1 <= left_length)) (PreH23 : (left_length <= number_width)) (PreH24 : (1 <= right_length)) (PreH25 : (right_length <= number_width)) (PreH26 : (total_length = (left_length + right_length ))) (PreH27 : (0 <= position)) (PreH28 : (position < total_length)) (PreH29 : (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))) (PreH30 : (((@Zlength (@list Z)) (rows)) = count)) (PreH31 : (((@Zlength Z) (lens)) = count)) (PreH32 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH33 : ((@Forall Z) (Z.le (1)) lens )) (PreH34 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH35 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH36 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH37 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH38 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH39 : (FlatRows flat rows count number_width )) (PreH40 : (ConcatCompareLoopState rows lens left right left_length right_length position )),
  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "right_length" ) )) # Int  |-> right_length)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "left_length" ) )) # Int  |-> left_length)
  **  ((( &( "total_length" ) )) # Int  |-> total_length)
  **  ((( &( "left_then_right" ) )) # Int  |-> left_then_right)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  ((( &( "right_then_left" ) )) # Int  |->_)
|--
  “ ((((left * number_width ) + position ) - right_length ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((left * number_width ) + position ) - right_length )) ”
.

Definition compare_concatenated_order_safety_wit_11 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (numbers: Z) (lengths: Z) (number_width: Z) (left: Z) (right: Z) (left_length: Z) (right_length: Z) (total_length: Z) (position: Z) (left_then_right: Z)  (PreH1 : (0 <= (position - right_length ))) (PreH2 : ((position - right_length ) < number_width)) (PreH3 : (0 <= (((left * number_width ) + position ) - right_length ))) (PreH4 : ((((left * number_width ) + position ) - right_length ) < (count * number_width ))) (PreH5 : (left_then_right <= INT_MAX)) (PreH6 : (total_length <= INT_MAX)) (PreH7 : (left_length <= INT_MAX)) (PreH8 : (right <= INT_MAX)) (PreH9 : (left_then_right >= INT_MIN)) (PreH10 : (total_length >= INT_MIN)) (PreH11 : (left_length >= INT_MIN)) (PreH12 : (right >= INT_MIN)) (PreH13 : (position >= right_length)) (PreH14 : (1 <= count)) (PreH15 : (count <= 20)) (PreH16 : (1 <= number_width)) (PreH17 : (number_width <= 10)) (PreH18 : (0 <= left)) (PreH19 : (left < count)) (PreH20 : (0 <= right)) (PreH21 : (right < count)) (PreH22 : (1 <= left_length)) (PreH23 : (left_length <= number_width)) (PreH24 : (1 <= right_length)) (PreH25 : (right_length <= number_width)) (PreH26 : (total_length = (left_length + right_length ))) (PreH27 : (0 <= position)) (PreH28 : (position < total_length)) (PreH29 : (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))) (PreH30 : (((@Zlength (@list Z)) (rows)) = count)) (PreH31 : (((@Zlength Z) (lens)) = count)) (PreH32 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH33 : ((@Forall Z) (Z.le (1)) lens )) (PreH34 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH35 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH36 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH37 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH38 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH39 : (FlatRows flat rows count number_width )) (PreH40 : (ConcatCompareLoopState rows lens left right left_length right_length position )),
  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "right_length" ) )) # Int  |-> right_length)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "left_length" ) )) # Int  |-> left_length)
  **  ((( &( "total_length" ) )) # Int  |-> total_length)
  **  ((( &( "left_then_right" ) )) # Int  |-> left_then_right)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  ((( &( "right_then_left" ) )) # Int  |->_)
|--
  “ (((left * number_width ) + position ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((left * number_width ) + position )) ”
.

Definition compare_concatenated_order_safety_wit_12 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (numbers: Z) (lengths: Z) (number_width: Z) (left: Z) (right: Z) (left_length: Z) (right_length: Z) (total_length: Z) (position: Z) (left_then_right: Z)  (PreH1 : (0 <= (position - right_length ))) (PreH2 : ((position - right_length ) < number_width)) (PreH3 : (0 <= (((left * number_width ) + position ) - right_length ))) (PreH4 : ((((left * number_width ) + position ) - right_length ) < (count * number_width ))) (PreH5 : (left_then_right <= INT_MAX)) (PreH6 : (total_length <= INT_MAX)) (PreH7 : (left_length <= INT_MAX)) (PreH8 : (right <= INT_MAX)) (PreH9 : (left_then_right >= INT_MIN)) (PreH10 : (total_length >= INT_MIN)) (PreH11 : (left_length >= INT_MIN)) (PreH12 : (right >= INT_MIN)) (PreH13 : (position >= right_length)) (PreH14 : (1 <= count)) (PreH15 : (count <= 20)) (PreH16 : (1 <= number_width)) (PreH17 : (number_width <= 10)) (PreH18 : (0 <= left)) (PreH19 : (left < count)) (PreH20 : (0 <= right)) (PreH21 : (right < count)) (PreH22 : (1 <= left_length)) (PreH23 : (left_length <= number_width)) (PreH24 : (1 <= right_length)) (PreH25 : (right_length <= number_width)) (PreH26 : (total_length = (left_length + right_length ))) (PreH27 : (0 <= position)) (PreH28 : (position < total_length)) (PreH29 : (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))) (PreH30 : (((@Zlength (@list Z)) (rows)) = count)) (PreH31 : (((@Zlength Z) (lens)) = count)) (PreH32 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH33 : ((@Forall Z) (Z.le (1)) lens )) (PreH34 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH35 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH36 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH37 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH38 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH39 : (FlatRows flat rows count number_width )) (PreH40 : (ConcatCompareLoopState rows lens left right left_length right_length position )),
  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "right_length" ) )) # Int  |-> right_length)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "left_length" ) )) # Int  |-> left_length)
  **  ((( &( "total_length" ) )) # Int  |-> total_length)
  **  ((( &( "left_then_right" ) )) # Int  |-> left_then_right)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  ((( &( "right_then_left" ) )) # Int  |->_)
|--
  “ ((left * number_width ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (left * number_width )) ”
.

Definition compare_concatenated_order_safety_wit_13 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (numbers: Z) (lengths: Z) (number_width: Z) (left: Z) (right: Z) (left_length: Z) (right_length: Z) (total_length: Z) (position: Z) (left_then_right: Z) (right_then_left: Z)  (PreH1 : (left_then_right > right_then_left)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (0 <= left)) (PreH7 : (left < count)) (PreH8 : (0 <= right)) (PreH9 : (right < count)) (PreH10 : (1 <= left_length)) (PreH11 : (left_length <= number_width)) (PreH12 : (1 <= right_length)) (PreH13 : (right_length <= number_width)) (PreH14 : (total_length = (left_length + right_length ))) (PreH15 : (0 <= position)) (PreH16 : (position < total_length)) (PreH17 : (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))) (PreH18 : (right_then_left = (ConcatRightDigit (rows) (lens) (left) (right) (position)))) (PreH19 : (((@Zlength (@list Z)) (rows)) = count)) (PreH20 : (((@Zlength Z) (lens)) = count)) (PreH21 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH22 : ((@Forall Z) (Z.le (1)) lens )) (PreH23 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH24 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH25 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH26 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH27 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH28 : (FlatRows flat rows count number_width )) (PreH29 : (ConcatCompareLoopState rows lens left right left_length right_length position )),
  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "left_length" ) )) # Int  |-> left_length)
  **  ((( &( "right_length" ) )) # Int  |-> right_length)
  **  ((( &( "total_length" ) )) # Int  |-> total_length)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "left_then_right" ) )) # Int  |-> left_then_right)
  **  ((( &( "right_then_left" ) )) # Int  |-> right_then_left)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition compare_concatenated_order_safety_wit_14 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (numbers: Z) (lengths: Z) (number_width: Z) (left: Z) (right: Z) (left_length: Z) (right_length: Z) (total_length: Z) (position: Z) (left_then_right: Z) (right_then_left: Z)  (PreH1 : (left_then_right < right_then_left)) (PreH2 : (left_then_right <= right_then_left)) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (0 <= left)) (PreH8 : (left < count)) (PreH9 : (0 <= right)) (PreH10 : (right < count)) (PreH11 : (1 <= left_length)) (PreH12 : (left_length <= number_width)) (PreH13 : (1 <= right_length)) (PreH14 : (right_length <= number_width)) (PreH15 : (total_length = (left_length + right_length ))) (PreH16 : (0 <= position)) (PreH17 : (position < total_length)) (PreH18 : (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))) (PreH19 : (right_then_left = (ConcatRightDigit (rows) (lens) (left) (right) (position)))) (PreH20 : (((@Zlength (@list Z)) (rows)) = count)) (PreH21 : (((@Zlength Z) (lens)) = count)) (PreH22 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH23 : ((@Forall Z) (Z.le (1)) lens )) (PreH24 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH25 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH26 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH27 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH28 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH29 : (FlatRows flat rows count number_width )) (PreH30 : (ConcatCompareLoopState rows lens left right left_length right_length position )),
  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "left_length" ) )) # Int  |-> left_length)
  **  ((( &( "right_length" ) )) # Int  |-> right_length)
  **  ((( &( "total_length" ) )) # Int  |-> total_length)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "left_then_right" ) )) # Int  |-> left_then_right)
  **  ((( &( "right_then_left" ) )) # Int  |-> right_then_left)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition compare_concatenated_order_safety_wit_15 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (numbers: Z) (lengths: Z) (number_width: Z) (left: Z) (right: Z) (left_length: Z) (right_length: Z) (total_length: Z) (position: Z) (left_then_right: Z) (right_then_left: Z)  (PreH1 : (left_then_right < right_then_left)) (PreH2 : (left_then_right <= right_then_left)) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (0 <= left)) (PreH8 : (left < count)) (PreH9 : (0 <= right)) (PreH10 : (right < count)) (PreH11 : (1 <= left_length)) (PreH12 : (left_length <= number_width)) (PreH13 : (1 <= right_length)) (PreH14 : (right_length <= number_width)) (PreH15 : (total_length = (left_length + right_length ))) (PreH16 : (0 <= position)) (PreH17 : (position < total_length)) (PreH18 : (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))) (PreH19 : (right_then_left = (ConcatRightDigit (rows) (lens) (left) (right) (position)))) (PreH20 : (((@Zlength (@list Z)) (rows)) = count)) (PreH21 : (((@Zlength Z) (lens)) = count)) (PreH22 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH23 : ((@Forall Z) (Z.le (1)) lens )) (PreH24 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH25 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH26 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH27 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH28 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH29 : (FlatRows flat rows count number_width )) (PreH30 : (ConcatCompareLoopState rows lens left right left_length right_length position )),
  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "left_length" ) )) # Int  |-> left_length)
  **  ((( &( "right_length" ) )) # Int  |-> right_length)
  **  ((( &( "total_length" ) )) # Int  |-> total_length)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "left_then_right" ) )) # Int  |-> left_then_right)
  **  ((( &( "right_then_left" ) )) # Int  |-> right_then_left)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition compare_concatenated_order_safety_wit_16 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (numbers: Z) (lengths: Z) (number_width: Z) (left: Z) (right: Z) (left_length: Z) (right_length: Z) (total_length: Z) (position: Z) (left_then_right: Z) (right_then_left: Z)  (PreH1 : (left_then_right >= right_then_left)) (PreH2 : (left_then_right <= right_then_left)) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (0 <= left)) (PreH8 : (left < count)) (PreH9 : (0 <= right)) (PreH10 : (right < count)) (PreH11 : (1 <= left_length)) (PreH12 : (left_length <= number_width)) (PreH13 : (1 <= right_length)) (PreH14 : (right_length <= number_width)) (PreH15 : (total_length = (left_length + right_length ))) (PreH16 : (0 <= position)) (PreH17 : (position < total_length)) (PreH18 : (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))) (PreH19 : (right_then_left = (ConcatRightDigit (rows) (lens) (left) (right) (position)))) (PreH20 : (((@Zlength (@list Z)) (rows)) = count)) (PreH21 : (((@Zlength Z) (lens)) = count)) (PreH22 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH23 : ((@Forall Z) (Z.le (1)) lens )) (PreH24 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH25 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH26 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH27 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH28 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH29 : (FlatRows flat rows count number_width )) (PreH30 : (ConcatCompareLoopState rows lens left right left_length right_length position )),
  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "left_length" ) )) # Int  |-> left_length)
  **  ((( &( "right_length" ) )) # Int  |-> right_length)
  **  ((( &( "total_length" ) )) # Int  |-> total_length)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
|--
  “ ((position + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (position + 1 )) ”
.

Definition compare_concatenated_order_safety_wit_17 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (numbers: Z) (lengths: Z) (number_width: Z) (left: Z) (right: Z) (left_length: Z) (right_length: Z) (total_length: Z) (position: Z) (left_then_right: Z) (right_then_left: Z)  (PreH1 : (left_then_right >= right_then_left)) (PreH2 : (left_then_right <= right_then_left)) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (0 <= left)) (PreH8 : (left < count)) (PreH9 : (0 <= right)) (PreH10 : (right < count)) (PreH11 : (1 <= left_length)) (PreH12 : (left_length <= number_width)) (PreH13 : (1 <= right_length)) (PreH14 : (right_length <= number_width)) (PreH15 : (total_length = (left_length + right_length ))) (PreH16 : (0 <= position)) (PreH17 : (position < total_length)) (PreH18 : (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))) (PreH19 : (right_then_left = (ConcatRightDigit (rows) (lens) (left) (right) (position)))) (PreH20 : (((@Zlength (@list Z)) (rows)) = count)) (PreH21 : (((@Zlength Z) (lens)) = count)) (PreH22 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH23 : ((@Forall Z) (Z.le (1)) lens )) (PreH24 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH25 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH26 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH27 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH28 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH29 : (FlatRows flat rows count number_width )) (PreH30 : (ConcatCompareLoopState rows lens left right left_length right_length position )),
  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "left_length" ) )) # Int  |-> left_length)
  **  ((( &( "right_length" ) )) # Int  |-> right_length)
  **  ((( &( "total_length" ) )) # Int  |-> total_length)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition compare_concatenated_order_safety_wit_18 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (numbers: Z) (lengths: Z) (number_width: Z) (left: Z) (right: Z) (left_length: Z) (right_length: Z) (total_length: Z) (position: Z)  (PreH1 : (position >= total_length)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (0 <= left)) (PreH7 : (left < count)) (PreH8 : (0 <= right)) (PreH9 : (right < count)) (PreH10 : (1 <= left_length)) (PreH11 : (left_length <= number_width)) (PreH12 : (1 <= right_length)) (PreH13 : (right_length <= number_width)) (PreH14 : (total_length = (left_length + right_length ))) (PreH15 : (0 <= position)) (PreH16 : (position <= total_length)) (PreH17 : (((@Zlength (@list Z)) (rows)) = count)) (PreH18 : (((@Zlength Z) (lens)) = count)) (PreH19 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH20 : ((@Forall Z) (Z.le (1)) lens )) (PreH21 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH22 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH23 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH24 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH25 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH26 : (FlatRows flat rows count number_width )) (PreH27 : (ConcatCompareLoopState rows lens left right left_length right_length position )),
  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "left_length" ) )) # Int  |-> left_length)
  **  ((( &( "right_length" ) )) # Int  |-> right_length)
  **  ((( &( "total_length" ) )) # Int  |-> total_length)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition compare_concatenated_order_entail_wit_1 :=
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (numbers: Z) (lengths: Z) (number_width: Z) (left: Z) (right: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : (0 <= left)) (PreH6 : (left < count)) (PreH7 : (0 <= right)) (PreH8 : (right < count)) (PreH9 : (((@Zlength (@list Z)) (rows)) = count)) (PreH10 : (((@Zlength Z) (lens)) = count)) (PreH11 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH12 : ((@Forall Z) (Z.le (1)) lens )) (PreH13 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH14 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH15 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH16 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH17 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH18 : (FlatRows flat rows count number_width )),
  (IntArray.full lengths count lens )
  **  (IntArray.full numbers (count * number_width ) flat )
|--
  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (0 <= left) ”
  &&  “ (left < count) ”
  &&  “ (0 <= right) ”
  &&  “ (right < count) ”
  &&  “ (1 <= (Znth left lens 0)) ”
  &&  “ ((Znth left lens 0) <= number_width) ”
  &&  “ (1 <= (Znth right lens 0)) ”
  &&  “ ((Znth right lens 0) <= number_width) ”
  &&  “ (((Znth left lens 0) + (Znth right lens 0) ) = ((Znth left lens 0) + (Znth right lens 0) )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= ((Znth left lens 0) + (Znth right lens 0) )) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (((@Zlength Z) (lens)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ (FlatRows flat rows count number_width ) ”
  &&  “ (ConcatCompareLoopState rows lens left right (Znth left lens 0) (Znth right lens 0) 0 ) ”
  &&  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
) \/
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (left: Z) (right: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : (0 <= left)) (PreH6 : (left < count)) (PreH7 : (0 <= right)) (PreH8 : (right < count)) (PreH9 : (((@Zlength (@list Z)) (rows)) = count)) (PreH10 : (((@Zlength Z) (lens)) = count)) (PreH11 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH12 : ((@Forall Z) (Z.le (1)) lens )) (PreH13 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH14 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH15 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH16 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH17 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH18 : (FlatRows flat rows count number_width )),
  TT && emp 
|--
  “ (ConcatCompareLoopState rows lens left right (Znth left lens 0) (Znth right lens 0) 0 ) ”
  &&  “ (0 <= ((Znth left lens 0) + (Znth right lens 0) )) ”
  &&  “ ((Znth right lens 0) <= number_width) ”
  &&  “ (1 <= (Znth right lens 0)) ”
  &&  “ ((Znth left lens 0) <= number_width) ”
  &&  “ (1 <= (Znth left lens 0)) ”
  &&  emp
).

Definition compare_concatenated_order_entail_wit_1_split_goal_1 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (left: Z) (right: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : (0 <= left)) (PreH6 : (left < count)) (PreH7 : (0 <= right)) (PreH8 : (right < count)) (PreH9 : (((@Zlength (@list Z)) (rows)) = count)) (PreH10 : (((@Zlength Z) (lens)) = count)) (PreH11 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH12 : ((@Forall Z) (Z.le (1)) lens )) (PreH13 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH14 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH15 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH16 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH17 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH18 : (FlatRows flat rows count number_width )),
  (ConcatCompareLoopState rows lens left right (Znth left lens 0) (Znth right lens 0) 0 )
.

Definition compare_concatenated_order_entail_wit_1_split_goal_2 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (left: Z) (right: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : (0 <= left)) (PreH6 : (left < count)) (PreH7 : (0 <= right)) (PreH8 : (right < count)) (PreH9 : (((@Zlength (@list Z)) (rows)) = count)) (PreH10 : (((@Zlength Z) (lens)) = count)) (PreH11 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH12 : ((@Forall Z) (Z.le (1)) lens )) (PreH13 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH14 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH15 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH16 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH17 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH18 : (FlatRows flat rows count number_width )),
  (0 <= ((Znth left lens 0) + (Znth right lens 0) ))
.

Definition compare_concatenated_order_entail_wit_1_split_goal_3 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (left: Z) (right: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : (0 <= left)) (PreH6 : (left < count)) (PreH7 : (0 <= right)) (PreH8 : (right < count)) (PreH9 : (((@Zlength (@list Z)) (rows)) = count)) (PreH10 : (((@Zlength Z) (lens)) = count)) (PreH11 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH12 : ((@Forall Z) (Z.le (1)) lens )) (PreH13 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH14 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH15 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH16 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH17 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH18 : (FlatRows flat rows count number_width )),
  ((Znth right lens 0) <= number_width)
.

Definition compare_concatenated_order_entail_wit_1_split_goal_4 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (left: Z) (right: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : (0 <= left)) (PreH6 : (left < count)) (PreH7 : (0 <= right)) (PreH8 : (right < count)) (PreH9 : (((@Zlength (@list Z)) (rows)) = count)) (PreH10 : (((@Zlength Z) (lens)) = count)) (PreH11 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH12 : ((@Forall Z) (Z.le (1)) lens )) (PreH13 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH14 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH15 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH16 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH17 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH18 : (FlatRows flat rows count number_width )),
  (1 <= (Znth right lens 0))
.

Definition compare_concatenated_order_entail_wit_1_split_goal_5 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (left: Z) (right: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : (0 <= left)) (PreH6 : (left < count)) (PreH7 : (0 <= right)) (PreH8 : (right < count)) (PreH9 : (((@Zlength (@list Z)) (rows)) = count)) (PreH10 : (((@Zlength Z) (lens)) = count)) (PreH11 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH12 : ((@Forall Z) (Z.le (1)) lens )) (PreH13 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH14 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH15 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH16 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH17 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH18 : (FlatRows flat rows count number_width )),
  ((Znth left lens 0) <= number_width)
.

Definition compare_concatenated_order_entail_wit_1_split_goal_6 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (left: Z) (right: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : (0 <= left)) (PreH6 : (left < count)) (PreH7 : (0 <= right)) (PreH8 : (right < count)) (PreH9 : (((@Zlength (@list Z)) (rows)) = count)) (PreH10 : (((@Zlength Z) (lens)) = count)) (PreH11 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH12 : ((@Forall Z) (Z.le (1)) lens )) (PreH13 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH14 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH15 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH16 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH17 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH18 : (FlatRows flat rows count number_width )),
  (1 <= (Znth left lens 0))
.

Definition compare_concatenated_order_entail_wit_2 :=
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (numbers: Z) (lengths: Z) (number_width: Z) (left: Z) (right: Z) (left_length: Z) (right_length: Z) (total_length: Z) (position: Z)  (PreH1 : (position < left_length)) (PreH2 : (position < total_length)) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (0 <= left)) (PreH8 : (left < count)) (PreH9 : (0 <= right)) (PreH10 : (right < count)) (PreH11 : (1 <= left_length)) (PreH12 : (left_length <= number_width)) (PreH13 : (1 <= right_length)) (PreH14 : (right_length <= number_width)) (PreH15 : (total_length = (left_length + right_length ))) (PreH16 : (0 <= position)) (PreH17 : (position <= total_length)) (PreH18 : (((@Zlength (@list Z)) (rows)) = count)) (PreH19 : (((@Zlength Z) (lens)) = count)) (PreH20 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH21 : ((@Forall Z) (Z.le (1)) lens )) (PreH22 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH23 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH24 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH25 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH26 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH27 : (FlatRows flat rows count number_width )) (PreH28 : (ConcatCompareLoopState rows lens left right left_length right_length position )),
  ((( &( "right_then_left" ) )) # Int  |->_)
  **  ((( &( "left_then_right" ) )) # Int  |->_)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "left_length" ) )) # Int  |-> left_length)
  **  ((( &( "right_length" ) )) # Int  |-> right_length)
  **  ((( &( "total_length" ) )) # Int  |-> total_length)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
|--
  “ (0 <= position) ”
  &&  “ (position < number_width) ”
  &&  “ (0 <= ((left * number_width ) + position )) ”
  &&  “ (((left * number_width ) + position ) < (count * number_width )) ”
  &&  “ (total_length <= INT_MAX) ”
  &&  “ (right_length <= INT_MAX) ”
  &&  “ (left_length <= INT_MAX) ”
  &&  “ (right <= INT_MAX) ”
  &&  “ (total_length >= INT_MIN) ”
  &&  “ (right_length >= INT_MIN) ”
  &&  “ (left_length >= INT_MIN) ”
  &&  “ (right >= INT_MIN) ”
  &&  “ (position < left_length) ”
  &&  “ (position < total_length) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (0 <= left) ”
  &&  “ (left < count) ”
  &&  “ (0 <= right) ”
  &&  “ (right < count) ”
  &&  “ (1 <= left_length) ”
  &&  “ (left_length <= number_width) ”
  &&  “ (1 <= right_length) ”
  &&  “ (right_length <= number_width) ”
  &&  “ (total_length = (left_length + right_length )) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= total_length) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (((@Zlength Z) (lens)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ (FlatRows flat rows count number_width ) ”
  &&  “ (ConcatCompareLoopState rows lens left right left_length right_length position ) ”
  &&  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right_then_left" ) )) # Int  |->_)
  **  ((( &( "left_then_right" ) )) # Int  |->_)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "left_length" ) )) # Int  |-> left_length)
  **  ((( &( "right_length" ) )) # Int  |-> right_length)
  **  ((( &( "total_length" ) )) # Int  |-> total_length)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
) \/
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (left: Z) (right: Z) (left_length: Z) (right_length: Z) (total_length: Z) (position: Z)  (PreH1 : (position <= INT_MAX)) (PreH2 : (total_length <= INT_MAX)) (PreH3 : (right_length <= INT_MAX)) (PreH4 : (left_length <= INT_MAX)) (PreH5 : (right <= INT_MAX)) (PreH6 : (left <= INT_MAX)) (PreH7 : (number_width <= INT_MAX)) (PreH8 : (position >= INT_MIN)) (PreH9 : (total_length >= INT_MIN)) (PreH10 : (right_length >= INT_MIN)) (PreH11 : (left_length >= INT_MIN)) (PreH12 : (right >= INT_MIN)) (PreH13 : (left >= INT_MIN)) (PreH14 : (number_width >= INT_MIN)) (PreH15 : (position < left_length)) (PreH16 : (position < total_length)) (PreH17 : (1 <= count)) (PreH18 : (count <= 20)) (PreH19 : (1 <= number_width)) (PreH20 : (number_width <= 10)) (PreH21 : (0 <= left)) (PreH22 : (left < count)) (PreH23 : (0 <= right)) (PreH24 : (right < count)) (PreH25 : (1 <= left_length)) (PreH26 : (left_length <= number_width)) (PreH27 : (1 <= right_length)) (PreH28 : (right_length <= number_width)) (PreH29 : (total_length = (left_length + right_length ))) (PreH30 : (0 <= position)) (PreH31 : (position <= total_length)) (PreH32 : (((@Zlength (@list Z)) (rows)) = count)) (PreH33 : (((@Zlength Z) (lens)) = count)) (PreH34 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH35 : ((@Forall Z) (Z.le (1)) lens )) (PreH36 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH37 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH38 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH39 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH40 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH41 : (FlatRows flat rows count number_width )) (PreH42 : (ConcatCompareLoopState rows lens left right left_length right_length position )),
  TT && emp 
|--
  “ (((left * number_width ) + position ) < (count * number_width )) ”
  &&  emp
).

Definition compare_concatenated_order_entail_wit_2_split_goal_1 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (left: Z) (right: Z) (left_length: Z) (right_length: Z) (total_length: Z) (position: Z)  (PreH1 : (position <= INT_MAX)) (PreH2 : (total_length <= INT_MAX)) (PreH3 : (right_length <= INT_MAX)) (PreH4 : (left_length <= INT_MAX)) (PreH5 : (right <= INT_MAX)) (PreH6 : (left <= INT_MAX)) (PreH7 : (number_width <= INT_MAX)) (PreH8 : (position >= INT_MIN)) (PreH9 : (total_length >= INT_MIN)) (PreH10 : (right_length >= INT_MIN)) (PreH11 : (left_length >= INT_MIN)) (PreH12 : (right >= INT_MIN)) (PreH13 : (left >= INT_MIN)) (PreH14 : (number_width >= INT_MIN)) (PreH15 : (position < left_length)) (PreH16 : (position < total_length)) (PreH17 : (1 <= count)) (PreH18 : (count <= 20)) (PreH19 : (1 <= number_width)) (PreH20 : (number_width <= 10)) (PreH21 : (0 <= left)) (PreH22 : (left < count)) (PreH23 : (0 <= right)) (PreH24 : (right < count)) (PreH25 : (1 <= left_length)) (PreH26 : (left_length <= number_width)) (PreH27 : (1 <= right_length)) (PreH28 : (right_length <= number_width)) (PreH29 : (total_length = (left_length + right_length ))) (PreH30 : (0 <= position)) (PreH31 : (position <= total_length)) (PreH32 : (((@Zlength (@list Z)) (rows)) = count)) (PreH33 : (((@Zlength Z) (lens)) = count)) (PreH34 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH35 : ((@Forall Z) (Z.le (1)) lens )) (PreH36 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH37 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH38 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH39 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH40 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH41 : (FlatRows flat rows count number_width )) (PreH42 : (ConcatCompareLoopState rows lens left right left_length right_length position )),
  (((left * number_width ) + position ) < (count * number_width ))
.

Definition compare_concatenated_order_entail_wit_3 :=
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (numbers: Z) (lengths: Z) (number_width: Z) (left: Z) (right: Z) (left_length: Z) (right_length: Z) (total_length: Z) (position: Z)  (PreH1 : (position >= left_length)) (PreH2 : (position < total_length)) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (0 <= left)) (PreH8 : (left < count)) (PreH9 : (0 <= right)) (PreH10 : (right < count)) (PreH11 : (1 <= left_length)) (PreH12 : (left_length <= number_width)) (PreH13 : (1 <= right_length)) (PreH14 : (right_length <= number_width)) (PreH15 : (total_length = (left_length + right_length ))) (PreH16 : (0 <= position)) (PreH17 : (position <= total_length)) (PreH18 : (((@Zlength (@list Z)) (rows)) = count)) (PreH19 : (((@Zlength Z) (lens)) = count)) (PreH20 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH21 : ((@Forall Z) (Z.le (1)) lens )) (PreH22 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH23 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH24 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH25 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH26 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH27 : (FlatRows flat rows count number_width )) (PreH28 : (ConcatCompareLoopState rows lens left right left_length right_length position )),
  ((( &( "right_then_left" ) )) # Int  |->_)
  **  ((( &( "left_then_right" ) )) # Int  |->_)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "left_length" ) )) # Int  |-> left_length)
  **  ((( &( "right_length" ) )) # Int  |-> right_length)
  **  ((( &( "total_length" ) )) # Int  |-> total_length)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
|--
  “ (0 <= (position - left_length )) ”
  &&  “ ((position - left_length ) < number_width) ”
  &&  “ (0 <= (((right * number_width ) + position ) - left_length )) ”
  &&  “ ((((right * number_width ) + position ) - left_length ) < (count * number_width )) ”
  &&  “ (total_length <= INT_MAX) ”
  &&  “ (right_length <= INT_MAX) ”
  &&  “ (left <= INT_MAX) ”
  &&  “ (total_length >= INT_MIN) ”
  &&  “ (right_length >= INT_MIN) ”
  &&  “ (left >= INT_MIN) ”
  &&  “ (position >= left_length) ”
  &&  “ (position < total_length) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (0 <= left) ”
  &&  “ (left < count) ”
  &&  “ (0 <= right) ”
  &&  “ (right < count) ”
  &&  “ (1 <= left_length) ”
  &&  “ (left_length <= number_width) ”
  &&  “ (1 <= right_length) ”
  &&  “ (right_length <= number_width) ”
  &&  “ (total_length = (left_length + right_length )) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= total_length) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (((@Zlength Z) (lens)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ (FlatRows flat rows count number_width ) ”
  &&  “ (ConcatCompareLoopState rows lens left right left_length right_length position ) ”
  &&  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "left_length" ) )) # Int  |-> left_length)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "right_then_left" ) )) # Int  |->_)
  **  ((( &( "left_then_right" ) )) # Int  |->_)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right_length" ) )) # Int  |-> right_length)
  **  ((( &( "total_length" ) )) # Int  |-> total_length)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
) \/
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (left: Z) (right: Z) (left_length: Z) (right_length: Z) (total_length: Z) (position: Z)  (PreH1 : (position <= INT_MAX)) (PreH2 : (total_length <= INT_MAX)) (PreH3 : (right_length <= INT_MAX)) (PreH4 : (left_length <= INT_MAX)) (PreH5 : (right <= INT_MAX)) (PreH6 : (left <= INT_MAX)) (PreH7 : (number_width <= INT_MAX)) (PreH8 : (position >= INT_MIN)) (PreH9 : (total_length >= INT_MIN)) (PreH10 : (right_length >= INT_MIN)) (PreH11 : (left_length >= INT_MIN)) (PreH12 : (right >= INT_MIN)) (PreH13 : (left >= INT_MIN)) (PreH14 : (number_width >= INT_MIN)) (PreH15 : (position >= left_length)) (PreH16 : (position < total_length)) (PreH17 : (1 <= count)) (PreH18 : (count <= 20)) (PreH19 : (1 <= number_width)) (PreH20 : (number_width <= 10)) (PreH21 : (0 <= left)) (PreH22 : (left < count)) (PreH23 : (0 <= right)) (PreH24 : (right < count)) (PreH25 : (1 <= left_length)) (PreH26 : (left_length <= number_width)) (PreH27 : (1 <= right_length)) (PreH28 : (right_length <= number_width)) (PreH29 : (total_length = (left_length + right_length ))) (PreH30 : (0 <= position)) (PreH31 : (position <= total_length)) (PreH32 : (((@Zlength (@list Z)) (rows)) = count)) (PreH33 : (((@Zlength Z) (lens)) = count)) (PreH34 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH35 : ((@Forall Z) (Z.le (1)) lens )) (PreH36 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH37 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH38 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH39 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH40 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH41 : (FlatRows flat rows count number_width )) (PreH42 : (ConcatCompareLoopState rows lens left right left_length right_length position )),
  TT && emp 
|--
  “ ((((right * number_width ) + position ) - left_length ) < (count * number_width )) ”
  &&  emp
).

Definition compare_concatenated_order_entail_wit_3_split_goal_1 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (left: Z) (right: Z) (left_length: Z) (right_length: Z) (total_length: Z) (position: Z)  (PreH1 : (position <= INT_MAX)) (PreH2 : (total_length <= INT_MAX)) (PreH3 : (right_length <= INT_MAX)) (PreH4 : (left_length <= INT_MAX)) (PreH5 : (right <= INT_MAX)) (PreH6 : (left <= INT_MAX)) (PreH7 : (number_width <= INT_MAX)) (PreH8 : (position >= INT_MIN)) (PreH9 : (total_length >= INT_MIN)) (PreH10 : (right_length >= INT_MIN)) (PreH11 : (left_length >= INT_MIN)) (PreH12 : (right >= INT_MIN)) (PreH13 : (left >= INT_MIN)) (PreH14 : (number_width >= INT_MIN)) (PreH15 : (position >= left_length)) (PreH16 : (position < total_length)) (PreH17 : (1 <= count)) (PreH18 : (count <= 20)) (PreH19 : (1 <= number_width)) (PreH20 : (number_width <= 10)) (PreH21 : (0 <= left)) (PreH22 : (left < count)) (PreH23 : (0 <= right)) (PreH24 : (right < count)) (PreH25 : (1 <= left_length)) (PreH26 : (left_length <= number_width)) (PreH27 : (1 <= right_length)) (PreH28 : (right_length <= number_width)) (PreH29 : (total_length = (left_length + right_length ))) (PreH30 : (0 <= position)) (PreH31 : (position <= total_length)) (PreH32 : (((@Zlength (@list Z)) (rows)) = count)) (PreH33 : (((@Zlength Z) (lens)) = count)) (PreH34 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH35 : ((@Forall Z) (Z.le (1)) lens )) (PreH36 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH37 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH38 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH39 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH40 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH41 : (FlatRows flat rows count number_width )) (PreH42 : (ConcatCompareLoopState rows lens left right left_length right_length position )),
  ((((right * number_width ) + position ) - left_length ) < (count * number_width ))
.

Definition compare_concatenated_order_entail_wit_4_1 :=
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (numbers: Z) (lengths: Z) (number_width: Z) (left: Z) (right: Z) (left_length: Z) (right_length: Z) (total_length: Z) (position: Z)  (PreH1 : (0 <= position)) (PreH2 : (position < number_width)) (PreH3 : (0 <= ((left * number_width ) + position ))) (PreH4 : (((left * number_width ) + position ) < (count * number_width ))) (PreH5 : (total_length <= INT_MAX)) (PreH6 : (right_length <= INT_MAX)) (PreH7 : (left_length <= INT_MAX)) (PreH8 : (right <= INT_MAX)) (PreH9 : (total_length >= INT_MIN)) (PreH10 : (right_length >= INT_MIN)) (PreH11 : (left_length >= INT_MIN)) (PreH12 : (right >= INT_MIN)) (PreH13 : (position < left_length)) (PreH14 : (position < total_length)) (PreH15 : (1 <= count)) (PreH16 : (count <= 20)) (PreH17 : (1 <= number_width)) (PreH18 : (number_width <= 10)) (PreH19 : (0 <= left)) (PreH20 : (left < count)) (PreH21 : (0 <= right)) (PreH22 : (right < count)) (PreH23 : (1 <= left_length)) (PreH24 : (left_length <= number_width)) (PreH25 : (1 <= right_length)) (PreH26 : (right_length <= number_width)) (PreH27 : (total_length = (left_length + right_length ))) (PreH28 : (0 <= position)) (PreH29 : (position <= total_length)) (PreH30 : (((@Zlength (@list Z)) (rows)) = count)) (PreH31 : (((@Zlength Z) (lens)) = count)) (PreH32 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH33 : ((@Forall Z) (Z.le (1)) lens )) (PreH34 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH35 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH36 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH37 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH38 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH39 : (FlatRows flat rows count number_width )) (PreH40 : (ConcatCompareLoopState rows lens left right left_length right_length position )),
  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
|--
  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (0 <= left) ”
  &&  “ (left < count) ”
  &&  “ (0 <= right) ”
  &&  “ (right < count) ”
  &&  “ (1 <= left_length) ”
  &&  “ (left_length <= number_width) ”
  &&  “ (1 <= right_length) ”
  &&  “ (right_length <= number_width) ”
  &&  “ (total_length = (left_length + right_length )) ”
  &&  “ (0 <= position) ”
  &&  “ (position < total_length) ”
  &&  “ ((Znth ((left * number_width ) + position ) flat 0) = (ConcatLeftDigit (rows) (lens) (left) (right) (position))) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (((@Zlength Z) (lens)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ (FlatRows flat rows count number_width ) ”
  &&  “ (ConcatCompareLoopState rows lens left right left_length right_length position ) ”
  &&  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
) \/
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (left: Z) (right: Z) (left_length: Z) (right_length: Z) (total_length: Z) (position: Z)  (PreH1 : (0 <= position)) (PreH2 : (position < number_width)) (PreH3 : (0 <= ((left * number_width ) + position ))) (PreH4 : (((left * number_width ) + position ) < (count * number_width ))) (PreH5 : (total_length <= INT_MAX)) (PreH6 : (right_length <= INT_MAX)) (PreH7 : (left_length <= INT_MAX)) (PreH8 : (right <= INT_MAX)) (PreH9 : (total_length >= INT_MIN)) (PreH10 : (right_length >= INT_MIN)) (PreH11 : (left_length >= INT_MIN)) (PreH12 : (right >= INT_MIN)) (PreH13 : (position < left_length)) (PreH14 : (position < total_length)) (PreH15 : (1 <= count)) (PreH16 : (count <= 20)) (PreH17 : (1 <= number_width)) (PreH18 : (number_width <= 10)) (PreH19 : (0 <= left)) (PreH20 : (left < count)) (PreH21 : (0 <= right)) (PreH22 : (right < count)) (PreH23 : (1 <= left_length)) (PreH24 : (left_length <= number_width)) (PreH25 : (1 <= right_length)) (PreH26 : (right_length <= number_width)) (PreH27 : (total_length = (left_length + right_length ))) (PreH28 : (0 <= position)) (PreH29 : (position <= total_length)) (PreH30 : (((@Zlength (@list Z)) (rows)) = count)) (PreH31 : (((@Zlength Z) (lens)) = count)) (PreH32 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH33 : ((@Forall Z) (Z.le (1)) lens )) (PreH34 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH35 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH36 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH37 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH38 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH39 : (FlatRows flat rows count number_width )) (PreH40 : (ConcatCompareLoopState rows lens left right left_length right_length position )),
  TT && emp 
|--
  “ ((Znth ((left * number_width ) + position ) flat 0) = (ConcatLeftDigit (rows) (lens) (left) (right) (position))) ”
  &&  emp
).

Definition compare_concatenated_order_entail_wit_4_1_split_goal_1 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (left: Z) (right: Z) (left_length: Z) (right_length: Z) (total_length: Z) (position: Z)  (PreH1 : (0 <= position)) (PreH2 : (position < number_width)) (PreH3 : (0 <= ((left * number_width ) + position ))) (PreH4 : (((left * number_width ) + position ) < (count * number_width ))) (PreH5 : (total_length <= INT_MAX)) (PreH6 : (right_length <= INT_MAX)) (PreH7 : (left_length <= INT_MAX)) (PreH8 : (right <= INT_MAX)) (PreH9 : (total_length >= INT_MIN)) (PreH10 : (right_length >= INT_MIN)) (PreH11 : (left_length >= INT_MIN)) (PreH12 : (right >= INT_MIN)) (PreH13 : (position < left_length)) (PreH14 : (position < total_length)) (PreH15 : (1 <= count)) (PreH16 : (count <= 20)) (PreH17 : (1 <= number_width)) (PreH18 : (number_width <= 10)) (PreH19 : (0 <= left)) (PreH20 : (left < count)) (PreH21 : (0 <= right)) (PreH22 : (right < count)) (PreH23 : (1 <= left_length)) (PreH24 : (left_length <= number_width)) (PreH25 : (1 <= right_length)) (PreH26 : (right_length <= number_width)) (PreH27 : (total_length = (left_length + right_length ))) (PreH28 : (0 <= position)) (PreH29 : (position <= total_length)) (PreH30 : (((@Zlength (@list Z)) (rows)) = count)) (PreH31 : (((@Zlength Z) (lens)) = count)) (PreH32 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH33 : ((@Forall Z) (Z.le (1)) lens )) (PreH34 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH35 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH36 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH37 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH38 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH39 : (FlatRows flat rows count number_width )) (PreH40 : (ConcatCompareLoopState rows lens left right left_length right_length position )),
  ((Znth ((left * number_width ) + position ) flat 0) = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))
.

Definition compare_concatenated_order_entail_wit_4_2 :=
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (numbers: Z) (lengths: Z) (number_width: Z) (left: Z) (right: Z) (left_length: Z) (right_length: Z) (total_length: Z) (position: Z)  (PreH1 : (0 <= (position - left_length ))) (PreH2 : ((position - left_length ) < number_width)) (PreH3 : (0 <= (((right * number_width ) + position ) - left_length ))) (PreH4 : ((((right * number_width ) + position ) - left_length ) < (count * number_width ))) (PreH5 : (total_length <= INT_MAX)) (PreH6 : (right_length <= INT_MAX)) (PreH7 : (left <= INT_MAX)) (PreH8 : (total_length >= INT_MIN)) (PreH9 : (right_length >= INT_MIN)) (PreH10 : (left >= INT_MIN)) (PreH11 : (position >= left_length)) (PreH12 : (position < total_length)) (PreH13 : (1 <= count)) (PreH14 : (count <= 20)) (PreH15 : (1 <= number_width)) (PreH16 : (number_width <= 10)) (PreH17 : (0 <= left)) (PreH18 : (left < count)) (PreH19 : (0 <= right)) (PreH20 : (right < count)) (PreH21 : (1 <= left_length)) (PreH22 : (left_length <= number_width)) (PreH23 : (1 <= right_length)) (PreH24 : (right_length <= number_width)) (PreH25 : (total_length = (left_length + right_length ))) (PreH26 : (0 <= position)) (PreH27 : (position <= total_length)) (PreH28 : (((@Zlength (@list Z)) (rows)) = count)) (PreH29 : (((@Zlength Z) (lens)) = count)) (PreH30 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH31 : ((@Forall Z) (Z.le (1)) lens )) (PreH32 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH33 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH34 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH35 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH36 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH37 : (FlatRows flat rows count number_width )) (PreH38 : (ConcatCompareLoopState rows lens left right left_length right_length position )),
  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
|--
  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (0 <= left) ”
  &&  “ (left < count) ”
  &&  “ (0 <= right) ”
  &&  “ (right < count) ”
  &&  “ (1 <= left_length) ”
  &&  “ (left_length <= number_width) ”
  &&  “ (1 <= right_length) ”
  &&  “ (right_length <= number_width) ”
  &&  “ (total_length = (left_length + right_length )) ”
  &&  “ (0 <= position) ”
  &&  “ (position < total_length) ”
  &&  “ ((Znth (((right * number_width ) + position ) - left_length ) flat 0) = (ConcatLeftDigit (rows) (lens) (left) (right) (position))) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (((@Zlength Z) (lens)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ (FlatRows flat rows count number_width ) ”
  &&  “ (ConcatCompareLoopState rows lens left right left_length right_length position ) ”
  &&  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
) \/
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (left: Z) (right: Z) (left_length: Z) (right_length: Z) (total_length: Z) (position: Z)  (PreH1 : (0 <= (position - left_length ))) (PreH2 : ((position - left_length ) < number_width)) (PreH3 : (0 <= (((right * number_width ) + position ) - left_length ))) (PreH4 : ((((right * number_width ) + position ) - left_length ) < (count * number_width ))) (PreH5 : (total_length <= INT_MAX)) (PreH6 : (right_length <= INT_MAX)) (PreH7 : (left <= INT_MAX)) (PreH8 : (total_length >= INT_MIN)) (PreH9 : (right_length >= INT_MIN)) (PreH10 : (left >= INT_MIN)) (PreH11 : (position >= left_length)) (PreH12 : (position < total_length)) (PreH13 : (1 <= count)) (PreH14 : (count <= 20)) (PreH15 : (1 <= number_width)) (PreH16 : (number_width <= 10)) (PreH17 : (0 <= left)) (PreH18 : (left < count)) (PreH19 : (0 <= right)) (PreH20 : (right < count)) (PreH21 : (1 <= left_length)) (PreH22 : (left_length <= number_width)) (PreH23 : (1 <= right_length)) (PreH24 : (right_length <= number_width)) (PreH25 : (total_length = (left_length + right_length ))) (PreH26 : (0 <= position)) (PreH27 : (position <= total_length)) (PreH28 : (((@Zlength (@list Z)) (rows)) = count)) (PreH29 : (((@Zlength Z) (lens)) = count)) (PreH30 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH31 : ((@Forall Z) (Z.le (1)) lens )) (PreH32 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH33 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH34 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH35 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH36 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH37 : (FlatRows flat rows count number_width )) (PreH38 : (ConcatCompareLoopState rows lens left right left_length right_length position )),
  TT && emp 
|--
  “ ((Znth (((right * number_width ) + position ) - left_length ) flat 0) = (ConcatLeftDigit (rows) (lens) (left) (right) (position))) ”
  &&  emp
).

Definition compare_concatenated_order_entail_wit_4_2_split_goal_1 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (left: Z) (right: Z) (left_length: Z) (right_length: Z) (total_length: Z) (position: Z)  (PreH1 : (0 <= (position - left_length ))) (PreH2 : ((position - left_length ) < number_width)) (PreH3 : (0 <= (((right * number_width ) + position ) - left_length ))) (PreH4 : ((((right * number_width ) + position ) - left_length ) < (count * number_width ))) (PreH5 : (total_length <= INT_MAX)) (PreH6 : (right_length <= INT_MAX)) (PreH7 : (left <= INT_MAX)) (PreH8 : (total_length >= INT_MIN)) (PreH9 : (right_length >= INT_MIN)) (PreH10 : (left >= INT_MIN)) (PreH11 : (position >= left_length)) (PreH12 : (position < total_length)) (PreH13 : (1 <= count)) (PreH14 : (count <= 20)) (PreH15 : (1 <= number_width)) (PreH16 : (number_width <= 10)) (PreH17 : (0 <= left)) (PreH18 : (left < count)) (PreH19 : (0 <= right)) (PreH20 : (right < count)) (PreH21 : (1 <= left_length)) (PreH22 : (left_length <= number_width)) (PreH23 : (1 <= right_length)) (PreH24 : (right_length <= number_width)) (PreH25 : (total_length = (left_length + right_length ))) (PreH26 : (0 <= position)) (PreH27 : (position <= total_length)) (PreH28 : (((@Zlength (@list Z)) (rows)) = count)) (PreH29 : (((@Zlength Z) (lens)) = count)) (PreH30 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH31 : ((@Forall Z) (Z.le (1)) lens )) (PreH32 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH33 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH34 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH35 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH36 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH37 : (FlatRows flat rows count number_width )) (PreH38 : (ConcatCompareLoopState rows lens left right left_length right_length position )),
  ((Znth (((right * number_width ) + position ) - left_length ) flat 0) = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))
.

Definition compare_concatenated_order_entail_wit_5 :=
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (numbers: Z) (lengths: Z) (number_width: Z) (left: Z) (right: Z) (left_length: Z) (right_length: Z) (total_length: Z) (position: Z) (left_then_right: Z)  (PreH1 : (position < right_length)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (0 <= left)) (PreH7 : (left < count)) (PreH8 : (0 <= right)) (PreH9 : (right < count)) (PreH10 : (1 <= left_length)) (PreH11 : (left_length <= number_width)) (PreH12 : (1 <= right_length)) (PreH13 : (right_length <= number_width)) (PreH14 : (total_length = (left_length + right_length ))) (PreH15 : (0 <= position)) (PreH16 : (position < total_length)) (PreH17 : (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))) (PreH18 : (((@Zlength (@list Z)) (rows)) = count)) (PreH19 : (((@Zlength Z) (lens)) = count)) (PreH20 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH21 : ((@Forall Z) (Z.le (1)) lens )) (PreH22 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH23 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH24 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH25 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH26 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH27 : (FlatRows flat rows count number_width )) (PreH28 : (ConcatCompareLoopState rows lens left right left_length right_length position )),
  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "left_length" ) )) # Int  |-> left_length)
  **  ((( &( "right_length" ) )) # Int  |-> right_length)
  **  ((( &( "total_length" ) )) # Int  |-> total_length)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "left_then_right" ) )) # Int  |-> left_then_right)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  ((( &( "right_then_left" ) )) # Int  |->_)
|--
  “ (0 <= position) ”
  &&  “ (position < number_width) ”
  &&  “ (0 <= ((right * number_width ) + position )) ”
  &&  “ (((right * number_width ) + position ) < (count * number_width )) ”
  &&  “ (left_then_right <= INT_MAX) ”
  &&  “ (total_length <= INT_MAX) ”
  &&  “ (right_length <= INT_MAX) ”
  &&  “ (left_length <= INT_MAX) ”
  &&  “ (left <= INT_MAX) ”
  &&  “ (left_then_right >= INT_MIN) ”
  &&  “ (total_length >= INT_MIN) ”
  &&  “ (right_length >= INT_MIN) ”
  &&  “ (left_length >= INT_MIN) ”
  &&  “ (left >= INT_MIN) ”
  &&  “ (position < right_length) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (0 <= left) ”
  &&  “ (left < count) ”
  &&  “ (0 <= right) ”
  &&  “ (right < count) ”
  &&  “ (1 <= left_length) ”
  &&  “ (left_length <= number_width) ”
  &&  “ (1 <= right_length) ”
  &&  “ (right_length <= number_width) ”
  &&  “ (total_length = (left_length + right_length )) ”
  &&  “ (0 <= position) ”
  &&  “ (position < total_length) ”
  &&  “ (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position))) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (((@Zlength Z) (lens)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ (FlatRows flat rows count number_width ) ”
  &&  “ (ConcatCompareLoopState rows lens left right left_length right_length position ) ”
  &&  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "left_length" ) )) # Int  |-> left_length)
  **  ((( &( "right_length" ) )) # Int  |-> right_length)
  **  ((( &( "total_length" ) )) # Int  |-> total_length)
  **  ((( &( "left_then_right" ) )) # Int  |-> left_then_right)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  ((( &( "right_then_left" ) )) # Int  |->_)
) \/
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (left: Z) (right: Z) (left_length: Z) (right_length: Z) (total_length: Z) (position: Z) (left_then_right: Z)  (PreH1 : (left_then_right <= INT_MAX)) (PreH2 : (position <= INT_MAX)) (PreH3 : (total_length <= INT_MAX)) (PreH4 : (right_length <= INT_MAX)) (PreH5 : (left_length <= INT_MAX)) (PreH6 : (right <= INT_MAX)) (PreH7 : (left <= INT_MAX)) (PreH8 : (number_width <= INT_MAX)) (PreH9 : (left_then_right >= INT_MIN)) (PreH10 : (position >= INT_MIN)) (PreH11 : (total_length >= INT_MIN)) (PreH12 : (right_length >= INT_MIN)) (PreH13 : (left_length >= INT_MIN)) (PreH14 : (right >= INT_MIN)) (PreH15 : (left >= INT_MIN)) (PreH16 : (number_width >= INT_MIN)) (PreH17 : (position < right_length)) (PreH18 : (1 <= count)) (PreH19 : (count <= 20)) (PreH20 : (1 <= number_width)) (PreH21 : (number_width <= 10)) (PreH22 : (0 <= left)) (PreH23 : (left < count)) (PreH24 : (0 <= right)) (PreH25 : (right < count)) (PreH26 : (1 <= left_length)) (PreH27 : (left_length <= number_width)) (PreH28 : (1 <= right_length)) (PreH29 : (right_length <= number_width)) (PreH30 : (total_length = (left_length + right_length ))) (PreH31 : (0 <= position)) (PreH32 : (position < total_length)) (PreH33 : (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))) (PreH34 : (((@Zlength (@list Z)) (rows)) = count)) (PreH35 : (((@Zlength Z) (lens)) = count)) (PreH36 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH37 : ((@Forall Z) (Z.le (1)) lens )) (PreH38 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH39 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH40 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH41 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH42 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH43 : (FlatRows flat rows count number_width )) (PreH44 : (ConcatCompareLoopState rows lens left right left_length right_length position )),
  TT && emp 
|--
  “ (((right * number_width ) + position ) < (count * number_width )) ”
  &&  emp
).

Definition compare_concatenated_order_entail_wit_5_split_goal_1 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (left: Z) (right: Z) (left_length: Z) (right_length: Z) (total_length: Z) (position: Z) (left_then_right: Z)  (PreH1 : (left_then_right <= INT_MAX)) (PreH2 : (position <= INT_MAX)) (PreH3 : (total_length <= INT_MAX)) (PreH4 : (right_length <= INT_MAX)) (PreH5 : (left_length <= INT_MAX)) (PreH6 : (right <= INT_MAX)) (PreH7 : (left <= INT_MAX)) (PreH8 : (number_width <= INT_MAX)) (PreH9 : (left_then_right >= INT_MIN)) (PreH10 : (position >= INT_MIN)) (PreH11 : (total_length >= INT_MIN)) (PreH12 : (right_length >= INT_MIN)) (PreH13 : (left_length >= INT_MIN)) (PreH14 : (right >= INT_MIN)) (PreH15 : (left >= INT_MIN)) (PreH16 : (number_width >= INT_MIN)) (PreH17 : (position < right_length)) (PreH18 : (1 <= count)) (PreH19 : (count <= 20)) (PreH20 : (1 <= number_width)) (PreH21 : (number_width <= 10)) (PreH22 : (0 <= left)) (PreH23 : (left < count)) (PreH24 : (0 <= right)) (PreH25 : (right < count)) (PreH26 : (1 <= left_length)) (PreH27 : (left_length <= number_width)) (PreH28 : (1 <= right_length)) (PreH29 : (right_length <= number_width)) (PreH30 : (total_length = (left_length + right_length ))) (PreH31 : (0 <= position)) (PreH32 : (position < total_length)) (PreH33 : (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))) (PreH34 : (((@Zlength (@list Z)) (rows)) = count)) (PreH35 : (((@Zlength Z) (lens)) = count)) (PreH36 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH37 : ((@Forall Z) (Z.le (1)) lens )) (PreH38 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH39 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH40 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH41 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH42 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH43 : (FlatRows flat rows count number_width )) (PreH44 : (ConcatCompareLoopState rows lens left right left_length right_length position )),
  (((right * number_width ) + position ) < (count * number_width ))
.

Definition compare_concatenated_order_entail_wit_6 :=
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (numbers: Z) (lengths: Z) (number_width: Z) (left: Z) (right: Z) (left_length: Z) (right_length: Z) (total_length: Z) (position: Z) (left_then_right: Z)  (PreH1 : (position >= right_length)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (0 <= left)) (PreH7 : (left < count)) (PreH8 : (0 <= right)) (PreH9 : (right < count)) (PreH10 : (1 <= left_length)) (PreH11 : (left_length <= number_width)) (PreH12 : (1 <= right_length)) (PreH13 : (right_length <= number_width)) (PreH14 : (total_length = (left_length + right_length ))) (PreH15 : (0 <= position)) (PreH16 : (position < total_length)) (PreH17 : (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))) (PreH18 : (((@Zlength (@list Z)) (rows)) = count)) (PreH19 : (((@Zlength Z) (lens)) = count)) (PreH20 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH21 : ((@Forall Z) (Z.le (1)) lens )) (PreH22 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH23 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH24 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH25 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH26 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH27 : (FlatRows flat rows count number_width )) (PreH28 : (ConcatCompareLoopState rows lens left right left_length right_length position )),
  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "left_length" ) )) # Int  |-> left_length)
  **  ((( &( "right_length" ) )) # Int  |-> right_length)
  **  ((( &( "total_length" ) )) # Int  |-> total_length)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "left_then_right" ) )) # Int  |-> left_then_right)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  ((( &( "right_then_left" ) )) # Int  |->_)
|--
  “ (0 <= (position - right_length )) ”
  &&  “ ((position - right_length ) < number_width) ”
  &&  “ (0 <= (((left * number_width ) + position ) - right_length )) ”
  &&  “ ((((left * number_width ) + position ) - right_length ) < (count * number_width )) ”
  &&  “ (left_then_right <= INT_MAX) ”
  &&  “ (total_length <= INT_MAX) ”
  &&  “ (left_length <= INT_MAX) ”
  &&  “ (right <= INT_MAX) ”
  &&  “ (left_then_right >= INT_MIN) ”
  &&  “ (total_length >= INT_MIN) ”
  &&  “ (left_length >= INT_MIN) ”
  &&  “ (right >= INT_MIN) ”
  &&  “ (position >= right_length) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (0 <= left) ”
  &&  “ (left < count) ”
  &&  “ (0 <= right) ”
  &&  “ (right < count) ”
  &&  “ (1 <= left_length) ”
  &&  “ (left_length <= number_width) ”
  &&  “ (1 <= right_length) ”
  &&  “ (right_length <= number_width) ”
  &&  “ (total_length = (left_length + right_length )) ”
  &&  “ (0 <= position) ”
  &&  “ (position < total_length) ”
  &&  “ (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position))) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (((@Zlength Z) (lens)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ (FlatRows flat rows count number_width ) ”
  &&  “ (ConcatCompareLoopState rows lens left right left_length right_length position ) ”
  &&  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "right_length" ) )) # Int  |-> right_length)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "left_length" ) )) # Int  |-> left_length)
  **  ((( &( "total_length" ) )) # Int  |-> total_length)
  **  ((( &( "left_then_right" ) )) # Int  |-> left_then_right)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  ((( &( "right_then_left" ) )) # Int  |->_)
) \/
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (left: Z) (right: Z) (left_length: Z) (right_length: Z) (total_length: Z) (position: Z) (left_then_right: Z)  (PreH1 : (left_then_right <= INT_MAX)) (PreH2 : (position <= INT_MAX)) (PreH3 : (total_length <= INT_MAX)) (PreH4 : (right_length <= INT_MAX)) (PreH5 : (left_length <= INT_MAX)) (PreH6 : (right <= INT_MAX)) (PreH7 : (left <= INT_MAX)) (PreH8 : (number_width <= INT_MAX)) (PreH9 : (left_then_right >= INT_MIN)) (PreH10 : (position >= INT_MIN)) (PreH11 : (total_length >= INT_MIN)) (PreH12 : (right_length >= INT_MIN)) (PreH13 : (left_length >= INT_MIN)) (PreH14 : (right >= INT_MIN)) (PreH15 : (left >= INT_MIN)) (PreH16 : (number_width >= INT_MIN)) (PreH17 : (position >= right_length)) (PreH18 : (1 <= count)) (PreH19 : (count <= 20)) (PreH20 : (1 <= number_width)) (PreH21 : (number_width <= 10)) (PreH22 : (0 <= left)) (PreH23 : (left < count)) (PreH24 : (0 <= right)) (PreH25 : (right < count)) (PreH26 : (1 <= left_length)) (PreH27 : (left_length <= number_width)) (PreH28 : (1 <= right_length)) (PreH29 : (right_length <= number_width)) (PreH30 : (total_length = (left_length + right_length ))) (PreH31 : (0 <= position)) (PreH32 : (position < total_length)) (PreH33 : (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))) (PreH34 : (((@Zlength (@list Z)) (rows)) = count)) (PreH35 : (((@Zlength Z) (lens)) = count)) (PreH36 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH37 : ((@Forall Z) (Z.le (1)) lens )) (PreH38 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH39 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH40 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH41 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH42 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH43 : (FlatRows flat rows count number_width )) (PreH44 : (ConcatCompareLoopState rows lens left right left_length right_length position )),
  TT && emp 
|--
  “ ((((left * number_width ) + position ) - right_length ) < (count * number_width )) ”
  &&  emp
).

Definition compare_concatenated_order_entail_wit_6_split_goal_1 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (left: Z) (right: Z) (left_length: Z) (right_length: Z) (total_length: Z) (position: Z) (left_then_right: Z)  (PreH1 : (left_then_right <= INT_MAX)) (PreH2 : (position <= INT_MAX)) (PreH3 : (total_length <= INT_MAX)) (PreH4 : (right_length <= INT_MAX)) (PreH5 : (left_length <= INT_MAX)) (PreH6 : (right <= INT_MAX)) (PreH7 : (left <= INT_MAX)) (PreH8 : (number_width <= INT_MAX)) (PreH9 : (left_then_right >= INT_MIN)) (PreH10 : (position >= INT_MIN)) (PreH11 : (total_length >= INT_MIN)) (PreH12 : (right_length >= INT_MIN)) (PreH13 : (left_length >= INT_MIN)) (PreH14 : (right >= INT_MIN)) (PreH15 : (left >= INT_MIN)) (PreH16 : (number_width >= INT_MIN)) (PreH17 : (position >= right_length)) (PreH18 : (1 <= count)) (PreH19 : (count <= 20)) (PreH20 : (1 <= number_width)) (PreH21 : (number_width <= 10)) (PreH22 : (0 <= left)) (PreH23 : (left < count)) (PreH24 : (0 <= right)) (PreH25 : (right < count)) (PreH26 : (1 <= left_length)) (PreH27 : (left_length <= number_width)) (PreH28 : (1 <= right_length)) (PreH29 : (right_length <= number_width)) (PreH30 : (total_length = (left_length + right_length ))) (PreH31 : (0 <= position)) (PreH32 : (position < total_length)) (PreH33 : (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))) (PreH34 : (((@Zlength (@list Z)) (rows)) = count)) (PreH35 : (((@Zlength Z) (lens)) = count)) (PreH36 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH37 : ((@Forall Z) (Z.le (1)) lens )) (PreH38 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH39 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH40 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH41 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH42 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH43 : (FlatRows flat rows count number_width )) (PreH44 : (ConcatCompareLoopState rows lens left right left_length right_length position )),
  ((((left * number_width ) + position ) - right_length ) < (count * number_width ))
.

Definition compare_concatenated_order_entail_wit_7_1 :=
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (numbers: Z) (lengths: Z) (number_width: Z) (left: Z) (right: Z) (left_length: Z) (right_length: Z) (total_length: Z) (position: Z) (left_then_right: Z)  (PreH1 : (0 <= position)) (PreH2 : (position < number_width)) (PreH3 : (0 <= ((right * number_width ) + position ))) (PreH4 : (((right * number_width ) + position ) < (count * number_width ))) (PreH5 : (left_then_right <= INT_MAX)) (PreH6 : (total_length <= INT_MAX)) (PreH7 : (right_length <= INT_MAX)) (PreH8 : (left_length <= INT_MAX)) (PreH9 : (left <= INT_MAX)) (PreH10 : (left_then_right >= INT_MIN)) (PreH11 : (total_length >= INT_MIN)) (PreH12 : (right_length >= INT_MIN)) (PreH13 : (left_length >= INT_MIN)) (PreH14 : (left >= INT_MIN)) (PreH15 : (position < right_length)) (PreH16 : (1 <= count)) (PreH17 : (count <= 20)) (PreH18 : (1 <= number_width)) (PreH19 : (number_width <= 10)) (PreH20 : (0 <= left)) (PreH21 : (left < count)) (PreH22 : (0 <= right)) (PreH23 : (right < count)) (PreH24 : (1 <= left_length)) (PreH25 : (left_length <= number_width)) (PreH26 : (1 <= right_length)) (PreH27 : (right_length <= number_width)) (PreH28 : (total_length = (left_length + right_length ))) (PreH29 : (0 <= position)) (PreH30 : (position < total_length)) (PreH31 : (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))) (PreH32 : (((@Zlength (@list Z)) (rows)) = count)) (PreH33 : (((@Zlength Z) (lens)) = count)) (PreH34 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH35 : ((@Forall Z) (Z.le (1)) lens )) (PreH36 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH37 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH38 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH39 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH40 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH41 : (FlatRows flat rows count number_width )) (PreH42 : (ConcatCompareLoopState rows lens left right left_length right_length position )),
  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
|--
  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (0 <= left) ”
  &&  “ (left < count) ”
  &&  “ (0 <= right) ”
  &&  “ (right < count) ”
  &&  “ (1 <= left_length) ”
  &&  “ (left_length <= number_width) ”
  &&  “ (1 <= right_length) ”
  &&  “ (right_length <= number_width) ”
  &&  “ (total_length = (left_length + right_length )) ”
  &&  “ (0 <= position) ”
  &&  “ (position < total_length) ”
  &&  “ (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position))) ”
  &&  “ ((Znth ((right * number_width ) + position ) flat 0) = (ConcatRightDigit (rows) (lens) (left) (right) (position))) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (((@Zlength Z) (lens)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ (FlatRows flat rows count number_width ) ”
  &&  “ (ConcatCompareLoopState rows lens left right left_length right_length position ) ”
  &&  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
) \/
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (left: Z) (right: Z) (left_length: Z) (right_length: Z) (total_length: Z) (position: Z) (left_then_right: Z)  (PreH1 : (0 <= position)) (PreH2 : (position < number_width)) (PreH3 : (0 <= ((right * number_width ) + position ))) (PreH4 : (((right * number_width ) + position ) < (count * number_width ))) (PreH5 : (left_then_right <= INT_MAX)) (PreH6 : (total_length <= INT_MAX)) (PreH7 : (right_length <= INT_MAX)) (PreH8 : (left_length <= INT_MAX)) (PreH9 : (left <= INT_MAX)) (PreH10 : (left_then_right >= INT_MIN)) (PreH11 : (total_length >= INT_MIN)) (PreH12 : (right_length >= INT_MIN)) (PreH13 : (left_length >= INT_MIN)) (PreH14 : (left >= INT_MIN)) (PreH15 : (position < right_length)) (PreH16 : (1 <= count)) (PreH17 : (count <= 20)) (PreH18 : (1 <= number_width)) (PreH19 : (number_width <= 10)) (PreH20 : (0 <= left)) (PreH21 : (left < count)) (PreH22 : (0 <= right)) (PreH23 : (right < count)) (PreH24 : (1 <= left_length)) (PreH25 : (left_length <= number_width)) (PreH26 : (1 <= right_length)) (PreH27 : (right_length <= number_width)) (PreH28 : (total_length = (left_length + right_length ))) (PreH29 : (0 <= position)) (PreH30 : (position < total_length)) (PreH31 : (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))) (PreH32 : (((@Zlength (@list Z)) (rows)) = count)) (PreH33 : (((@Zlength Z) (lens)) = count)) (PreH34 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH35 : ((@Forall Z) (Z.le (1)) lens )) (PreH36 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH37 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH38 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH39 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH40 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH41 : (FlatRows flat rows count number_width )) (PreH42 : (ConcatCompareLoopState rows lens left right left_length right_length position )),
  TT && emp 
|--
  “ ((Znth ((right * number_width ) + position ) flat 0) = (ConcatRightDigit (rows) (lens) (left) (right) (position))) ”
  &&  emp
).

Definition compare_concatenated_order_entail_wit_7_1_split_goal_1 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (left: Z) (right: Z) (left_length: Z) (right_length: Z) (total_length: Z) (position: Z) (left_then_right: Z)  (PreH1 : (0 <= position)) (PreH2 : (position < number_width)) (PreH3 : (0 <= ((right * number_width ) + position ))) (PreH4 : (((right * number_width ) + position ) < (count * number_width ))) (PreH5 : (left_then_right <= INT_MAX)) (PreH6 : (total_length <= INT_MAX)) (PreH7 : (right_length <= INT_MAX)) (PreH8 : (left_length <= INT_MAX)) (PreH9 : (left <= INT_MAX)) (PreH10 : (left_then_right >= INT_MIN)) (PreH11 : (total_length >= INT_MIN)) (PreH12 : (right_length >= INT_MIN)) (PreH13 : (left_length >= INT_MIN)) (PreH14 : (left >= INT_MIN)) (PreH15 : (position < right_length)) (PreH16 : (1 <= count)) (PreH17 : (count <= 20)) (PreH18 : (1 <= number_width)) (PreH19 : (number_width <= 10)) (PreH20 : (0 <= left)) (PreH21 : (left < count)) (PreH22 : (0 <= right)) (PreH23 : (right < count)) (PreH24 : (1 <= left_length)) (PreH25 : (left_length <= number_width)) (PreH26 : (1 <= right_length)) (PreH27 : (right_length <= number_width)) (PreH28 : (total_length = (left_length + right_length ))) (PreH29 : (0 <= position)) (PreH30 : (position < total_length)) (PreH31 : (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))) (PreH32 : (((@Zlength (@list Z)) (rows)) = count)) (PreH33 : (((@Zlength Z) (lens)) = count)) (PreH34 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH35 : ((@Forall Z) (Z.le (1)) lens )) (PreH36 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH37 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH38 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH39 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH40 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH41 : (FlatRows flat rows count number_width )) (PreH42 : (ConcatCompareLoopState rows lens left right left_length right_length position )),
  ((Znth ((right * number_width ) + position ) flat 0) = (ConcatRightDigit (rows) (lens) (left) (right) (position)))
.

Definition compare_concatenated_order_entail_wit_7_2 :=
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (numbers: Z) (lengths: Z) (number_width: Z) (left: Z) (right: Z) (left_length: Z) (right_length: Z) (total_length: Z) (position: Z) (left_then_right: Z)  (PreH1 : (0 <= (position - right_length ))) (PreH2 : ((position - right_length ) < number_width)) (PreH3 : (0 <= (((left * number_width ) + position ) - right_length ))) (PreH4 : ((((left * number_width ) + position ) - right_length ) < (count * number_width ))) (PreH5 : (left_then_right <= INT_MAX)) (PreH6 : (total_length <= INT_MAX)) (PreH7 : (left_length <= INT_MAX)) (PreH8 : (right <= INT_MAX)) (PreH9 : (left_then_right >= INT_MIN)) (PreH10 : (total_length >= INT_MIN)) (PreH11 : (left_length >= INT_MIN)) (PreH12 : (right >= INT_MIN)) (PreH13 : (position >= right_length)) (PreH14 : (1 <= count)) (PreH15 : (count <= 20)) (PreH16 : (1 <= number_width)) (PreH17 : (number_width <= 10)) (PreH18 : (0 <= left)) (PreH19 : (left < count)) (PreH20 : (0 <= right)) (PreH21 : (right < count)) (PreH22 : (1 <= left_length)) (PreH23 : (left_length <= number_width)) (PreH24 : (1 <= right_length)) (PreH25 : (right_length <= number_width)) (PreH26 : (total_length = (left_length + right_length ))) (PreH27 : (0 <= position)) (PreH28 : (position < total_length)) (PreH29 : (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))) (PreH30 : (((@Zlength (@list Z)) (rows)) = count)) (PreH31 : (((@Zlength Z) (lens)) = count)) (PreH32 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH33 : ((@Forall Z) (Z.le (1)) lens )) (PreH34 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH35 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH36 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH37 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH38 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH39 : (FlatRows flat rows count number_width )) (PreH40 : (ConcatCompareLoopState rows lens left right left_length right_length position )),
  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
|--
  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (0 <= left) ”
  &&  “ (left < count) ”
  &&  “ (0 <= right) ”
  &&  “ (right < count) ”
  &&  “ (1 <= left_length) ”
  &&  “ (left_length <= number_width) ”
  &&  “ (1 <= right_length) ”
  &&  “ (right_length <= number_width) ”
  &&  “ (total_length = (left_length + right_length )) ”
  &&  “ (0 <= position) ”
  &&  “ (position < total_length) ”
  &&  “ (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position))) ”
  &&  “ ((Znth (((left * number_width ) + position ) - right_length ) flat 0) = (ConcatRightDigit (rows) (lens) (left) (right) (position))) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (((@Zlength Z) (lens)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ (FlatRows flat rows count number_width ) ”
  &&  “ (ConcatCompareLoopState rows lens left right left_length right_length position ) ”
  &&  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
) \/
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (left: Z) (right: Z) (left_length: Z) (right_length: Z) (total_length: Z) (position: Z) (left_then_right: Z)  (PreH1 : (0 <= (position - right_length ))) (PreH2 : ((position - right_length ) < number_width)) (PreH3 : (0 <= (((left * number_width ) + position ) - right_length ))) (PreH4 : ((((left * number_width ) + position ) - right_length ) < (count * number_width ))) (PreH5 : (left_then_right <= INT_MAX)) (PreH6 : (total_length <= INT_MAX)) (PreH7 : (left_length <= INT_MAX)) (PreH8 : (right <= INT_MAX)) (PreH9 : (left_then_right >= INT_MIN)) (PreH10 : (total_length >= INT_MIN)) (PreH11 : (left_length >= INT_MIN)) (PreH12 : (right >= INT_MIN)) (PreH13 : (position >= right_length)) (PreH14 : (1 <= count)) (PreH15 : (count <= 20)) (PreH16 : (1 <= number_width)) (PreH17 : (number_width <= 10)) (PreH18 : (0 <= left)) (PreH19 : (left < count)) (PreH20 : (0 <= right)) (PreH21 : (right < count)) (PreH22 : (1 <= left_length)) (PreH23 : (left_length <= number_width)) (PreH24 : (1 <= right_length)) (PreH25 : (right_length <= number_width)) (PreH26 : (total_length = (left_length + right_length ))) (PreH27 : (0 <= position)) (PreH28 : (position < total_length)) (PreH29 : (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))) (PreH30 : (((@Zlength (@list Z)) (rows)) = count)) (PreH31 : (((@Zlength Z) (lens)) = count)) (PreH32 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH33 : ((@Forall Z) (Z.le (1)) lens )) (PreH34 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH35 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH36 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH37 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH38 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH39 : (FlatRows flat rows count number_width )) (PreH40 : (ConcatCompareLoopState rows lens left right left_length right_length position )),
  TT && emp 
|--
  “ ((Znth (((left * number_width ) + position ) - right_length ) flat 0) = (ConcatRightDigit (rows) (lens) (left) (right) (position))) ”
  &&  emp
).

Definition compare_concatenated_order_entail_wit_7_2_split_goal_1 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (left: Z) (right: Z) (left_length: Z) (right_length: Z) (total_length: Z) (position: Z) (left_then_right: Z)  (PreH1 : (0 <= (position - right_length ))) (PreH2 : ((position - right_length ) < number_width)) (PreH3 : (0 <= (((left * number_width ) + position ) - right_length ))) (PreH4 : ((((left * number_width ) + position ) - right_length ) < (count * number_width ))) (PreH5 : (left_then_right <= INT_MAX)) (PreH6 : (total_length <= INT_MAX)) (PreH7 : (left_length <= INT_MAX)) (PreH8 : (right <= INT_MAX)) (PreH9 : (left_then_right >= INT_MIN)) (PreH10 : (total_length >= INT_MIN)) (PreH11 : (left_length >= INT_MIN)) (PreH12 : (right >= INT_MIN)) (PreH13 : (position >= right_length)) (PreH14 : (1 <= count)) (PreH15 : (count <= 20)) (PreH16 : (1 <= number_width)) (PreH17 : (number_width <= 10)) (PreH18 : (0 <= left)) (PreH19 : (left < count)) (PreH20 : (0 <= right)) (PreH21 : (right < count)) (PreH22 : (1 <= left_length)) (PreH23 : (left_length <= number_width)) (PreH24 : (1 <= right_length)) (PreH25 : (right_length <= number_width)) (PreH26 : (total_length = (left_length + right_length ))) (PreH27 : (0 <= position)) (PreH28 : (position < total_length)) (PreH29 : (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))) (PreH30 : (((@Zlength (@list Z)) (rows)) = count)) (PreH31 : (((@Zlength Z) (lens)) = count)) (PreH32 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH33 : ((@Forall Z) (Z.le (1)) lens )) (PreH34 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH35 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH36 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH37 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH38 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH39 : (FlatRows flat rows count number_width )) (PreH40 : (ConcatCompareLoopState rows lens left right left_length right_length position )),
  ((Znth (((left * number_width ) + position ) - right_length ) flat 0) = (ConcatRightDigit (rows) (lens) (left) (right) (position)))
.

Definition compare_concatenated_order_entail_wit_8 :=
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (numbers: Z) (lengths: Z) (number_width: Z) (left: Z) (right: Z) (left_length: Z) (right_length: Z) (total_length: Z) (position: Z) (left_then_right: Z) (right_then_left: Z)  (PreH1 : (left_then_right >= right_then_left)) (PreH2 : (left_then_right <= right_then_left)) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (0 <= left)) (PreH8 : (left < count)) (PreH9 : (0 <= right)) (PreH10 : (right < count)) (PreH11 : (1 <= left_length)) (PreH12 : (left_length <= number_width)) (PreH13 : (1 <= right_length)) (PreH14 : (right_length <= number_width)) (PreH15 : (total_length = (left_length + right_length ))) (PreH16 : (0 <= position)) (PreH17 : (position < total_length)) (PreH18 : (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))) (PreH19 : (right_then_left = (ConcatRightDigit (rows) (lens) (left) (right) (position)))) (PreH20 : (((@Zlength (@list Z)) (rows)) = count)) (PreH21 : (((@Zlength Z) (lens)) = count)) (PreH22 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH23 : ((@Forall Z) (Z.le (1)) lens )) (PreH24 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH25 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH26 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH27 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH28 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH29 : (FlatRows flat rows count number_width )) (PreH30 : (ConcatCompareLoopState rows lens left right left_length right_length position )),
  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
|--
  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (0 <= left) ”
  &&  “ (left < count) ”
  &&  “ (0 <= right) ”
  &&  “ (right < count) ”
  &&  “ (1 <= left_length) ”
  &&  “ (left_length <= number_width) ”
  &&  “ (1 <= right_length) ”
  &&  “ (right_length <= number_width) ”
  &&  “ (total_length = (left_length + right_length )) ”
  &&  “ (0 <= (position + 1 )) ”
  &&  “ ((position + 1 ) <= total_length) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (((@Zlength Z) (lens)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ (FlatRows flat rows count number_width ) ”
  &&  “ (ConcatCompareLoopState rows lens left right left_length right_length (position + 1 ) ) ”
  &&  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
) \/
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (left: Z) (right: Z) (left_length: Z) (right_length: Z) (total_length: Z) (position: Z) (left_then_right: Z) (right_then_left: Z)  (PreH1 : (left_then_right >= right_then_left)) (PreH2 : (left_then_right <= right_then_left)) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (0 <= left)) (PreH8 : (left < count)) (PreH9 : (0 <= right)) (PreH10 : (right < count)) (PreH11 : (1 <= left_length)) (PreH12 : (left_length <= number_width)) (PreH13 : (1 <= right_length)) (PreH14 : (right_length <= number_width)) (PreH15 : (total_length = (left_length + right_length ))) (PreH16 : (0 <= position)) (PreH17 : (position < total_length)) (PreH18 : (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))) (PreH19 : (right_then_left = (ConcatRightDigit (rows) (lens) (left) (right) (position)))) (PreH20 : (((@Zlength (@list Z)) (rows)) = count)) (PreH21 : (((@Zlength Z) (lens)) = count)) (PreH22 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH23 : ((@Forall Z) (Z.le (1)) lens )) (PreH24 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH25 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH26 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH27 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH28 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH29 : (FlatRows flat rows count number_width )) (PreH30 : (ConcatCompareLoopState rows lens left right left_length right_length position )),
  TT && emp 
|--
  “ (ConcatCompareLoopState rows lens left right left_length right_length (position + 1 ) ) ”
  &&  emp
).

Definition compare_concatenated_order_entail_wit_8_split_goal_1 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (left: Z) (right: Z) (left_length: Z) (right_length: Z) (total_length: Z) (position: Z) (left_then_right: Z) (right_then_left: Z)  (PreH1 : (left_then_right >= right_then_left)) (PreH2 : (left_then_right <= right_then_left)) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (0 <= left)) (PreH8 : (left < count)) (PreH9 : (0 <= right)) (PreH10 : (right < count)) (PreH11 : (1 <= left_length)) (PreH12 : (left_length <= number_width)) (PreH13 : (1 <= right_length)) (PreH14 : (right_length <= number_width)) (PreH15 : (total_length = (left_length + right_length ))) (PreH16 : (0 <= position)) (PreH17 : (position < total_length)) (PreH18 : (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))) (PreH19 : (right_then_left = (ConcatRightDigit (rows) (lens) (left) (right) (position)))) (PreH20 : (((@Zlength (@list Z)) (rows)) = count)) (PreH21 : (((@Zlength Z) (lens)) = count)) (PreH22 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH23 : ((@Forall Z) (Z.le (1)) lens )) (PreH24 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH25 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH26 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH27 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH28 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH29 : (FlatRows flat rows count number_width )) (PreH30 : (ConcatCompareLoopState rows lens left right left_length right_length position )),
  (ConcatCompareLoopState rows lens left right left_length right_length (position + 1 ) )
.

Definition compare_concatenated_order_return_wit_1 :=
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (numbers: Z) (lengths: Z) (number_width: Z) (left: Z) (right: Z) (left_length: Z) (right_length: Z) (total_length: Z) (position: Z)  (PreH1 : (position >= total_length)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (0 <= left)) (PreH7 : (left < count)) (PreH8 : (0 <= right)) (PreH9 : (right < count)) (PreH10 : (1 <= left_length)) (PreH11 : (left_length <= number_width)) (PreH12 : (1 <= right_length)) (PreH13 : (right_length <= number_width)) (PreH14 : (total_length = (left_length + right_length ))) (PreH15 : (0 <= position)) (PreH16 : (position <= total_length)) (PreH17 : (((@Zlength (@list Z)) (rows)) = count)) (PreH18 : (((@Zlength Z) (lens)) = count)) (PreH19 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH20 : ((@Forall Z) (Z.le (1)) lens )) (PreH21 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH22 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH23 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH24 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH25 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH26 : (FlatRows flat rows count number_width )) (PreH27 : (ConcatCompareLoopState rows lens left right left_length right_length position )),
  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
|--
  “ (ConcatCompareSignOutcome rows lens left right 0 ) ”
  &&  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
) \/
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (left: Z) (right: Z) (left_length: Z) (right_length: Z) (total_length: Z) (position: Z)  (PreH1 : (position >= total_length)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (0 <= left)) (PreH7 : (left < count)) (PreH8 : (0 <= right)) (PreH9 : (right < count)) (PreH10 : (1 <= left_length)) (PreH11 : (left_length <= number_width)) (PreH12 : (1 <= right_length)) (PreH13 : (right_length <= number_width)) (PreH14 : (total_length = (left_length + right_length ))) (PreH15 : (0 <= position)) (PreH16 : (position <= total_length)) (PreH17 : (((@Zlength (@list Z)) (rows)) = count)) (PreH18 : (((@Zlength Z) (lens)) = count)) (PreH19 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH20 : ((@Forall Z) (Z.le (1)) lens )) (PreH21 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH22 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH23 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH24 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH25 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH26 : (FlatRows flat rows count number_width )) (PreH27 : (ConcatCompareLoopState rows lens left right left_length right_length position )),
  TT && emp 
|--
  “ (ConcatCompareSignOutcome rows lens left right 0 ) ”
  &&  emp
).

Definition compare_concatenated_order_return_wit_1_split_goal_1 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (left: Z) (right: Z) (left_length: Z) (right_length: Z) (total_length: Z) (position: Z)  (PreH1 : (position >= total_length)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (0 <= left)) (PreH7 : (left < count)) (PreH8 : (0 <= right)) (PreH9 : (right < count)) (PreH10 : (1 <= left_length)) (PreH11 : (left_length <= number_width)) (PreH12 : (1 <= right_length)) (PreH13 : (right_length <= number_width)) (PreH14 : (total_length = (left_length + right_length ))) (PreH15 : (0 <= position)) (PreH16 : (position <= total_length)) (PreH17 : (((@Zlength (@list Z)) (rows)) = count)) (PreH18 : (((@Zlength Z) (lens)) = count)) (PreH19 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH20 : ((@Forall Z) (Z.le (1)) lens )) (PreH21 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH22 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH23 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH24 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH25 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH26 : (FlatRows flat rows count number_width )) (PreH27 : (ConcatCompareLoopState rows lens left right left_length right_length position )),
  (ConcatCompareSignOutcome rows lens left right 0 )
.

Definition compare_concatenated_order_return_wit_2 :=
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (numbers: Z) (lengths: Z) (number_width: Z) (left: Z) (right: Z) (left_length: Z) (right_length: Z) (total_length: Z) (position: Z) (left_then_right: Z) (right_then_left: Z)  (PreH1 : (left_then_right < right_then_left)) (PreH2 : (left_then_right <= right_then_left)) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (0 <= left)) (PreH8 : (left < count)) (PreH9 : (0 <= right)) (PreH10 : (right < count)) (PreH11 : (1 <= left_length)) (PreH12 : (left_length <= number_width)) (PreH13 : (1 <= right_length)) (PreH14 : (right_length <= number_width)) (PreH15 : (total_length = (left_length + right_length ))) (PreH16 : (0 <= position)) (PreH17 : (position < total_length)) (PreH18 : (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))) (PreH19 : (right_then_left = (ConcatRightDigit (rows) (lens) (left) (right) (position)))) (PreH20 : (((@Zlength (@list Z)) (rows)) = count)) (PreH21 : (((@Zlength Z) (lens)) = count)) (PreH22 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH23 : ((@Forall Z) (Z.le (1)) lens )) (PreH24 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH25 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH26 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH27 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH28 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH29 : (FlatRows flat rows count number_width )) (PreH30 : (ConcatCompareLoopState rows lens left right left_length right_length position )),
  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
|--
  “ (ConcatCompareSignOutcome rows lens left right (-1) ) ”
  &&  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
) \/
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (left: Z) (right: Z) (left_length: Z) (right_length: Z) (total_length: Z) (position: Z) (left_then_right: Z) (right_then_left: Z)  (PreH1 : (left_then_right < right_then_left)) (PreH2 : (left_then_right <= right_then_left)) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (0 <= left)) (PreH8 : (left < count)) (PreH9 : (0 <= right)) (PreH10 : (right < count)) (PreH11 : (1 <= left_length)) (PreH12 : (left_length <= number_width)) (PreH13 : (1 <= right_length)) (PreH14 : (right_length <= number_width)) (PreH15 : (total_length = (left_length + right_length ))) (PreH16 : (0 <= position)) (PreH17 : (position < total_length)) (PreH18 : (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))) (PreH19 : (right_then_left = (ConcatRightDigit (rows) (lens) (left) (right) (position)))) (PreH20 : (((@Zlength (@list Z)) (rows)) = count)) (PreH21 : (((@Zlength Z) (lens)) = count)) (PreH22 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH23 : ((@Forall Z) (Z.le (1)) lens )) (PreH24 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH25 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH26 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH27 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH28 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH29 : (FlatRows flat rows count number_width )) (PreH30 : (ConcatCompareLoopState rows lens left right left_length right_length position )),
  TT && emp 
|--
  “ (ConcatCompareSignOutcome rows lens left right (-1) ) ”
  &&  emp
).

Definition compare_concatenated_order_return_wit_2_split_goal_1 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (left: Z) (right: Z) (left_length: Z) (right_length: Z) (total_length: Z) (position: Z) (left_then_right: Z) (right_then_left: Z)  (PreH1 : (left_then_right < right_then_left)) (PreH2 : (left_then_right <= right_then_left)) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (0 <= left)) (PreH8 : (left < count)) (PreH9 : (0 <= right)) (PreH10 : (right < count)) (PreH11 : (1 <= left_length)) (PreH12 : (left_length <= number_width)) (PreH13 : (1 <= right_length)) (PreH14 : (right_length <= number_width)) (PreH15 : (total_length = (left_length + right_length ))) (PreH16 : (0 <= position)) (PreH17 : (position < total_length)) (PreH18 : (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))) (PreH19 : (right_then_left = (ConcatRightDigit (rows) (lens) (left) (right) (position)))) (PreH20 : (((@Zlength (@list Z)) (rows)) = count)) (PreH21 : (((@Zlength Z) (lens)) = count)) (PreH22 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH23 : ((@Forall Z) (Z.le (1)) lens )) (PreH24 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH25 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH26 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH27 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH28 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH29 : (FlatRows flat rows count number_width )) (PreH30 : (ConcatCompareLoopState rows lens left right left_length right_length position )),
  (ConcatCompareSignOutcome rows lens left right (-1) )
.

Definition compare_concatenated_order_return_wit_3 :=
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (numbers: Z) (lengths: Z) (number_width: Z) (left: Z) (right: Z) (left_length: Z) (right_length: Z) (total_length: Z) (position: Z) (left_then_right: Z) (right_then_left: Z)  (PreH1 : (left_then_right > right_then_left)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (0 <= left)) (PreH7 : (left < count)) (PreH8 : (0 <= right)) (PreH9 : (right < count)) (PreH10 : (1 <= left_length)) (PreH11 : (left_length <= number_width)) (PreH12 : (1 <= right_length)) (PreH13 : (right_length <= number_width)) (PreH14 : (total_length = (left_length + right_length ))) (PreH15 : (0 <= position)) (PreH16 : (position < total_length)) (PreH17 : (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))) (PreH18 : (right_then_left = (ConcatRightDigit (rows) (lens) (left) (right) (position)))) (PreH19 : (((@Zlength (@list Z)) (rows)) = count)) (PreH20 : (((@Zlength Z) (lens)) = count)) (PreH21 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH22 : ((@Forall Z) (Z.le (1)) lens )) (PreH23 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH24 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH25 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH26 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH27 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH28 : (FlatRows flat rows count number_width )) (PreH29 : (ConcatCompareLoopState rows lens left right left_length right_length position )),
  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
|--
  “ (ConcatCompareSignOutcome rows lens left right 1 ) ”
  &&  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
) \/
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (left: Z) (right: Z) (left_length: Z) (right_length: Z) (total_length: Z) (position: Z) (left_then_right: Z) (right_then_left: Z)  (PreH1 : (left_then_right > right_then_left)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (0 <= left)) (PreH7 : (left < count)) (PreH8 : (0 <= right)) (PreH9 : (right < count)) (PreH10 : (1 <= left_length)) (PreH11 : (left_length <= number_width)) (PreH12 : (1 <= right_length)) (PreH13 : (right_length <= number_width)) (PreH14 : (total_length = (left_length + right_length ))) (PreH15 : (0 <= position)) (PreH16 : (position < total_length)) (PreH17 : (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))) (PreH18 : (right_then_left = (ConcatRightDigit (rows) (lens) (left) (right) (position)))) (PreH19 : (((@Zlength (@list Z)) (rows)) = count)) (PreH20 : (((@Zlength Z) (lens)) = count)) (PreH21 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH22 : ((@Forall Z) (Z.le (1)) lens )) (PreH23 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH24 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH25 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH26 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH27 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH28 : (FlatRows flat rows count number_width )) (PreH29 : (ConcatCompareLoopState rows lens left right left_length right_length position )),
  TT && emp 
|--
  “ (ConcatCompareSignOutcome rows lens left right 1 ) ”
  &&  emp
).

Definition compare_concatenated_order_return_wit_3_split_goal_1 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (left: Z) (right: Z) (left_length: Z) (right_length: Z) (total_length: Z) (position: Z) (left_then_right: Z) (right_then_left: Z)  (PreH1 : (left_then_right > right_then_left)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (0 <= left)) (PreH7 : (left < count)) (PreH8 : (0 <= right)) (PreH9 : (right < count)) (PreH10 : (1 <= left_length)) (PreH11 : (left_length <= number_width)) (PreH12 : (1 <= right_length)) (PreH13 : (right_length <= number_width)) (PreH14 : (total_length = (left_length + right_length ))) (PreH15 : (0 <= position)) (PreH16 : (position < total_length)) (PreH17 : (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))) (PreH18 : (right_then_left = (ConcatRightDigit (rows) (lens) (left) (right) (position)))) (PreH19 : (((@Zlength (@list Z)) (rows)) = count)) (PreH20 : (((@Zlength Z) (lens)) = count)) (PreH21 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH22 : ((@Forall Z) (Z.le (1)) lens )) (PreH23 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH24 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH25 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH26 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH27 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH28 : (FlatRows flat rows count number_width )) (PreH29 : (ConcatCompareLoopState rows lens left right left_length right_length position )),
  (ConcatCompareSignOutcome rows lens left right 1 )
.

Definition compare_concatenated_order_partial_solve_wit_1 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (numbers: Z) (lengths: Z) (number_width: Z) (left: Z) (right: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : (0 <= left)) (PreH6 : (left < count)) (PreH7 : (0 <= right)) (PreH8 : (right < count)) (PreH9 : (((@Zlength (@list Z)) (rows)) = count)) (PreH10 : (((@Zlength Z) (lens)) = count)) (PreH11 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH12 : ((@Forall Z) (Z.le (1)) lens )) (PreH13 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH14 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH15 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH16 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH17 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH18 : (FlatRows flat rows count number_width )),
  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
|--
  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (0 <= left) ”
  &&  “ (left < count) ”
  &&  “ (0 <= right) ”
  &&  “ (right < count) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (((@Zlength Z) (lens)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ (FlatRows flat rows count number_width ) ”
  &&  (((lengths + (left * sizeof(INT)))) # Int  |-> (Znth left lens 0))
  **  (IntArray.missing_i lengths left 0 count lens )
  **  (IntArray.full numbers (count * number_width ) flat )
.

Definition compare_concatenated_order_partial_solve_wit_2 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (numbers: Z) (lengths: Z) (number_width: Z) (left: Z) (right: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : (0 <= left)) (PreH6 : (left < count)) (PreH7 : (0 <= right)) (PreH8 : (right < count)) (PreH9 : (((@Zlength (@list Z)) (rows)) = count)) (PreH10 : (((@Zlength Z) (lens)) = count)) (PreH11 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH12 : ((@Forall Z) (Z.le (1)) lens )) (PreH13 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH14 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH15 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH16 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH17 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH18 : (FlatRows flat rows count number_width )),
  (IntArray.full lengths count lens )
  **  (IntArray.full numbers (count * number_width ) flat )
|--
  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (0 <= left) ”
  &&  “ (left < count) ”
  &&  “ (0 <= right) ”
  &&  “ (right < count) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (((@Zlength Z) (lens)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ (FlatRows flat rows count number_width ) ”
  &&  (((lengths + (right * sizeof(INT)))) # Int  |-> (Znth right lens 0))
  **  (IntArray.missing_i lengths right 0 count lens )
  **  (IntArray.full numbers (count * number_width ) flat )
.

Definition compare_concatenated_order_partial_solve_wit_3 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (numbers: Z) (lengths: Z) (number_width: Z) (left: Z) (right: Z) (left_length: Z) (right_length: Z) (total_length: Z) (position: Z)  (PreH1 : (0 <= position)) (PreH2 : (position < number_width)) (PreH3 : (0 <= ((left * number_width ) + position ))) (PreH4 : (((left * number_width ) + position ) < (count * number_width ))) (PreH5 : (total_length <= INT_MAX)) (PreH6 : (right_length <= INT_MAX)) (PreH7 : (left_length <= INT_MAX)) (PreH8 : (right <= INT_MAX)) (PreH9 : (total_length >= INT_MIN)) (PreH10 : (right_length >= INT_MIN)) (PreH11 : (left_length >= INT_MIN)) (PreH12 : (right >= INT_MIN)) (PreH13 : (position < left_length)) (PreH14 : (position < total_length)) (PreH15 : (1 <= count)) (PreH16 : (count <= 20)) (PreH17 : (1 <= number_width)) (PreH18 : (number_width <= 10)) (PreH19 : (0 <= left)) (PreH20 : (left < count)) (PreH21 : (0 <= right)) (PreH22 : (right < count)) (PreH23 : (1 <= left_length)) (PreH24 : (left_length <= number_width)) (PreH25 : (1 <= right_length)) (PreH26 : (right_length <= number_width)) (PreH27 : (total_length = (left_length + right_length ))) (PreH28 : (0 <= position)) (PreH29 : (position <= total_length)) (PreH30 : (((@Zlength (@list Z)) (rows)) = count)) (PreH31 : (((@Zlength Z) (lens)) = count)) (PreH32 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH33 : ((@Forall Z) (Z.le (1)) lens )) (PreH34 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH35 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH36 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH37 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH38 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH39 : (FlatRows flat rows count number_width )) (PreH40 : (ConcatCompareLoopState rows lens left right left_length right_length position )),
  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
|--
  “ (0 <= position) ”
  &&  “ (position < number_width) ”
  &&  “ (0 <= ((left * number_width ) + position )) ”
  &&  “ (((left * number_width ) + position ) < (count * number_width )) ”
  &&  “ (total_length <= INT_MAX) ”
  &&  “ (right_length <= INT_MAX) ”
  &&  “ (left_length <= INT_MAX) ”
  &&  “ (right <= INT_MAX) ”
  &&  “ (total_length >= INT_MIN) ”
  &&  “ (right_length >= INT_MIN) ”
  &&  “ (left_length >= INT_MIN) ”
  &&  “ (right >= INT_MIN) ”
  &&  “ (position < left_length) ”
  &&  “ (position < total_length) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (0 <= left) ”
  &&  “ (left < count) ”
  &&  “ (0 <= right) ”
  &&  “ (right < count) ”
  &&  “ (1 <= left_length) ”
  &&  “ (left_length <= number_width) ”
  &&  “ (1 <= right_length) ”
  &&  “ (right_length <= number_width) ”
  &&  “ (total_length = (left_length + right_length )) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= total_length) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (((@Zlength Z) (lens)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ (FlatRows flat rows count number_width ) ”
  &&  “ (ConcatCompareLoopState rows lens left right left_length right_length position ) ”
  &&  (((numbers + (((left * number_width ) + position ) * sizeof(INT)))) # Int  |-> (Znth ((left * number_width ) + position ) flat 0))
  **  (IntArray.missing_i numbers ((left * number_width ) + position ) 0 (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
.

Definition compare_concatenated_order_partial_solve_wit_4 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (numbers: Z) (lengths: Z) (number_width: Z) (left: Z) (right: Z) (left_length: Z) (right_length: Z) (total_length: Z) (position: Z)  (PreH1 : (0 <= (position - left_length ))) (PreH2 : ((position - left_length ) < number_width)) (PreH3 : (0 <= (((right * number_width ) + position ) - left_length ))) (PreH4 : ((((right * number_width ) + position ) - left_length ) < (count * number_width ))) (PreH5 : (total_length <= INT_MAX)) (PreH6 : (right_length <= INT_MAX)) (PreH7 : (left <= INT_MAX)) (PreH8 : (total_length >= INT_MIN)) (PreH9 : (right_length >= INT_MIN)) (PreH10 : (left >= INT_MIN)) (PreH11 : (position >= left_length)) (PreH12 : (position < total_length)) (PreH13 : (1 <= count)) (PreH14 : (count <= 20)) (PreH15 : (1 <= number_width)) (PreH16 : (number_width <= 10)) (PreH17 : (0 <= left)) (PreH18 : (left < count)) (PreH19 : (0 <= right)) (PreH20 : (right < count)) (PreH21 : (1 <= left_length)) (PreH22 : (left_length <= number_width)) (PreH23 : (1 <= right_length)) (PreH24 : (right_length <= number_width)) (PreH25 : (total_length = (left_length + right_length ))) (PreH26 : (0 <= position)) (PreH27 : (position <= total_length)) (PreH28 : (((@Zlength (@list Z)) (rows)) = count)) (PreH29 : (((@Zlength Z) (lens)) = count)) (PreH30 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH31 : ((@Forall Z) (Z.le (1)) lens )) (PreH32 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH33 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH34 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH35 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH36 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH37 : (FlatRows flat rows count number_width )) (PreH38 : (ConcatCompareLoopState rows lens left right left_length right_length position )),
  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
|--
  “ (0 <= (position - left_length )) ”
  &&  “ ((position - left_length ) < number_width) ”
  &&  “ (0 <= (((right * number_width ) + position ) - left_length )) ”
  &&  “ ((((right * number_width ) + position ) - left_length ) < (count * number_width )) ”
  &&  “ (total_length <= INT_MAX) ”
  &&  “ (right_length <= INT_MAX) ”
  &&  “ (left <= INT_MAX) ”
  &&  “ (total_length >= INT_MIN) ”
  &&  “ (right_length >= INT_MIN) ”
  &&  “ (left >= INT_MIN) ”
  &&  “ (position >= left_length) ”
  &&  “ (position < total_length) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (0 <= left) ”
  &&  “ (left < count) ”
  &&  “ (0 <= right) ”
  &&  “ (right < count) ”
  &&  “ (1 <= left_length) ”
  &&  “ (left_length <= number_width) ”
  &&  “ (1 <= right_length) ”
  &&  “ (right_length <= number_width) ”
  &&  “ (total_length = (left_length + right_length )) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= total_length) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (((@Zlength Z) (lens)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ (FlatRows flat rows count number_width ) ”
  &&  “ (ConcatCompareLoopState rows lens left right left_length right_length position ) ”
  &&  (((numbers + ((((right * number_width ) + position ) - left_length ) * sizeof(INT)))) # Int  |-> (Znth (((right * number_width ) + position ) - left_length ) flat 0))
  **  (IntArray.missing_i numbers (((right * number_width ) + position ) - left_length ) 0 (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
.

Definition compare_concatenated_order_partial_solve_wit_5 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (numbers: Z) (lengths: Z) (number_width: Z) (left: Z) (right: Z) (left_length: Z) (right_length: Z) (total_length: Z) (position: Z) (left_then_right: Z)  (PreH1 : (0 <= position)) (PreH2 : (position < number_width)) (PreH3 : (0 <= ((right * number_width ) + position ))) (PreH4 : (((right * number_width ) + position ) < (count * number_width ))) (PreH5 : (left_then_right <= INT_MAX)) (PreH6 : (total_length <= INT_MAX)) (PreH7 : (right_length <= INT_MAX)) (PreH8 : (left_length <= INT_MAX)) (PreH9 : (left <= INT_MAX)) (PreH10 : (left_then_right >= INT_MIN)) (PreH11 : (total_length >= INT_MIN)) (PreH12 : (right_length >= INT_MIN)) (PreH13 : (left_length >= INT_MIN)) (PreH14 : (left >= INT_MIN)) (PreH15 : (position < right_length)) (PreH16 : (1 <= count)) (PreH17 : (count <= 20)) (PreH18 : (1 <= number_width)) (PreH19 : (number_width <= 10)) (PreH20 : (0 <= left)) (PreH21 : (left < count)) (PreH22 : (0 <= right)) (PreH23 : (right < count)) (PreH24 : (1 <= left_length)) (PreH25 : (left_length <= number_width)) (PreH26 : (1 <= right_length)) (PreH27 : (right_length <= number_width)) (PreH28 : (total_length = (left_length + right_length ))) (PreH29 : (0 <= position)) (PreH30 : (position < total_length)) (PreH31 : (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))) (PreH32 : (((@Zlength (@list Z)) (rows)) = count)) (PreH33 : (((@Zlength Z) (lens)) = count)) (PreH34 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH35 : ((@Forall Z) (Z.le (1)) lens )) (PreH36 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH37 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH38 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH39 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH40 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH41 : (FlatRows flat rows count number_width )) (PreH42 : (ConcatCompareLoopState rows lens left right left_length right_length position )),
  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
|--
  “ (0 <= position) ”
  &&  “ (position < number_width) ”
  &&  “ (0 <= ((right * number_width ) + position )) ”
  &&  “ (((right * number_width ) + position ) < (count * number_width )) ”
  &&  “ (left_then_right <= INT_MAX) ”
  &&  “ (total_length <= INT_MAX) ”
  &&  “ (right_length <= INT_MAX) ”
  &&  “ (left_length <= INT_MAX) ”
  &&  “ (left <= INT_MAX) ”
  &&  “ (left_then_right >= INT_MIN) ”
  &&  “ (total_length >= INT_MIN) ”
  &&  “ (right_length >= INT_MIN) ”
  &&  “ (left_length >= INT_MIN) ”
  &&  “ (left >= INT_MIN) ”
  &&  “ (position < right_length) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (0 <= left) ”
  &&  “ (left < count) ”
  &&  “ (0 <= right) ”
  &&  “ (right < count) ”
  &&  “ (1 <= left_length) ”
  &&  “ (left_length <= number_width) ”
  &&  “ (1 <= right_length) ”
  &&  “ (right_length <= number_width) ”
  &&  “ (total_length = (left_length + right_length )) ”
  &&  “ (0 <= position) ”
  &&  “ (position < total_length) ”
  &&  “ (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position))) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (((@Zlength Z) (lens)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ (FlatRows flat rows count number_width ) ”
  &&  “ (ConcatCompareLoopState rows lens left right left_length right_length position ) ”
  &&  (((numbers + (((right * number_width ) + position ) * sizeof(INT)))) # Int  |-> (Znth ((right * number_width ) + position ) flat 0))
  **  (IntArray.missing_i numbers ((right * number_width ) + position ) 0 (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
.

Definition compare_concatenated_order_partial_solve_wit_6 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (numbers: Z) (lengths: Z) (number_width: Z) (left: Z) (right: Z) (left_length: Z) (right_length: Z) (total_length: Z) (position: Z) (left_then_right: Z)  (PreH1 : (0 <= (position - right_length ))) (PreH2 : ((position - right_length ) < number_width)) (PreH3 : (0 <= (((left * number_width ) + position ) - right_length ))) (PreH4 : ((((left * number_width ) + position ) - right_length ) < (count * number_width ))) (PreH5 : (left_then_right <= INT_MAX)) (PreH6 : (total_length <= INT_MAX)) (PreH7 : (left_length <= INT_MAX)) (PreH8 : (right <= INT_MAX)) (PreH9 : (left_then_right >= INT_MIN)) (PreH10 : (total_length >= INT_MIN)) (PreH11 : (left_length >= INT_MIN)) (PreH12 : (right >= INT_MIN)) (PreH13 : (position >= right_length)) (PreH14 : (1 <= count)) (PreH15 : (count <= 20)) (PreH16 : (1 <= number_width)) (PreH17 : (number_width <= 10)) (PreH18 : (0 <= left)) (PreH19 : (left < count)) (PreH20 : (0 <= right)) (PreH21 : (right < count)) (PreH22 : (1 <= left_length)) (PreH23 : (left_length <= number_width)) (PreH24 : (1 <= right_length)) (PreH25 : (right_length <= number_width)) (PreH26 : (total_length = (left_length + right_length ))) (PreH27 : (0 <= position)) (PreH28 : (position < total_length)) (PreH29 : (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))) (PreH30 : (((@Zlength (@list Z)) (rows)) = count)) (PreH31 : (((@Zlength Z) (lens)) = count)) (PreH32 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH33 : ((@Forall Z) (Z.le (1)) lens )) (PreH34 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH35 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH36 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH37 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH38 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH39 : (FlatRows flat rows count number_width )) (PreH40 : (ConcatCompareLoopState rows lens left right left_length right_length position )),
  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
|--
  “ (0 <= (position - right_length )) ”
  &&  “ ((position - right_length ) < number_width) ”
  &&  “ (0 <= (((left * number_width ) + position ) - right_length )) ”
  &&  “ ((((left * number_width ) + position ) - right_length ) < (count * number_width )) ”
  &&  “ (left_then_right <= INT_MAX) ”
  &&  “ (total_length <= INT_MAX) ”
  &&  “ (left_length <= INT_MAX) ”
  &&  “ (right <= INT_MAX) ”
  &&  “ (left_then_right >= INT_MIN) ”
  &&  “ (total_length >= INT_MIN) ”
  &&  “ (left_length >= INT_MIN) ”
  &&  “ (right >= INT_MIN) ”
  &&  “ (position >= right_length) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (0 <= left) ”
  &&  “ (left < count) ”
  &&  “ (0 <= right) ”
  &&  “ (right < count) ”
  &&  “ (1 <= left_length) ”
  &&  “ (left_length <= number_width) ”
  &&  “ (1 <= right_length) ”
  &&  “ (right_length <= number_width) ”
  &&  “ (total_length = (left_length + right_length )) ”
  &&  “ (0 <= position) ”
  &&  “ (position < total_length) ”
  &&  “ (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position))) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (((@Zlength Z) (lens)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ (FlatRows flat rows count number_width ) ”
  &&  “ (ConcatCompareLoopState rows lens left right left_length right_length position ) ”
  &&  (((numbers + ((((left * number_width ) + position ) - right_length ) * sizeof(INT)))) # Int  |-> (Znth (((left * number_width ) + position ) - right_length ) flat 0))
  **  (IntArray.missing_i numbers (((left * number_width ) + position ) - right_length ) 0 (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
.

(*----- Function concatenating_numbers_dp -----*)

Definition concatenating_numbers_dp_safety_wit_1 :=
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : (2 <= (Z.shiftl (1) (count)))) (PreH6 : ((Z.shiftl (1) (count)) <= 1048576)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (((@Zlength (@list Z)) (rows)) = count)) (PreH10 : (((@Zlength Z) (lens)) = count)) (PreH11 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH12 : ((@Forall Z) (Z.le (1)) lens )) (PreH13 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH14 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH15 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH16 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH17 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH18 : (flat = ((@concat Z) (rows)))) (PreH19 : ((@Forall Z) (Z.ge (1000000000)) (DecimalRowValues (rows) (lens)) )),
  ((( &( "state_count" ) )) # Int  |->_)
  **  (IntArray.undef_full ( &( "best_first" ) ) 1048576 )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  (IntArray2.full numbers count number_width rows )
  **  (IntArray.full lengths count lens )
  **  (IntArray.undef_full result (sum (lens)) )
|--
  “ ((Z.shiftl 1 count) <= ((2^31) - 1 )) ”
  &&  “ ((-(2^31)) <= (Z.shiftl 1 count)) ”
  &&  “ (0 <= 1) ”
  &&  “ (count <= 31) ”
  &&  “ (0 <= count) ”
) \/
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : (2 <= (Z.shiftl (1) (count)))) (PreH6 : ((Z.shiftl (1) (count)) <= 1048576)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (((@Zlength (@list Z)) (rows)) = count)) (PreH10 : (((@Zlength Z) (lens)) = count)) (PreH11 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH12 : ((@Forall Z) (Z.le (1)) lens )) (PreH13 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH14 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH15 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH16 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH17 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH18 : (flat = ((@concat Z) (rows)))) (PreH19 : ((@Forall Z) (Z.ge (1000000000)) (DecimalRowValues (rows) (lens)) )),
  ((( &( "state_count" ) )) # Int  |->_)
  **  (IntArray.undef_full ( &( "best_first" ) ) 1048576 )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  (IntArray2.full numbers count number_width rows )
  **  (IntArray.full lengths count lens )
  **  (IntArray.undef_full result (sum (lens)) )
|--
  “ ((Z.shiftl 1 count) <= ((2^31) - 1 )) ”
  &&  “ ((-(2^31)) <= (Z.shiftl 1 count)) ”
  &&  “ (0 <= 1) ”
  &&  “ (count <= 31) ”
  &&  “ (0 <= count) ”
).

Definition concatenating_numbers_dp_safety_wit_1_split_goal_1 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : (2 <= (Z.shiftl (1) (count)))) (PreH6 : ((Z.shiftl (1) (count)) <= 1048576)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (((@Zlength (@list Z)) (rows)) = count)) (PreH10 : (((@Zlength Z) (lens)) = count)) (PreH11 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH12 : ((@Forall Z) (Z.le (1)) lens )) (PreH13 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH14 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH15 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH16 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH17 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH18 : (flat = ((@concat Z) (rows)))) (PreH19 : ((@Forall Z) (Z.ge (1000000000)) (DecimalRowValues (rows) (lens)) )),
  ((( &( "state_count" ) )) # Int  |->_)
  **  (IntArray.undef_full ( &( "best_first" ) ) 1048576 )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  (IntArray2.full numbers count number_width rows )
  **  (IntArray.full lengths count lens )
  **  (IntArray.undef_full result (sum (lens)) )
|--
  “ ((Z.shiftl 1 count) <= ((2^31) - 1 )) ”
.

Definition concatenating_numbers_dp_safety_wit_1_split_goal_2 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : (2 <= (Z.shiftl (1) (count)))) (PreH6 : ((Z.shiftl (1) (count)) <= 1048576)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (((@Zlength (@list Z)) (rows)) = count)) (PreH10 : (((@Zlength Z) (lens)) = count)) (PreH11 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH12 : ((@Forall Z) (Z.le (1)) lens )) (PreH13 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH14 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH15 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH16 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH17 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH18 : (flat = ((@concat Z) (rows)))) (PreH19 : ((@Forall Z) (Z.ge (1000000000)) (DecimalRowValues (rows) (lens)) )),
  ((( &( "state_count" ) )) # Int  |->_)
  **  (IntArray.undef_full ( &( "best_first" ) ) 1048576 )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  (IntArray2.full numbers count number_width rows )
  **  (IntArray.full lengths count lens )
  **  (IntArray.undef_full result (sum (lens)) )
|--
  “ ((-(2^31)) <= (Z.shiftl 1 count)) ”
.

Definition concatenating_numbers_dp_safety_wit_1_split_goal_3 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : (2 <= (Z.shiftl (1) (count)))) (PreH6 : ((Z.shiftl (1) (count)) <= 1048576)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (((@Zlength (@list Z)) (rows)) = count)) (PreH10 : (((@Zlength Z) (lens)) = count)) (PreH11 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH12 : ((@Forall Z) (Z.le (1)) lens )) (PreH13 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH14 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH15 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH16 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH17 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH18 : (flat = ((@concat Z) (rows)))) (PreH19 : ((@Forall Z) (Z.ge (1000000000)) (DecimalRowValues (rows) (lens)) )),
  ((( &( "state_count" ) )) # Int  |->_)
  **  (IntArray.undef_full ( &( "best_first" ) ) 1048576 )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  (IntArray2.full numbers count number_width rows )
  **  (IntArray.full lengths count lens )
  **  (IntArray.undef_full result (sum (lens)) )
|--
  “ (0 <= 1) ”
.

Definition concatenating_numbers_dp_safety_wit_1_split_goal_4 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : (2 <= (Z.shiftl (1) (count)))) (PreH6 : ((Z.shiftl (1) (count)) <= 1048576)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (((@Zlength (@list Z)) (rows)) = count)) (PreH10 : (((@Zlength Z) (lens)) = count)) (PreH11 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH12 : ((@Forall Z) (Z.le (1)) lens )) (PreH13 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH14 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH15 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH16 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH17 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH18 : (flat = ((@concat Z) (rows)))) (PreH19 : ((@Forall Z) (Z.ge (1000000000)) (DecimalRowValues (rows) (lens)) )),
  ((( &( "state_count" ) )) # Int  |->_)
  **  (IntArray.undef_full ( &( "best_first" ) ) 1048576 )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  (IntArray2.full numbers count number_width rows )
  **  (IntArray.full lengths count lens )
  **  (IntArray.undef_full result (sum (lens)) )
|--
  “ (count <= 31) ”
.

Definition concatenating_numbers_dp_safety_wit_1_split_goal_5 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : (2 <= (Z.shiftl (1) (count)))) (PreH6 : ((Z.shiftl (1) (count)) <= 1048576)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (((@Zlength (@list Z)) (rows)) = count)) (PreH10 : (((@Zlength Z) (lens)) = count)) (PreH11 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH12 : ((@Forall Z) (Z.le (1)) lens )) (PreH13 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH14 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH15 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH16 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH17 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH18 : (flat = ((@concat Z) (rows)))) (PreH19 : ((@Forall Z) (Z.ge (1000000000)) (DecimalRowValues (rows) (lens)) )),
  ((( &( "state_count" ) )) # Int  |->_)
  **  (IntArray.undef_full ( &( "best_first" ) ) 1048576 )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  (IntArray2.full numbers count number_width rows )
  **  (IntArray.full lengths count lens )
  **  (IntArray.undef_full result (sum (lens)) )
|--
  “ (0 <= count) ”
.

Definition concatenating_numbers_dp_safety_wit_2 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : (2 <= (Z.shiftl (1) (count)))) (PreH6 : ((Z.shiftl (1) (count)) <= 1048576)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (((@Zlength (@list Z)) (rows)) = count)) (PreH10 : (((@Zlength Z) (lens)) = count)) (PreH11 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH12 : ((@Forall Z) (Z.le (1)) lens )) (PreH13 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH14 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH15 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH16 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH17 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH18 : (flat = ((@concat Z) (rows)))) (PreH19 : ((@Forall Z) (Z.ge (1000000000)) (DecimalRowValues (rows) (lens)) )),
  ((( &( "state_count" ) )) # Int  |->_)
  **  (IntArray.undef_full ( &( "best_first" ) ) 1048576 )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  (IntArray2.full numbers count number_width rows )
  **  (IntArray.full lengths count lens )
  **  (IntArray.undef_full result (sum (lens)) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition concatenating_numbers_dp_safety_wit_3 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : (2 <= (Z.shiftl (1) (count)))) (PreH6 : ((Z.shiftl (1) (count)) <= 1048576)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (((@Zlength (@list Z)) (rows)) = count)) (PreH10 : (((@Zlength Z) (lens)) = count)) (PreH11 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH12 : ((@Forall Z) (Z.le (1)) lens )) (PreH13 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH14 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH15 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH16 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH17 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH18 : (flat = ((@concat Z) (rows)))) (PreH19 : ((@Forall Z) (Z.ge (1000000000)) (DecimalRowValues (rows) (lens)) )),
  ((( &( "state_count" ) )) # Int  |-> (Z.shiftl 1 count))
  **  (IntArray.undef_full ( &( "best_first" ) ) 1048576 )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  (IntArray2.full numbers count number_width rows )
  **  (IntArray.full lengths count lens )
  **  (IntArray.undef_full result (sum (lens)) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition concatenating_numbers_dp_safety_wit_4 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : (2 <= (Z.shiftl (1) (count)))) (PreH6 : ((Z.shiftl (1) (count)) <= 1048576)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (((@Zlength (@list Z)) (rows)) = count)) (PreH10 : (((@Zlength Z) (lens)) = count)) (PreH11 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH12 : ((@Forall Z) (Z.le (1)) lens )) (PreH13 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH14 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH15 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH16 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH17 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH18 : (flat = ((@concat Z) (rows)))) (PreH19 : ((@Forall Z) (Z.ge (1000000000)) (DecimalRowValues (rows) (lens)) )),
  ((( &( "state_count" ) )) # Int  |-> (Z.shiftl 1 count))
  **  (IntArray.undef_full ( &( "best_first" ) ) 1048576 )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  (IntArray2.full numbers count number_width rows )
  **  (IntArray.full lengths count lens )
  **  (IntArray.undef_full result (sum (lens)) )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition concatenating_numbers_dp_safety_wit_5 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : (2 <= (Z.shiftl (1) (count)))) (PreH6 : ((Z.shiftl (1) (count)) <= 1048576)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (((@Zlength (@list Z)) (rows)) = count)) (PreH10 : (((@Zlength Z) (lens)) = count)) (PreH11 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH12 : ((@Forall Z) (Z.le (1)) lens )) (PreH13 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH14 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH15 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH16 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH17 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH18 : (flat = ((@concat Z) (rows)))) (PreH19 : ((@Forall Z) (Z.ge (1000000000)) (DecimalRowValues (rows) (lens)) )),
  ((( &( "state_count" ) )) # Int  |-> (Z.shiftl 1 count))
  **  (IntArray.undef_full ( &( "best_first" ) ) 1048576 )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  (IntArray2.full numbers count number_width rows )
  **  (IntArray.full lengths count lens )
  **  (IntArray.undef_full result (sum (lens)) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition concatenating_numbers_dp_safety_wit_6 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : (2 <= (Z.shiftl (1) (count)))) (PreH6 : ((Z.shiftl (1) (count)) <= 1048576)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (((@Zlength (@list Z)) (rows)) = count)) (PreH10 : (((@Zlength Z) (lens)) = count)) (PreH11 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH12 : ((@Forall Z) (Z.le (1)) lens )) (PreH13 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH14 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH15 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH16 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH17 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH18 : (flat = ((@concat Z) (rows)))) (PreH19 : ((@Forall Z) (Z.ge (1000000000)) (DecimalRowValues (rows) (lens)) )),
  ((( &( "mask" ) )) # Int  |->_)
  **  (((( &( "best_first" ) ) + (0 * sizeof(INT)))) # Int  |-> (-1))
  **  (IntArray.undef_seg ( &( "best_first" ) ) 1 1048576 )
  **  ((( &( "state_count" ) )) # Int  |-> (Z.shiftl 1 count))
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  (IntArray2.full numbers count number_width rows )
  **  (IntArray.full lengths count lens )
  **  (IntArray.undef_full result (sum (lens)) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition concatenating_numbers_dp_safety_wit_7 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (choices: (@list Z)) (state_count: Z) (mask: Z)  (PreH1 : (mask < state_count)) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask <= state_count)) (PreH11 : (((@Zlength (@list Z)) (rows)) = count)) (PreH12 : (((@Zlength Z) (lens)) = count)) (PreH13 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH14 : ((@Forall Z) (Z.le (1)) lens )) (PreH15 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH16 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH17 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH18 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH19 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH20 : (FlatRows flat rows count number_width )) (PreH21 : (((@Zlength Z) (choices)) = mask)) (PreH22 : (DPTablePrefix rows lens count mask choices )),
  ((( &( "bit" ) )) # Int  |->_)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "state_count" ) )) # Int  |-> state_count)
  **  ((( &( "mask" ) )) # Int  |-> mask)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.seg ( &( "best_first" ) ) 0 mask choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) mask state_count )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.undef_full result (sum (lens)) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition concatenating_numbers_dp_safety_wit_8 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (choices: (@list Z)) (state_count: Z) (mask: Z)  (PreH1 : (mask < state_count)) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask <= state_count)) (PreH11 : (((@Zlength (@list Z)) (rows)) = count)) (PreH12 : (((@Zlength Z) (lens)) = count)) (PreH13 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH14 : ((@Forall Z) (Z.le (1)) lens )) (PreH15 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH16 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH17 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH18 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH19 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH20 : (FlatRows flat rows count number_width )) (PreH21 : (((@Zlength Z) (choices)) = mask)) (PreH22 : (DPTablePrefix rows lens count mask choices )),
  ((( &( "bit_value" ) )) # Int  |->_)
  **  ((( &( "bit" ) )) # Int  |-> 0)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "state_count" ) )) # Int  |-> state_count)
  **  ((( &( "mask" ) )) # Int  |-> mask)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.seg ( &( "best_first" ) ) 0 mask choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) mask state_count )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.undef_full result (sum (lens)) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition concatenating_numbers_dp_safety_wit_9 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (choices: (@list Z)) (state_count: Z) (mask: Z) (bit: Z) (bit_value: Z)  (PreH1 : (state_count = (Z.shiftl (1) (count)))) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (1 <= (sum (lens)))) (PreH7 : ((sum (lens)) <= 200)) (PreH8 : (1 <= mask)) (PreH9 : (mask < state_count)) (PreH10 : (0 <= bit)) (PreH11 : (bit <= count)) (PreH12 : (1 <= bit_value)) (PreH13 : (bit_value <= state_count)) (PreH14 : (((@Zlength (@list Z)) (rows)) = count)) (PreH15 : (((@Zlength Z) (lens)) = count)) (PreH16 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH17 : ((@Forall Z) (Z.le (1)) lens )) (PreH18 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH19 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH20 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH21 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH22 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH23 : (FlatRows flat rows count number_width )) (PreH24 : (((@Zlength Z) (choices)) = mask)) (PreH25 : (DPTablePrefix rows lens count mask choices )) (PreH26 : (BitScanState mask count bit bit_value )),
  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "state_count" ) )) # Int  |-> state_count)
  **  ((( &( "mask" ) )) # Int  |-> mask)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "bit_value" ) )) # Int  |-> bit_value)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.seg ( &( "best_first" ) ) 0 mask choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) mask state_count )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.undef_full result (sum (lens)) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition concatenating_numbers_dp_safety_wit_10 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (choices: (@list Z)) (state_count: Z) (mask: Z) (bit: Z) (bit_value: Z)  (PreH1 : ((Z.land mask bit_value) = 0)) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (0 <= bit)) (PreH12 : (bit <= count)) (PreH13 : (1 <= bit_value)) (PreH14 : (bit_value <= state_count)) (PreH15 : (((@Zlength (@list Z)) (rows)) = count)) (PreH16 : (((@Zlength Z) (lens)) = count)) (PreH17 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH18 : ((@Forall Z) (Z.le (1)) lens )) (PreH19 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH21 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH22 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH23 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH24 : (FlatRows flat rows count number_width )) (PreH25 : (((@Zlength Z) (choices)) = mask)) (PreH26 : (DPTablePrefix rows lens count mask choices )) (PreH27 : (BitScanState mask count bit bit_value )),
  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "state_count" ) )) # Int  |-> state_count)
  **  ((( &( "mask" ) )) # Int  |-> mask)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "bit_value" ) )) # Int  |-> bit_value)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.seg ( &( "best_first" ) ) 0 mask choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) mask state_count )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.undef_full result (sum (lens)) )
|--
  “ ((bit + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (bit + 1 )) ”
.

Definition concatenating_numbers_dp_safety_wit_11 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (choices: (@list Z)) (state_count: Z) (mask: Z) (bit: Z) (bit_value: Z)  (PreH1 : ((Z.land mask bit_value) = 0)) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (0 <= bit)) (PreH12 : (bit <= count)) (PreH13 : (1 <= bit_value)) (PreH14 : (bit_value <= state_count)) (PreH15 : (((@Zlength (@list Z)) (rows)) = count)) (PreH16 : (((@Zlength Z) (lens)) = count)) (PreH17 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH18 : ((@Forall Z) (Z.le (1)) lens )) (PreH19 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH21 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH22 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH23 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH24 : (FlatRows flat rows count number_width )) (PreH25 : (((@Zlength Z) (choices)) = mask)) (PreH26 : (DPTablePrefix rows lens count mask choices )) (PreH27 : (BitScanState mask count bit bit_value )),
  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "state_count" ) )) # Int  |-> state_count)
  **  ((( &( "mask" ) )) # Int  |-> mask)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "bit_value" ) )) # Int  |-> bit_value)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.seg ( &( "best_first" ) ) 0 mask choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) mask state_count )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.undef_full result (sum (lens)) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition concatenating_numbers_dp_safety_wit_12 :=
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (choices: (@list Z)) (state_count: Z) (mask: Z) (bit: Z) (bit_value: Z)  (PreH1 : ((Z.land mask bit_value) = 0)) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (0 <= bit)) (PreH12 : (bit <= count)) (PreH13 : (1 <= bit_value)) (PreH14 : (bit_value <= state_count)) (PreH15 : (((@Zlength (@list Z)) (rows)) = count)) (PreH16 : (((@Zlength Z) (lens)) = count)) (PreH17 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH18 : ((@Forall Z) (Z.le (1)) lens )) (PreH19 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH21 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH22 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH23 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH24 : (FlatRows flat rows count number_width )) (PreH25 : (((@Zlength Z) (choices)) = mask)) (PreH26 : (DPTablePrefix rows lens count mask choices )) (PreH27 : (BitScanState mask count bit bit_value )),
  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "state_count" ) )) # Int  |-> state_count)
  **  ((( &( "mask" ) )) # Int  |-> mask)
  **  ((( &( "bit" ) )) # Int  |-> (bit + 1 ))
  **  ((( &( "bit_value" ) )) # Int  |-> bit_value)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.seg ( &( "best_first" ) ) 0 mask choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) mask state_count )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.undef_full result (sum (lens)) )
|--
  “ ((Z.shiftl bit_value 1) <= ((2^31) - 1 )) ”
  &&  “ ((-(2^31)) <= (Z.shiftl bit_value 1)) ”
  &&  “ (0 <= bit_value) ”
  &&  “ (1 <= 31) ”
  &&  “ (0 <= 1) ”
) \/
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (choices: (@list Z)) (state_count: Z) (mask: Z) (bit: Z) (bit_value: Z)  (PreH1 : ((Z.land mask bit_value) = 0)) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (0 <= bit)) (PreH12 : (bit <= count)) (PreH13 : (1 <= bit_value)) (PreH14 : (bit_value <= state_count)) (PreH15 : (((@Zlength (@list Z)) (rows)) = count)) (PreH16 : (((@Zlength Z) (lens)) = count)) (PreH17 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH18 : ((@Forall Z) (Z.le (1)) lens )) (PreH19 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH21 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH22 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH23 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH24 : (FlatRows flat rows count number_width )) (PreH25 : (((@Zlength Z) (choices)) = mask)) (PreH26 : (DPTablePrefix rows lens count mask choices )) (PreH27 : (BitScanState mask count bit bit_value )),
  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "state_count" ) )) # Int  |-> state_count)
  **  ((( &( "mask" ) )) # Int  |-> mask)
  **  ((( &( "bit" ) )) # Int  |-> (bit + 1 ))
  **  ((( &( "bit_value" ) )) # Int  |-> bit_value)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.seg ( &( "best_first" ) ) 0 mask choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) mask state_count )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.undef_full result (sum (lens)) )
|--
  “ ((Z.shiftl bit_value 1) <= ((2^31) - 1 )) ”
  &&  “ ((-(2^31)) <= (Z.shiftl bit_value 1)) ”
  &&  “ (0 <= bit_value) ”
  &&  “ (1 <= 31) ”
  &&  “ (0 <= 1) ”
).

Definition concatenating_numbers_dp_safety_wit_12_split_goal_1 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (choices: (@list Z)) (state_count: Z) (mask: Z) (bit: Z) (bit_value: Z)  (PreH1 : ((Z.land mask bit_value) = 0)) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (0 <= bit)) (PreH12 : (bit <= count)) (PreH13 : (1 <= bit_value)) (PreH14 : (bit_value <= state_count)) (PreH15 : (((@Zlength (@list Z)) (rows)) = count)) (PreH16 : (((@Zlength Z) (lens)) = count)) (PreH17 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH18 : ((@Forall Z) (Z.le (1)) lens )) (PreH19 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH21 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH22 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH23 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH24 : (FlatRows flat rows count number_width )) (PreH25 : (((@Zlength Z) (choices)) = mask)) (PreH26 : (DPTablePrefix rows lens count mask choices )) (PreH27 : (BitScanState mask count bit bit_value )),
  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "state_count" ) )) # Int  |-> state_count)
  **  ((( &( "mask" ) )) # Int  |-> mask)
  **  ((( &( "bit" ) )) # Int  |-> (bit + 1 ))
  **  ((( &( "bit_value" ) )) # Int  |-> bit_value)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.seg ( &( "best_first" ) ) 0 mask choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) mask state_count )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.undef_full result (sum (lens)) )
|--
  “ ((Z.shiftl bit_value 1) <= ((2^31) - 1 )) ”
.

Definition concatenating_numbers_dp_safety_wit_12_split_goal_2 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (choices: (@list Z)) (state_count: Z) (mask: Z) (bit: Z) (bit_value: Z)  (PreH1 : ((Z.land mask bit_value) = 0)) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (0 <= bit)) (PreH12 : (bit <= count)) (PreH13 : (1 <= bit_value)) (PreH14 : (bit_value <= state_count)) (PreH15 : (((@Zlength (@list Z)) (rows)) = count)) (PreH16 : (((@Zlength Z) (lens)) = count)) (PreH17 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH18 : ((@Forall Z) (Z.le (1)) lens )) (PreH19 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH21 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH22 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH23 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH24 : (FlatRows flat rows count number_width )) (PreH25 : (((@Zlength Z) (choices)) = mask)) (PreH26 : (DPTablePrefix rows lens count mask choices )) (PreH27 : (BitScanState mask count bit bit_value )),
  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "state_count" ) )) # Int  |-> state_count)
  **  ((( &( "mask" ) )) # Int  |-> mask)
  **  ((( &( "bit" ) )) # Int  |-> (bit + 1 ))
  **  ((( &( "bit_value" ) )) # Int  |-> bit_value)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.seg ( &( "best_first" ) ) 0 mask choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) mask state_count )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.undef_full result (sum (lens)) )
|--
  “ ((-(2^31)) <= (Z.shiftl bit_value 1)) ”
.

Definition concatenating_numbers_dp_safety_wit_12_split_goal_3 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (choices: (@list Z)) (state_count: Z) (mask: Z) (bit: Z) (bit_value: Z)  (PreH1 : ((Z.land mask bit_value) = 0)) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (0 <= bit)) (PreH12 : (bit <= count)) (PreH13 : (1 <= bit_value)) (PreH14 : (bit_value <= state_count)) (PreH15 : (((@Zlength (@list Z)) (rows)) = count)) (PreH16 : (((@Zlength Z) (lens)) = count)) (PreH17 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH18 : ((@Forall Z) (Z.le (1)) lens )) (PreH19 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH21 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH22 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH23 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH24 : (FlatRows flat rows count number_width )) (PreH25 : (((@Zlength Z) (choices)) = mask)) (PreH26 : (DPTablePrefix rows lens count mask choices )) (PreH27 : (BitScanState mask count bit bit_value )),
  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "state_count" ) )) # Int  |-> state_count)
  **  ((( &( "mask" ) )) # Int  |-> mask)
  **  ((( &( "bit" ) )) # Int  |-> (bit + 1 ))
  **  ((( &( "bit_value" ) )) # Int  |-> bit_value)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.seg ( &( "best_first" ) ) 0 mask choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) mask state_count )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.undef_full result (sum (lens)) )
|--
  “ (0 <= bit_value) ”
.

Definition concatenating_numbers_dp_safety_wit_12_split_goal_4 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (choices: (@list Z)) (state_count: Z) (mask: Z) (bit: Z) (bit_value: Z)  (PreH1 : ((Z.land mask bit_value) = 0)) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (0 <= bit)) (PreH12 : (bit <= count)) (PreH13 : (1 <= bit_value)) (PreH14 : (bit_value <= state_count)) (PreH15 : (((@Zlength (@list Z)) (rows)) = count)) (PreH16 : (((@Zlength Z) (lens)) = count)) (PreH17 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH18 : ((@Forall Z) (Z.le (1)) lens )) (PreH19 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH21 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH22 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH23 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH24 : (FlatRows flat rows count number_width )) (PreH25 : (((@Zlength Z) (choices)) = mask)) (PreH26 : (DPTablePrefix rows lens count mask choices )) (PreH27 : (BitScanState mask count bit bit_value )),
  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "state_count" ) )) # Int  |-> state_count)
  **  ((( &( "mask" ) )) # Int  |-> mask)
  **  ((( &( "bit" ) )) # Int  |-> (bit + 1 ))
  **  ((( &( "bit_value" ) )) # Int  |-> bit_value)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.seg ( &( "best_first" ) ) 0 mask choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) mask state_count )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.undef_full result (sum (lens)) )
|--
  “ (1 <= 31) ”
.

Definition concatenating_numbers_dp_safety_wit_12_split_goal_5 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (choices: (@list Z)) (state_count: Z) (mask: Z) (bit: Z) (bit_value: Z)  (PreH1 : ((Z.land mask bit_value) = 0)) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (0 <= bit)) (PreH12 : (bit <= count)) (PreH13 : (1 <= bit_value)) (PreH14 : (bit_value <= state_count)) (PreH15 : (((@Zlength (@list Z)) (rows)) = count)) (PreH16 : (((@Zlength Z) (lens)) = count)) (PreH17 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH18 : ((@Forall Z) (Z.le (1)) lens )) (PreH19 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH21 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH22 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH23 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH24 : (FlatRows flat rows count number_width )) (PreH25 : (((@Zlength Z) (choices)) = mask)) (PreH26 : (DPTablePrefix rows lens count mask choices )) (PreH27 : (BitScanState mask count bit bit_value )),
  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "state_count" ) )) # Int  |-> state_count)
  **  ((( &( "mask" ) )) # Int  |-> mask)
  **  ((( &( "bit" ) )) # Int  |-> (bit + 1 ))
  **  ((( &( "bit_value" ) )) # Int  |-> bit_value)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.seg ( &( "best_first" ) ) 0 mask choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) mask state_count )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.undef_full result (sum (lens)) )
|--
  “ (0 <= 1) ”
.

Definition concatenating_numbers_dp_safety_wit_13 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (choices: (@list Z)) (state_count: Z) (mask: Z) (bit: Z) (bit_value: Z)  (PreH1 : ((Z.land mask bit_value) = 0)) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (0 <= bit)) (PreH12 : (bit <= count)) (PreH13 : (1 <= bit_value)) (PreH14 : (bit_value <= state_count)) (PreH15 : (((@Zlength (@list Z)) (rows)) = count)) (PreH16 : (((@Zlength Z) (lens)) = count)) (PreH17 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH18 : ((@Forall Z) (Z.le (1)) lens )) (PreH19 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH21 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH22 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH23 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH24 : (FlatRows flat rows count number_width )) (PreH25 : (((@Zlength Z) (choices)) = mask)) (PreH26 : (DPTablePrefix rows lens count mask choices )) (PreH27 : (BitScanState mask count bit bit_value )),
  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "state_count" ) )) # Int  |-> state_count)
  **  ((( &( "mask" ) )) # Int  |-> mask)
  **  ((( &( "bit" ) )) # Int  |-> (bit + 1 ))
  **  ((( &( "bit_value" ) )) # Int  |-> bit_value)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.seg ( &( "best_first" ) ) 0 mask choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) mask state_count )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.undef_full result (sum (lens)) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition concatenating_numbers_dp_safety_wit_14 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (choices: (@list Z)) (state_count: Z) (mask: Z) (bit: Z) (rest: Z) (previous_best: Z) (bit_value: Z)  (PreH1 : (state_count = (Z.shiftl (1) (count)))) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (1 <= (sum (lens)))) (PreH7 : ((sum (lens)) <= 200)) (PreH8 : (1 <= mask)) (PreH9 : (mask < state_count)) (PreH10 : (0 <= bit)) (PreH11 : (bit < count)) (PreH12 : (0 <= rest)) (PreH13 : (rest < mask)) (PreH14 : (((@Zlength Z) (choices)) = mask)) (PreH15 : (previous_best = ((@Znth Z) (rest) (choices) (0)))) (PreH16 : (rest = 0)) (PreH17 : (previous_best = (-1))) (PreH18 : (((@Zlength (@list Z)) (rows)) = count)) (PreH19 : (((@Zlength Z) (lens)) = count)) (PreH20 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH21 : ((@Forall Z) (Z.le (1)) lens )) (PreH22 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH23 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH24 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH25 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH26 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH27 : (FlatRows flat rows count number_width )) (PreH28 : (DPTablePrefix rows lens count mask choices )) (PreH29 : (SelectedBitState mask count bit bit_value rest )),
  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "state_count" ) )) # Int  |-> state_count)
  **  ((( &( "mask" ) )) # Int  |-> mask)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "rest" ) )) # Int  |-> rest)
  **  ((( &( "previous_best" ) )) # Int  |-> previous_best)
  **  ((( &( "bit_value" ) )) # Int  |-> bit_value)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.seg ( &( "best_first" ) ) 0 mask choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) mask state_count )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.undef_full result (sum (lens)) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition concatenating_numbers_dp_safety_wit_15 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (choices: (@list Z)) (state_count: Z) (mask: Z) (bit: Z) (rest: Z) (previous_best: Z) (bit_value: Z)  (PreH1 : (state_count = (Z.shiftl (1) (count)))) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (1 <= (sum (lens)))) (PreH7 : ((sum (lens)) <= 200)) (PreH8 : (1 <= mask)) (PreH9 : (mask < state_count)) (PreH10 : (0 <= bit)) (PreH11 : (bit < count)) (PreH12 : (0 <= rest)) (PreH13 : (rest < mask)) (PreH14 : (((@Zlength Z) (choices)) = mask)) (PreH15 : (previous_best = ((@Znth Z) (rest) (choices) (0)))) (PreH16 : (1 <= rest)) (PreH17 : (0 <= previous_best)) (PreH18 : (previous_best < count)) (PreH19 : (BestIndexForMask rows lens count rest previous_best )) (PreH20 : (((@Zlength (@list Z)) (rows)) = count)) (PreH21 : (((@Zlength Z) (lens)) = count)) (PreH22 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH23 : ((@Forall Z) (Z.le (1)) lens )) (PreH24 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH25 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH26 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH27 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH28 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH29 : (FlatRows flat rows count number_width )) (PreH30 : (DPTablePrefix rows lens count mask choices )) (PreH31 : (SelectedBitState mask count bit bit_value rest )),
  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "state_count" ) )) # Int  |-> state_count)
  **  ((( &( "mask" ) )) # Int  |-> mask)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "rest" ) )) # Int  |-> rest)
  **  ((( &( "previous_best" ) )) # Int  |-> previous_best)
  **  ((( &( "bit_value" ) )) # Int  |-> bit_value)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.seg ( &( "best_first" ) ) 0 mask choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) mask state_count )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.undef_full result (sum (lens)) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition concatenating_numbers_dp_safety_wit_16 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (choices: (@list Z)) (state_count: Z) (mask: Z) (bit: Z) (rest: Z) (previous_best: Z) (bit_value: Z)  (PreH1 : (previous_best >= 0)) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (0 <= bit)) (PreH12 : (bit < count)) (PreH13 : (0 <= rest)) (PreH14 : (rest < mask)) (PreH15 : (((@Zlength Z) (choices)) = mask)) (PreH16 : (previous_best = ((@Znth Z) (rest) (choices) (0)))) (PreH17 : (rest = 0)) (PreH18 : (previous_best = (-1))) (PreH19 : (((@Zlength (@list Z)) (rows)) = count)) (PreH20 : (((@Zlength Z) (lens)) = count)) (PreH21 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH22 : ((@Forall Z) (Z.le (1)) lens )) (PreH23 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH24 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH25 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH26 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH27 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH28 : (FlatRows flat rows count number_width )) (PreH29 : (DPTablePrefix rows lens count mask choices )) (PreH30 : (SelectedBitState mask count bit bit_value rest )),
  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "state_count" ) )) # Int  |-> state_count)
  **  ((( &( "mask" ) )) # Int  |-> mask)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "rest" ) )) # Int  |-> rest)
  **  ((( &( "previous_best" ) )) # Int  |-> previous_best)
  **  ((( &( "bit_value" ) )) # Int  |-> bit_value)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.seg ( &( "best_first" ) ) 0 mask choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) mask state_count )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.undef_full result (sum (lens)) )
|--
  “ False ”
.

Definition concatenating_numbers_dp_safety_wit_17 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (choices: (@list Z)) (state_count: Z) (mask: Z) (bit: Z) (rest: Z) (previous_best: Z) (bit_value: Z)  (PreH1 : (previous_best < 0)) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (0 <= bit)) (PreH12 : (bit < count)) (PreH13 : (0 <= rest)) (PreH14 : (rest < mask)) (PreH15 : (((@Zlength Z) (choices)) = mask)) (PreH16 : (previous_best = ((@Znth Z) (rest) (choices) (0)))) (PreH17 : (1 <= rest)) (PreH18 : (0 <= previous_best)) (PreH19 : (previous_best < count)) (PreH20 : (BestIndexForMask rows lens count rest previous_best )) (PreH21 : (((@Zlength (@list Z)) (rows)) = count)) (PreH22 : (((@Zlength Z) (lens)) = count)) (PreH23 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH24 : ((@Forall Z) (Z.le (1)) lens )) (PreH25 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH26 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH27 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH28 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH29 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH30 : (FlatRows flat rows count number_width )) (PreH31 : (DPTablePrefix rows lens count mask choices )) (PreH32 : (SelectedBitState mask count bit bit_value rest )),
  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "state_count" ) )) # Int  |-> state_count)
  **  ((( &( "mask" ) )) # Int  |-> mask)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "rest" ) )) # Int  |-> rest)
  **  ((( &( "previous_best" ) )) # Int  |-> previous_best)
  **  ((( &( "bit_value" ) )) # Int  |-> bit_value)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.seg ( &( "best_first" ) ) 0 mask choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) mask state_count )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.undef_full result (sum (lens)) )
|--
  “ False ”
.

Definition concatenating_numbers_dp_safety_wit_18 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (choices: (@list Z)) (state_count: Z) (mask: Z) (bit: Z) (rest: Z) (previous_best: Z) (bit_value: Z) (retval: Z)  (PreH1 : (ConcatCompareSignOutcome rows lens bit previous_best retval )) (PreH2 : (previous_best >= 0)) (PreH3 : (state_count = (Z.shiftl (1) (count)))) (PreH4 : (1 <= count)) (PreH5 : (count <= 20)) (PreH6 : (1 <= number_width)) (PreH7 : (number_width <= 10)) (PreH8 : (1 <= (sum (lens)))) (PreH9 : ((sum (lens)) <= 200)) (PreH10 : (1 <= mask)) (PreH11 : (mask < state_count)) (PreH12 : (0 <= bit)) (PreH13 : (bit < count)) (PreH14 : (0 <= rest)) (PreH15 : (rest < mask)) (PreH16 : (((@Zlength Z) (choices)) = mask)) (PreH17 : (previous_best = ((@Znth Z) (rest) (choices) (0)))) (PreH18 : (1 <= rest)) (PreH19 : (0 <= previous_best)) (PreH20 : (previous_best < count)) (PreH21 : (BestIndexForMask rows lens count rest previous_best )) (PreH22 : (((@Zlength (@list Z)) (rows)) = count)) (PreH23 : (((@Zlength Z) (lens)) = count)) (PreH24 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH25 : ((@Forall Z) (Z.le (1)) lens )) (PreH26 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH27 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH29 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH30 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH31 : (FlatRows flat rows count number_width )) (PreH32 : (DPTablePrefix rows lens count mask choices )) (PreH33 : (SelectedBitState mask count bit bit_value rest )),
  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "state_count" ) )) # Int  |-> state_count)
  **  ((( &( "mask" ) )) # Int  |-> mask)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "rest" ) )) # Int  |-> rest)
  **  ((( &( "previous_best" ) )) # Int  |-> previous_best)
  **  ((( &( "bit_value" ) )) # Int  |-> bit_value)
  **  (IntArray.seg ( &( "best_first" ) ) 0 mask choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) mask state_count )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.undef_full result (sum (lens)) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition concatenating_numbers_dp_safety_wit_19 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (choices: (@list Z)) (state_count: Z) (mask: Z)  (PreH1 : (state_count = (Z.shiftl (1) (count)))) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (1 <= (sum (lens)))) (PreH7 : ((sum (lens)) <= 200)) (PreH8 : (1 <= mask)) (PreH9 : (mask < state_count)) (PreH10 : (((@Zlength (@list Z)) (rows)) = count)) (PreH11 : (((@Zlength Z) (lens)) = count)) (PreH12 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH13 : ((@Forall Z) (Z.le (1)) lens )) (PreH14 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH15 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH16 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH17 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH18 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH19 : (FlatRows flat rows count number_width )) (PreH20 : (((@Zlength Z) (choices)) = (mask + 1 ))) (PreH21 : (DPTablePrefix rows lens count (mask + 1 ) choices )),
  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "state_count" ) )) # Int  |-> state_count)
  **  ((( &( "mask" ) )) # Int  |-> mask)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.seg ( &( "best_first" ) ) 0 (mask + 1 ) choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (mask + 1 ) state_count )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.undef_full result (sum (lens)) )
|--
  “ ((mask + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (mask + 1 )) ”
.

Definition concatenating_numbers_dp_safety_wit_20 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (choices: (@list Z)) (state_count: Z) (mask: Z)  (PreH1 : (state_count = (Z.shiftl (1) (count)))) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (1 <= (sum (lens)))) (PreH7 : ((sum (lens)) <= 200)) (PreH8 : (1 <= mask)) (PreH9 : (mask < state_count)) (PreH10 : (((@Zlength (@list Z)) (rows)) = count)) (PreH11 : (((@Zlength Z) (lens)) = count)) (PreH12 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH13 : ((@Forall Z) (Z.le (1)) lens )) (PreH14 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH15 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH16 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH17 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH18 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH19 : (FlatRows flat rows count number_width )) (PreH20 : (((@Zlength Z) (choices)) = (mask + 1 ))) (PreH21 : (DPTablePrefix rows lens count (mask + 1 ) choices )),
  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "state_count" ) )) # Int  |-> state_count)
  **  ((( &( "mask" ) )) # Int  |-> mask)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.seg ( &( "best_first" ) ) 0 (mask + 1 ) choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (mask + 1 ) state_count )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.undef_full result (sum (lens)) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition concatenating_numbers_dp_safety_wit_21 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (choices: (@list Z)) (state_count: Z) (mask: Z)  (PreH1 : (mask >= state_count)) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask <= state_count)) (PreH11 : (((@Zlength (@list Z)) (rows)) = count)) (PreH12 : (((@Zlength Z) (lens)) = count)) (PreH13 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH14 : ((@Forall Z) (Z.le (1)) lens )) (PreH15 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH16 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH17 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH18 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH19 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH20 : (FlatRows flat rows count number_width )) (PreH21 : (((@Zlength Z) (choices)) = mask)) (PreH22 : (DPTablePrefix rows lens count mask choices )),
  ((( &( "mask" ) )) # Int  |->_)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "state_count" ) )) # Int  |-> state_count)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.seg ( &( "best_first" ) ) 0 mask choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) mask state_count )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.undef_full result (sum (lens)) )
|--
  “ ((state_count - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (state_count - 1 )) ”
.

Definition concatenating_numbers_dp_safety_wit_22 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (choices: (@list Z)) (state_count: Z) (mask: Z)  (PreH1 : (mask >= state_count)) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask <= state_count)) (PreH11 : (((@Zlength (@list Z)) (rows)) = count)) (PreH12 : (((@Zlength Z) (lens)) = count)) (PreH13 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH14 : ((@Forall Z) (Z.le (1)) lens )) (PreH15 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH16 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH17 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH18 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH19 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH20 : (FlatRows flat rows count number_width )) (PreH21 : (((@Zlength Z) (choices)) = mask)) (PreH22 : (DPTablePrefix rows lens count mask choices )),
  ((( &( "mask" ) )) # Int  |->_)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "state_count" ) )) # Int  |-> state_count)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.seg ( &( "best_first" ) ) 0 mask choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) mask state_count )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.undef_full result (sum (lens)) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition concatenating_numbers_dp_safety_wit_23 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (choices: (@list Z)) (state_count: Z) (mask: Z)  (PreH1 : (mask >= state_count)) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask <= state_count)) (PreH11 : (((@Zlength (@list Z)) (rows)) = count)) (PreH12 : (((@Zlength Z) (lens)) = count)) (PreH13 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH14 : ((@Forall Z) (Z.le (1)) lens )) (PreH15 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH16 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH17 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH18 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH19 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH20 : (FlatRows flat rows count number_width )) (PreH21 : (((@Zlength Z) (choices)) = mask)) (PreH22 : (DPTablePrefix rows lens count mask choices )),
  ((( &( "result_length" ) )) # Int  |->_)
  **  ((( &( "mask" ) )) # Int  |-> (state_count - 1 ))
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "state_count" ) )) # Int  |-> state_count)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.seg ( &( "best_first" ) ) 0 mask choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) mask state_count )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.undef_full result (sum (lens)) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition concatenating_numbers_dp_safety_wit_24 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (choices: (@list Z)) (output: (@list Z)) (state_count: Z) (mask: Z) (result_length: Z)  (PreH1 : (state_count = (Z.shiftl (1) (count)))) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (1 <= (sum (lens)))) (PreH7 : ((sum (lens)) <= 200)) (PreH8 : (0 <= mask)) (PreH9 : (mask < state_count)) (PreH10 : (result_length = ((@Zlength Z) (output)))) (PreH11 : (0 <= result_length)) (PreH12 : (result_length <= (sum (lens)))) (PreH13 : (((@Zlength (@list Z)) (rows)) = count)) (PreH14 : (((@Zlength Z) (lens)) = count)) (PreH15 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH16 : ((@Forall Z) (Z.le (1)) lens )) (PreH17 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH18 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH19 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH20 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH21 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH22 : (FlatRows flat rows count number_width )) (PreH23 : (((@Zlength Z) (choices)) = state_count)) (PreH24 : (DPTablePrefix rows lens count state_count choices )) (PreH25 : (GreedyOutputPrefix rows lens count mask output )),
  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "state_count" ) )) # Int  |-> state_count)
  **  ((( &( "mask" ) )) # Int  |-> mask)
  **  ((( &( "result_length" ) )) # Int  |-> result_length)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.full ( &( "best_first" ) ) state_count choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.seg result 0 result_length output )
  **  (IntArray.undef_seg result result_length (sum (lens)) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition concatenating_numbers_dp_safety_wit_25 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (choices: (@list Z)) (output: (@list Z)) (state_count: Z) (mask: Z) (result_length: Z)  (PreH1 : (mask <> 0)) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (0 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (result_length = ((@Zlength Z) (output)))) (PreH12 : (0 <= result_length)) (PreH13 : (result_length <= (sum (lens)))) (PreH14 : (((@Zlength (@list Z)) (rows)) = count)) (PreH15 : (((@Zlength Z) (lens)) = count)) (PreH16 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH17 : ((@Forall Z) (Z.le (1)) lens )) (PreH18 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH19 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH20 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH21 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH22 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH23 : (FlatRows flat rows count number_width )) (PreH24 : (((@Zlength Z) (choices)) = state_count)) (PreH25 : (DPTablePrefix rows lens count state_count choices )) (PreH26 : (GreedyOutputPrefix rows lens count mask output )),
  ((( &( "position" ) )) # Int  |->_)
  **  (IntArray.full ( &( "best_first" ) ) state_count choices )
  **  ((( &( "first" ) )) # Int  |-> (Znth mask choices 0))
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "state_count" ) )) # Int  |-> state_count)
  **  ((( &( "mask" ) )) # Int  |-> mask)
  **  ((( &( "result_length" ) )) # Int  |-> result_length)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.seg result 0 result_length output )
  **  (IntArray.undef_seg result result_length (sum (lens)) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition concatenating_numbers_dp_safety_wit_26 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (choices: (@list Z)) (prior: (@list Z)) (output: (@list Z)) (state_count: Z) (mask: Z) (first: Z) (position: Z) (result_length: Z)  (PreH1 : (0 <= ((first * number_width ) + position ))) (PreH2 : (((first * number_width ) + position ) < (count * number_width ))) (PreH3 : (0 <= result_length)) (PreH4 : (result_length < (sum (lens)))) (PreH5 : (mask <= INT_MAX)) (PreH6 : (state_count <= INT_MAX)) (PreH7 : (mask >= INT_MIN)) (PreH8 : (state_count >= INT_MIN)) (PreH9 : (position < (Znth first lens 0))) (PreH10 : (state_count = (Z.shiftl (1) (count)))) (PreH11 : (1 <= count)) (PreH12 : (count <= 20)) (PreH13 : (1 <= number_width)) (PreH14 : (number_width <= 10)) (PreH15 : (1 <= (sum (lens)))) (PreH16 : ((sum (lens)) <= 200)) (PreH17 : (1 <= mask)) (PreH18 : (mask < state_count)) (PreH19 : (((@Zlength Z) (choices)) = state_count)) (PreH20 : (first = ((@Znth Z) (mask) (choices) (0)))) (PreH21 : (0 <= first)) (PreH22 : (first < count)) (PreH23 : (0 <= position)) (PreH24 : (position <= ((@Znth Z) (first) (lens) (0)))) (PreH25 : (1 <= ((@Znth Z) (first) (lens) (0)))) (PreH26 : (((@Znth Z) (first) (lens) (0)) <= number_width)) (PreH27 : (result_length = ((@Zlength Z) (output)))) (PreH28 : (0 <= result_length)) (PreH29 : ((result_length + (((@Znth Z) (first) (lens) (0)) - position ) ) <= (sum (lens)))) (PreH30 : (((@Zlength (@list Z)) (rows)) = count)) (PreH31 : (((@Zlength Z) (lens)) = count)) (PreH32 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH33 : ((@Forall Z) (Z.le (1)) lens )) (PreH34 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH35 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH36 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH37 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH38 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH39 : (FlatRows flat rows count number_width )) (PreH40 : (DPTablePrefix rows lens count state_count choices )) (PreH41 : (BestIndexForMask rows lens count mask first )) (PreH42 : (GreedyOutputPrefix rows lens count mask prior )) (PreH43 : (AppendRowPrefix rows lens prior first position output )),
  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "result_length" ) )) # Int  |-> result_length)
  **  (IntArray.full lengths count lens )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  ((( &( "state_count" ) )) # Int  |-> state_count)
  **  ((( &( "mask" ) )) # Int  |-> mask)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full ( &( "best_first" ) ) state_count choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.seg result 0 result_length output )
  **  (IntArray.undef_seg result result_length (sum (lens)) )
|--
  “ (((first * number_width ) + position ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((first * number_width ) + position )) ”
.

Definition concatenating_numbers_dp_safety_wit_27 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (choices: (@list Z)) (prior: (@list Z)) (output: (@list Z)) (state_count: Z) (mask: Z) (first: Z) (position: Z) (result_length: Z)  (PreH1 : (0 <= ((first * number_width ) + position ))) (PreH2 : (((first * number_width ) + position ) < (count * number_width ))) (PreH3 : (0 <= result_length)) (PreH4 : (result_length < (sum (lens)))) (PreH5 : (mask <= INT_MAX)) (PreH6 : (state_count <= INT_MAX)) (PreH7 : (mask >= INT_MIN)) (PreH8 : (state_count >= INT_MIN)) (PreH9 : (position < (Znth first lens 0))) (PreH10 : (state_count = (Z.shiftl (1) (count)))) (PreH11 : (1 <= count)) (PreH12 : (count <= 20)) (PreH13 : (1 <= number_width)) (PreH14 : (number_width <= 10)) (PreH15 : (1 <= (sum (lens)))) (PreH16 : ((sum (lens)) <= 200)) (PreH17 : (1 <= mask)) (PreH18 : (mask < state_count)) (PreH19 : (((@Zlength Z) (choices)) = state_count)) (PreH20 : (first = ((@Znth Z) (mask) (choices) (0)))) (PreH21 : (0 <= first)) (PreH22 : (first < count)) (PreH23 : (0 <= position)) (PreH24 : (position <= ((@Znth Z) (first) (lens) (0)))) (PreH25 : (1 <= ((@Znth Z) (first) (lens) (0)))) (PreH26 : (((@Znth Z) (first) (lens) (0)) <= number_width)) (PreH27 : (result_length = ((@Zlength Z) (output)))) (PreH28 : (0 <= result_length)) (PreH29 : ((result_length + (((@Znth Z) (first) (lens) (0)) - position ) ) <= (sum (lens)))) (PreH30 : (((@Zlength (@list Z)) (rows)) = count)) (PreH31 : (((@Zlength Z) (lens)) = count)) (PreH32 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH33 : ((@Forall Z) (Z.le (1)) lens )) (PreH34 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH35 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH36 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH37 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH38 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH39 : (FlatRows flat rows count number_width )) (PreH40 : (DPTablePrefix rows lens count state_count choices )) (PreH41 : (BestIndexForMask rows lens count mask first )) (PreH42 : (GreedyOutputPrefix rows lens count mask prior )) (PreH43 : (AppendRowPrefix rows lens prior first position output )),
  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "result_length" ) )) # Int  |-> result_length)
  **  (IntArray.full lengths count lens )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  ((( &( "state_count" ) )) # Int  |-> state_count)
  **  ((( &( "mask" ) )) # Int  |-> mask)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full ( &( "best_first" ) ) state_count choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.seg result 0 result_length output )
  **  (IntArray.undef_seg result result_length (sum (lens)) )
|--
  “ ((first * number_width ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (first * number_width )) ”
.

Definition concatenating_numbers_dp_safety_wit_28 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (choices: (@list Z)) (prior: (@list Z)) (output: (@list Z)) (state_count: Z) (mask: Z) (first: Z) (position: Z) (result_length: Z)  (PreH1 : (0 <= ((first * number_width ) + position ))) (PreH2 : (((first * number_width ) + position ) < (count * number_width ))) (PreH3 : (0 <= result_length)) (PreH4 : (result_length < (sum (lens)))) (PreH5 : (mask <= INT_MAX)) (PreH6 : (state_count <= INT_MAX)) (PreH7 : (mask >= INT_MIN)) (PreH8 : (state_count >= INT_MIN)) (PreH9 : (position < (Znth first lens 0))) (PreH10 : (state_count = (Z.shiftl (1) (count)))) (PreH11 : (1 <= count)) (PreH12 : (count <= 20)) (PreH13 : (1 <= number_width)) (PreH14 : (number_width <= 10)) (PreH15 : (1 <= (sum (lens)))) (PreH16 : ((sum (lens)) <= 200)) (PreH17 : (1 <= mask)) (PreH18 : (mask < state_count)) (PreH19 : (((@Zlength Z) (choices)) = state_count)) (PreH20 : (first = ((@Znth Z) (mask) (choices) (0)))) (PreH21 : (0 <= first)) (PreH22 : (first < count)) (PreH23 : (0 <= position)) (PreH24 : (position <= ((@Znth Z) (first) (lens) (0)))) (PreH25 : (1 <= ((@Znth Z) (first) (lens) (0)))) (PreH26 : (((@Znth Z) (first) (lens) (0)) <= number_width)) (PreH27 : (result_length = ((@Zlength Z) (output)))) (PreH28 : (0 <= result_length)) (PreH29 : ((result_length + (((@Znth Z) (first) (lens) (0)) - position ) ) <= (sum (lens)))) (PreH30 : (((@Zlength (@list Z)) (rows)) = count)) (PreH31 : (((@Zlength Z) (lens)) = count)) (PreH32 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH33 : ((@Forall Z) (Z.le (1)) lens )) (PreH34 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH35 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH36 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH37 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH38 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH39 : (FlatRows flat rows count number_width )) (PreH40 : (DPTablePrefix rows lens count state_count choices )) (PreH41 : (BestIndexForMask rows lens count mask first )) (PreH42 : (GreedyOutputPrefix rows lens count mask prior )) (PreH43 : (AppendRowPrefix rows lens prior first position output )),
  (IntArray.seg result 0 (result_length + 1 ) ((@app Z) (output) (((@cons Z) ((Znth ((first * number_width ) + position ) flat 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg result (result_length + 1 ) (sum (lens)) )
  **  (IntArray.full numbers (count * number_width ) flat )
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "result_length" ) )) # Int  |-> result_length)
  **  (IntArray.full lengths count lens )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  ((( &( "state_count" ) )) # Int  |-> state_count)
  **  ((( &( "mask" ) )) # Int  |-> mask)
  **  (IntArray.full ( &( "best_first" ) ) state_count choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
|--
  “ ((result_length + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (result_length + 1 )) ”
.

Definition concatenating_numbers_dp_safety_wit_29 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (choices: (@list Z)) (prior: (@list Z)) (output: (@list Z)) (state_count: Z) (mask: Z) (first: Z) (position: Z) (result_length: Z)  (PreH1 : (0 <= ((first * number_width ) + position ))) (PreH2 : (((first * number_width ) + position ) < (count * number_width ))) (PreH3 : (0 <= result_length)) (PreH4 : (result_length < (sum (lens)))) (PreH5 : (mask <= INT_MAX)) (PreH6 : (state_count <= INT_MAX)) (PreH7 : (mask >= INT_MIN)) (PreH8 : (state_count >= INT_MIN)) (PreH9 : (position < (Znth first lens 0))) (PreH10 : (state_count = (Z.shiftl (1) (count)))) (PreH11 : (1 <= count)) (PreH12 : (count <= 20)) (PreH13 : (1 <= number_width)) (PreH14 : (number_width <= 10)) (PreH15 : (1 <= (sum (lens)))) (PreH16 : ((sum (lens)) <= 200)) (PreH17 : (1 <= mask)) (PreH18 : (mask < state_count)) (PreH19 : (((@Zlength Z) (choices)) = state_count)) (PreH20 : (first = ((@Znth Z) (mask) (choices) (0)))) (PreH21 : (0 <= first)) (PreH22 : (first < count)) (PreH23 : (0 <= position)) (PreH24 : (position <= ((@Znth Z) (first) (lens) (0)))) (PreH25 : (1 <= ((@Znth Z) (first) (lens) (0)))) (PreH26 : (((@Znth Z) (first) (lens) (0)) <= number_width)) (PreH27 : (result_length = ((@Zlength Z) (output)))) (PreH28 : (0 <= result_length)) (PreH29 : ((result_length + (((@Znth Z) (first) (lens) (0)) - position ) ) <= (sum (lens)))) (PreH30 : (((@Zlength (@list Z)) (rows)) = count)) (PreH31 : (((@Zlength Z) (lens)) = count)) (PreH32 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH33 : ((@Forall Z) (Z.le (1)) lens )) (PreH34 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH35 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH36 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH37 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH38 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH39 : (FlatRows flat rows count number_width )) (PreH40 : (DPTablePrefix rows lens count state_count choices )) (PreH41 : (BestIndexForMask rows lens count mask first )) (PreH42 : (GreedyOutputPrefix rows lens count mask prior )) (PreH43 : (AppendRowPrefix rows lens prior first position output )),
  (IntArray.seg result 0 (result_length + 1 ) ((@app Z) (output) (((@cons Z) ((Znth ((first * number_width ) + position ) flat 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg result (result_length + 1 ) (sum (lens)) )
  **  (IntArray.full numbers (count * number_width ) flat )
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "result_length" ) )) # Int  |-> result_length)
  **  (IntArray.full lengths count lens )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  ((( &( "state_count" ) )) # Int  |-> state_count)
  **  ((( &( "mask" ) )) # Int  |-> mask)
  **  (IntArray.full ( &( "best_first" ) ) state_count choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition concatenating_numbers_dp_safety_wit_30 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (choices: (@list Z)) (prior: (@list Z)) (output: (@list Z)) (state_count: Z) (mask: Z) (first: Z) (position: Z) (result_length: Z)  (PreH1 : (0 <= ((first * number_width ) + position ))) (PreH2 : (((first * number_width ) + position ) < (count * number_width ))) (PreH3 : (0 <= result_length)) (PreH4 : (result_length < (sum (lens)))) (PreH5 : (mask <= INT_MAX)) (PreH6 : (state_count <= INT_MAX)) (PreH7 : (mask >= INT_MIN)) (PreH8 : (state_count >= INT_MIN)) (PreH9 : (position < (Znth first lens 0))) (PreH10 : (state_count = (Z.shiftl (1) (count)))) (PreH11 : (1 <= count)) (PreH12 : (count <= 20)) (PreH13 : (1 <= number_width)) (PreH14 : (number_width <= 10)) (PreH15 : (1 <= (sum (lens)))) (PreH16 : ((sum (lens)) <= 200)) (PreH17 : (1 <= mask)) (PreH18 : (mask < state_count)) (PreH19 : (((@Zlength Z) (choices)) = state_count)) (PreH20 : (first = ((@Znth Z) (mask) (choices) (0)))) (PreH21 : (0 <= first)) (PreH22 : (first < count)) (PreH23 : (0 <= position)) (PreH24 : (position <= ((@Znth Z) (first) (lens) (0)))) (PreH25 : (1 <= ((@Znth Z) (first) (lens) (0)))) (PreH26 : (((@Znth Z) (first) (lens) (0)) <= number_width)) (PreH27 : (result_length = ((@Zlength Z) (output)))) (PreH28 : (0 <= result_length)) (PreH29 : ((result_length + (((@Znth Z) (first) (lens) (0)) - position ) ) <= (sum (lens)))) (PreH30 : (((@Zlength (@list Z)) (rows)) = count)) (PreH31 : (((@Zlength Z) (lens)) = count)) (PreH32 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH33 : ((@Forall Z) (Z.le (1)) lens )) (PreH34 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH35 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH36 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH37 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH38 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH39 : (FlatRows flat rows count number_width )) (PreH40 : (DPTablePrefix rows lens count state_count choices )) (PreH41 : (BestIndexForMask rows lens count mask first )) (PreH42 : (GreedyOutputPrefix rows lens count mask prior )) (PreH43 : (AppendRowPrefix rows lens prior first position output )),
  (IntArray.seg result 0 (result_length + 1 ) ((@app Z) (output) (((@cons Z) ((Znth ((first * number_width ) + position ) flat 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg result (result_length + 1 ) (sum (lens)) )
  **  (IntArray.full numbers (count * number_width ) flat )
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "result_length" ) )) # Int  |-> (result_length + 1 ))
  **  (IntArray.full lengths count lens )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  ((( &( "state_count" ) )) # Int  |-> state_count)
  **  ((( &( "mask" ) )) # Int  |-> mask)
  **  (IntArray.full ( &( "best_first" ) ) state_count choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
|--
  “ ((position + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (position + 1 )) ”
.

Definition concatenating_numbers_dp_safety_wit_31 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (choices: (@list Z)) (prior: (@list Z)) (output: (@list Z)) (state_count: Z) (mask: Z) (first: Z) (position: Z) (result_length: Z)  (PreH1 : (0 <= ((first * number_width ) + position ))) (PreH2 : (((first * number_width ) + position ) < (count * number_width ))) (PreH3 : (0 <= result_length)) (PreH4 : (result_length < (sum (lens)))) (PreH5 : (mask <= INT_MAX)) (PreH6 : (state_count <= INT_MAX)) (PreH7 : (mask >= INT_MIN)) (PreH8 : (state_count >= INT_MIN)) (PreH9 : (position < (Znth first lens 0))) (PreH10 : (state_count = (Z.shiftl (1) (count)))) (PreH11 : (1 <= count)) (PreH12 : (count <= 20)) (PreH13 : (1 <= number_width)) (PreH14 : (number_width <= 10)) (PreH15 : (1 <= (sum (lens)))) (PreH16 : ((sum (lens)) <= 200)) (PreH17 : (1 <= mask)) (PreH18 : (mask < state_count)) (PreH19 : (((@Zlength Z) (choices)) = state_count)) (PreH20 : (first = ((@Znth Z) (mask) (choices) (0)))) (PreH21 : (0 <= first)) (PreH22 : (first < count)) (PreH23 : (0 <= position)) (PreH24 : (position <= ((@Znth Z) (first) (lens) (0)))) (PreH25 : (1 <= ((@Znth Z) (first) (lens) (0)))) (PreH26 : (((@Znth Z) (first) (lens) (0)) <= number_width)) (PreH27 : (result_length = ((@Zlength Z) (output)))) (PreH28 : (0 <= result_length)) (PreH29 : ((result_length + (((@Znth Z) (first) (lens) (0)) - position ) ) <= (sum (lens)))) (PreH30 : (((@Zlength (@list Z)) (rows)) = count)) (PreH31 : (((@Zlength Z) (lens)) = count)) (PreH32 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH33 : ((@Forall Z) (Z.le (1)) lens )) (PreH34 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH35 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH36 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH37 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH38 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH39 : (FlatRows flat rows count number_width )) (PreH40 : (DPTablePrefix rows lens count state_count choices )) (PreH41 : (BestIndexForMask rows lens count mask first )) (PreH42 : (GreedyOutputPrefix rows lens count mask prior )) (PreH43 : (AppendRowPrefix rows lens prior first position output )),
  (IntArray.seg result 0 (result_length + 1 ) ((@app Z) (output) (((@cons Z) ((Znth ((first * number_width ) + position ) flat 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg result (result_length + 1 ) (sum (lens)) )
  **  (IntArray.full numbers (count * number_width ) flat )
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "result_length" ) )) # Int  |-> (result_length + 1 ))
  **  (IntArray.full lengths count lens )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  ((( &( "state_count" ) )) # Int  |-> state_count)
  **  ((( &( "mask" ) )) # Int  |-> mask)
  **  (IntArray.full ( &( "best_first" ) ) state_count choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition concatenating_numbers_dp_safety_wit_32 :=
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (choices: (@list Z)) (prior: (@list Z)) (output: (@list Z)) (state_count: Z) (mask: Z) (first: Z) (position: Z) (result_length: Z)  (PreH1 : (position >= (Znth first lens 0))) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (((@Zlength Z) (choices)) = state_count)) (PreH12 : (first = ((@Znth Z) (mask) (choices) (0)))) (PreH13 : (0 <= first)) (PreH14 : (first < count)) (PreH15 : (0 <= position)) (PreH16 : (position <= ((@Znth Z) (first) (lens) (0)))) (PreH17 : (1 <= ((@Znth Z) (first) (lens) (0)))) (PreH18 : (((@Znth Z) (first) (lens) (0)) <= number_width)) (PreH19 : (result_length = ((@Zlength Z) (output)))) (PreH20 : (0 <= result_length)) (PreH21 : ((result_length + (((@Znth Z) (first) (lens) (0)) - position ) ) <= (sum (lens)))) (PreH22 : (((@Zlength (@list Z)) (rows)) = count)) (PreH23 : (((@Zlength Z) (lens)) = count)) (PreH24 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH25 : ((@Forall Z) (Z.le (1)) lens )) (PreH26 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH27 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH29 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH30 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH31 : (FlatRows flat rows count number_width )) (PreH32 : (DPTablePrefix rows lens count state_count choices )) (PreH33 : (BestIndexForMask rows lens count mask first )) (PreH34 : (GreedyOutputPrefix rows lens count mask prior )) (PreH35 : (AppendRowPrefix rows lens prior first position output )),
  (IntArray.full lengths count lens )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "state_count" ) )) # Int  |-> state_count)
  **  ((( &( "mask" ) )) # Int  |-> mask)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "result_length" ) )) # Int  |-> result_length)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full ( &( "best_first" ) ) state_count choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.seg result 0 result_length output )
  **  (IntArray.undef_seg result result_length (sum (lens)) )
|--
  “ ((Z.shiftl 1 first) <= ((2^31) - 1 )) ”
  &&  “ ((-(2^31)) <= (Z.shiftl 1 first)) ”
  &&  “ (0 <= 1) ”
  &&  “ (first <= 31) ”
  &&  “ (0 <= first) ”
) \/
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (choices: (@list Z)) (prior: (@list Z)) (output: (@list Z)) (state_count: Z) (mask: Z) (first: Z) (position: Z) (result_length: Z)  (PreH1 : (position >= (Znth first lens 0))) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (((@Zlength Z) (choices)) = state_count)) (PreH12 : (first = ((@Znth Z) (mask) (choices) (0)))) (PreH13 : (0 <= first)) (PreH14 : (first < count)) (PreH15 : (0 <= position)) (PreH16 : (position <= ((@Znth Z) (first) (lens) (0)))) (PreH17 : (1 <= ((@Znth Z) (first) (lens) (0)))) (PreH18 : (((@Znth Z) (first) (lens) (0)) <= number_width)) (PreH19 : (result_length = ((@Zlength Z) (output)))) (PreH20 : (0 <= result_length)) (PreH21 : ((result_length + (((@Znth Z) (first) (lens) (0)) - position ) ) <= (sum (lens)))) (PreH22 : (((@Zlength (@list Z)) (rows)) = count)) (PreH23 : (((@Zlength Z) (lens)) = count)) (PreH24 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH25 : ((@Forall Z) (Z.le (1)) lens )) (PreH26 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH27 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH29 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH30 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH31 : (FlatRows flat rows count number_width )) (PreH32 : (DPTablePrefix rows lens count state_count choices )) (PreH33 : (BestIndexForMask rows lens count mask first )) (PreH34 : (GreedyOutputPrefix rows lens count mask prior )) (PreH35 : (AppendRowPrefix rows lens prior first position output )),
  (IntArray.full lengths count lens )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "state_count" ) )) # Int  |-> state_count)
  **  ((( &( "mask" ) )) # Int  |-> mask)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "result_length" ) )) # Int  |-> result_length)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full ( &( "best_first" ) ) state_count choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.seg result 0 result_length output )
  **  (IntArray.undef_seg result result_length (sum (lens)) )
|--
  “ ((Z.shiftl 1 first) <= ((2^31) - 1 )) ”
  &&  “ ((-(2^31)) <= (Z.shiftl 1 first)) ”
  &&  “ (0 <= 1) ”
  &&  “ (first <= 31) ”
  &&  “ (0 <= first) ”
).

Definition concatenating_numbers_dp_safety_wit_32_split_goal_1 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (choices: (@list Z)) (prior: (@list Z)) (output: (@list Z)) (state_count: Z) (mask: Z) (first: Z) (position: Z) (result_length: Z)  (PreH1 : (position >= (Znth first lens 0))) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (((@Zlength Z) (choices)) = state_count)) (PreH12 : (first = ((@Znth Z) (mask) (choices) (0)))) (PreH13 : (0 <= first)) (PreH14 : (first < count)) (PreH15 : (0 <= position)) (PreH16 : (position <= ((@Znth Z) (first) (lens) (0)))) (PreH17 : (1 <= ((@Znth Z) (first) (lens) (0)))) (PreH18 : (((@Znth Z) (first) (lens) (0)) <= number_width)) (PreH19 : (result_length = ((@Zlength Z) (output)))) (PreH20 : (0 <= result_length)) (PreH21 : ((result_length + (((@Znth Z) (first) (lens) (0)) - position ) ) <= (sum (lens)))) (PreH22 : (((@Zlength (@list Z)) (rows)) = count)) (PreH23 : (((@Zlength Z) (lens)) = count)) (PreH24 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH25 : ((@Forall Z) (Z.le (1)) lens )) (PreH26 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH27 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH29 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH30 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH31 : (FlatRows flat rows count number_width )) (PreH32 : (DPTablePrefix rows lens count state_count choices )) (PreH33 : (BestIndexForMask rows lens count mask first )) (PreH34 : (GreedyOutputPrefix rows lens count mask prior )) (PreH35 : (AppendRowPrefix rows lens prior first position output )),
  (IntArray.full lengths count lens )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "state_count" ) )) # Int  |-> state_count)
  **  ((( &( "mask" ) )) # Int  |-> mask)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "result_length" ) )) # Int  |-> result_length)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full ( &( "best_first" ) ) state_count choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.seg result 0 result_length output )
  **  (IntArray.undef_seg result result_length (sum (lens)) )
|--
  “ ((Z.shiftl 1 first) <= ((2^31) - 1 )) ”
.

Definition concatenating_numbers_dp_safety_wit_32_split_goal_2 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (choices: (@list Z)) (prior: (@list Z)) (output: (@list Z)) (state_count: Z) (mask: Z) (first: Z) (position: Z) (result_length: Z)  (PreH1 : (position >= (Znth first lens 0))) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (((@Zlength Z) (choices)) = state_count)) (PreH12 : (first = ((@Znth Z) (mask) (choices) (0)))) (PreH13 : (0 <= first)) (PreH14 : (first < count)) (PreH15 : (0 <= position)) (PreH16 : (position <= ((@Znth Z) (first) (lens) (0)))) (PreH17 : (1 <= ((@Znth Z) (first) (lens) (0)))) (PreH18 : (((@Znth Z) (first) (lens) (0)) <= number_width)) (PreH19 : (result_length = ((@Zlength Z) (output)))) (PreH20 : (0 <= result_length)) (PreH21 : ((result_length + (((@Znth Z) (first) (lens) (0)) - position ) ) <= (sum (lens)))) (PreH22 : (((@Zlength (@list Z)) (rows)) = count)) (PreH23 : (((@Zlength Z) (lens)) = count)) (PreH24 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH25 : ((@Forall Z) (Z.le (1)) lens )) (PreH26 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH27 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH29 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH30 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH31 : (FlatRows flat rows count number_width )) (PreH32 : (DPTablePrefix rows lens count state_count choices )) (PreH33 : (BestIndexForMask rows lens count mask first )) (PreH34 : (GreedyOutputPrefix rows lens count mask prior )) (PreH35 : (AppendRowPrefix rows lens prior first position output )),
  (IntArray.full lengths count lens )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "state_count" ) )) # Int  |-> state_count)
  **  ((( &( "mask" ) )) # Int  |-> mask)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "result_length" ) )) # Int  |-> result_length)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full ( &( "best_first" ) ) state_count choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.seg result 0 result_length output )
  **  (IntArray.undef_seg result result_length (sum (lens)) )
|--
  “ ((-(2^31)) <= (Z.shiftl 1 first)) ”
.

Definition concatenating_numbers_dp_safety_wit_32_split_goal_3 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (choices: (@list Z)) (prior: (@list Z)) (output: (@list Z)) (state_count: Z) (mask: Z) (first: Z) (position: Z) (result_length: Z)  (PreH1 : (position >= (Znth first lens 0))) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (((@Zlength Z) (choices)) = state_count)) (PreH12 : (first = ((@Znth Z) (mask) (choices) (0)))) (PreH13 : (0 <= first)) (PreH14 : (first < count)) (PreH15 : (0 <= position)) (PreH16 : (position <= ((@Znth Z) (first) (lens) (0)))) (PreH17 : (1 <= ((@Znth Z) (first) (lens) (0)))) (PreH18 : (((@Znth Z) (first) (lens) (0)) <= number_width)) (PreH19 : (result_length = ((@Zlength Z) (output)))) (PreH20 : (0 <= result_length)) (PreH21 : ((result_length + (((@Znth Z) (first) (lens) (0)) - position ) ) <= (sum (lens)))) (PreH22 : (((@Zlength (@list Z)) (rows)) = count)) (PreH23 : (((@Zlength Z) (lens)) = count)) (PreH24 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH25 : ((@Forall Z) (Z.le (1)) lens )) (PreH26 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH27 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH29 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH30 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH31 : (FlatRows flat rows count number_width )) (PreH32 : (DPTablePrefix rows lens count state_count choices )) (PreH33 : (BestIndexForMask rows lens count mask first )) (PreH34 : (GreedyOutputPrefix rows lens count mask prior )) (PreH35 : (AppendRowPrefix rows lens prior first position output )),
  (IntArray.full lengths count lens )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "state_count" ) )) # Int  |-> state_count)
  **  ((( &( "mask" ) )) # Int  |-> mask)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "result_length" ) )) # Int  |-> result_length)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full ( &( "best_first" ) ) state_count choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.seg result 0 result_length output )
  **  (IntArray.undef_seg result result_length (sum (lens)) )
|--
  “ (0 <= 1) ”
.

Definition concatenating_numbers_dp_safety_wit_32_split_goal_4 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (choices: (@list Z)) (prior: (@list Z)) (output: (@list Z)) (state_count: Z) (mask: Z) (first: Z) (position: Z) (result_length: Z)  (PreH1 : (position >= (Znth first lens 0))) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (((@Zlength Z) (choices)) = state_count)) (PreH12 : (first = ((@Znth Z) (mask) (choices) (0)))) (PreH13 : (0 <= first)) (PreH14 : (first < count)) (PreH15 : (0 <= position)) (PreH16 : (position <= ((@Znth Z) (first) (lens) (0)))) (PreH17 : (1 <= ((@Znth Z) (first) (lens) (0)))) (PreH18 : (((@Znth Z) (first) (lens) (0)) <= number_width)) (PreH19 : (result_length = ((@Zlength Z) (output)))) (PreH20 : (0 <= result_length)) (PreH21 : ((result_length + (((@Znth Z) (first) (lens) (0)) - position ) ) <= (sum (lens)))) (PreH22 : (((@Zlength (@list Z)) (rows)) = count)) (PreH23 : (((@Zlength Z) (lens)) = count)) (PreH24 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH25 : ((@Forall Z) (Z.le (1)) lens )) (PreH26 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH27 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH29 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH30 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH31 : (FlatRows flat rows count number_width )) (PreH32 : (DPTablePrefix rows lens count state_count choices )) (PreH33 : (BestIndexForMask rows lens count mask first )) (PreH34 : (GreedyOutputPrefix rows lens count mask prior )) (PreH35 : (AppendRowPrefix rows lens prior first position output )),
  (IntArray.full lengths count lens )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "state_count" ) )) # Int  |-> state_count)
  **  ((( &( "mask" ) )) # Int  |-> mask)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "result_length" ) )) # Int  |-> result_length)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full ( &( "best_first" ) ) state_count choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.seg result 0 result_length output )
  **  (IntArray.undef_seg result result_length (sum (lens)) )
|--
  “ (first <= 31) ”
.

Definition concatenating_numbers_dp_safety_wit_32_split_goal_5 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (choices: (@list Z)) (prior: (@list Z)) (output: (@list Z)) (state_count: Z) (mask: Z) (first: Z) (position: Z) (result_length: Z)  (PreH1 : (position >= (Znth first lens 0))) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (((@Zlength Z) (choices)) = state_count)) (PreH12 : (first = ((@Znth Z) (mask) (choices) (0)))) (PreH13 : (0 <= first)) (PreH14 : (first < count)) (PreH15 : (0 <= position)) (PreH16 : (position <= ((@Znth Z) (first) (lens) (0)))) (PreH17 : (1 <= ((@Znth Z) (first) (lens) (0)))) (PreH18 : (((@Znth Z) (first) (lens) (0)) <= number_width)) (PreH19 : (result_length = ((@Zlength Z) (output)))) (PreH20 : (0 <= result_length)) (PreH21 : ((result_length + (((@Znth Z) (first) (lens) (0)) - position ) ) <= (sum (lens)))) (PreH22 : (((@Zlength (@list Z)) (rows)) = count)) (PreH23 : (((@Zlength Z) (lens)) = count)) (PreH24 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH25 : ((@Forall Z) (Z.le (1)) lens )) (PreH26 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH27 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH29 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH30 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH31 : (FlatRows flat rows count number_width )) (PreH32 : (DPTablePrefix rows lens count state_count choices )) (PreH33 : (BestIndexForMask rows lens count mask first )) (PreH34 : (GreedyOutputPrefix rows lens count mask prior )) (PreH35 : (AppendRowPrefix rows lens prior first position output )),
  (IntArray.full lengths count lens )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "state_count" ) )) # Int  |-> state_count)
  **  ((( &( "mask" ) )) # Int  |-> mask)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "result_length" ) )) # Int  |-> result_length)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full ( &( "best_first" ) ) state_count choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.seg result 0 result_length output )
  **  (IntArray.undef_seg result result_length (sum (lens)) )
|--
  “ (0 <= first) ”
.

Definition concatenating_numbers_dp_safety_wit_33 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (choices: (@list Z)) (prior: (@list Z)) (output: (@list Z)) (state_count: Z) (mask: Z) (first: Z) (position: Z) (result_length: Z)  (PreH1 : (position >= (Znth first lens 0))) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (((@Zlength Z) (choices)) = state_count)) (PreH12 : (first = ((@Znth Z) (mask) (choices) (0)))) (PreH13 : (0 <= first)) (PreH14 : (first < count)) (PreH15 : (0 <= position)) (PreH16 : (position <= ((@Znth Z) (first) (lens) (0)))) (PreH17 : (1 <= ((@Znth Z) (first) (lens) (0)))) (PreH18 : (((@Znth Z) (first) (lens) (0)) <= number_width)) (PreH19 : (result_length = ((@Zlength Z) (output)))) (PreH20 : (0 <= result_length)) (PreH21 : ((result_length + (((@Znth Z) (first) (lens) (0)) - position ) ) <= (sum (lens)))) (PreH22 : (((@Zlength (@list Z)) (rows)) = count)) (PreH23 : (((@Zlength Z) (lens)) = count)) (PreH24 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH25 : ((@Forall Z) (Z.le (1)) lens )) (PreH26 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH27 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH29 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH30 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH31 : (FlatRows flat rows count number_width )) (PreH32 : (DPTablePrefix rows lens count state_count choices )) (PreH33 : (BestIndexForMask rows lens count mask first )) (PreH34 : (GreedyOutputPrefix rows lens count mask prior )) (PreH35 : (AppendRowPrefix rows lens prior first position output )),
  (IntArray.full lengths count lens )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "state_count" ) )) # Int  |-> state_count)
  **  ((( &( "mask" ) )) # Int  |-> mask)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "result_length" ) )) # Int  |-> result_length)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full ( &( "best_first" ) ) state_count choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.seg result 0 result_length output )
  **  (IntArray.undef_seg result result_length (sum (lens)) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition concatenating_numbers_dp_entail_wit_1 :=
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : (2 <= (Z.shiftl (1) (count)))) (PreH6 : ((Z.shiftl (1) (count)) <= 1048576)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (((@Zlength (@list Z)) (rows)) = count)) (PreH10 : (((@Zlength Z) (lens)) = count)) (PreH11 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH12 : ((@Forall Z) (Z.le (1)) lens )) (PreH13 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH14 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH15 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH16 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH17 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH18 : (flat = ((@concat Z) (rows)))) (PreH19 : ((@Forall Z) (Z.ge (1000000000)) (DecimalRowValues (rows) (lens)) )),
  (((( &( "best_first" ) ) + (0 * sizeof(INT)))) # Int  |-> (-1))
  **  (IntArray.undef_seg ( &( "best_first" ) ) 1 1048576 )
  **  (IntArray2.full numbers count number_width rows )
  **  (IntArray.full lengths count lens )
  **  (IntArray.undef_full result (sum (lens)) )
|--
  EX (choices: (@list Z)) ,
  “ ((Z.shiftl 1 count) = (Z.shiftl (1) (count))) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (Z.shiftl 1 count)) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (((@Zlength Z) (lens)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ (FlatRows flat rows count number_width ) ”
  &&  “ (((@Zlength Z) (choices)) = 1) ”
  &&  “ (DPTablePrefix rows lens count 1 choices ) ”
  &&  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.seg ( &( "best_first" ) ) 0 1 choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) 1 (Z.shiftl 1 count) )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.undef_full result (sum (lens)) )
) \/
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z)  (PreH1 : ((-1) <= INT_MAX)) (PreH2 : ((-1) >= INT_MIN)) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (2 <= (Z.shiftl (1) (count)))) (PreH8 : ((Z.shiftl (1) (count)) <= 1048576)) (PreH9 : (1 <= (sum (lens)))) (PreH10 : ((sum (lens)) <= 200)) (PreH11 : (((@Zlength (@list Z)) (rows)) = count)) (PreH12 : (((@Zlength Z) (lens)) = count)) (PreH13 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH14 : ((@Forall Z) (Z.le (1)) lens )) (PreH15 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH16 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH17 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH18 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH19 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH20 : (flat = ((@concat Z) (rows)))) (PreH21 : ((@Forall Z) (Z.ge (1000000000)) (DecimalRowValues (rows) (lens)) )),
  (((( &( "best_first" ) ) + (0 * sizeof(INT)))) # Int  |-> (-1))
  **  (IntArray.undef_seg ( &( "best_first" ) ) 1 1048576 )
  **  (IntArray2.full numbers count number_width rows )
|--
  EX (choices: (@list Z)) ,
  “ ((Z.shiftl 1 count) = (Z.shiftl (1) (count))) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (Z.shiftl 1 count)) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (((@Zlength Z) (lens)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ (FlatRows flat rows count number_width ) ”
  &&  “ (((@Zlength Z) (choices)) = 1) ”
  &&  “ (DPTablePrefix rows lens count 1 choices ) ”
  &&  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.seg ( &( "best_first" ) ) 0 1 choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) 1 (Z.shiftl 1 count) )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
).

Definition concatenating_numbers_dp_entail_wit_2 :=
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (choices: (@list Z)) (state_count: Z) (mask: Z)  (PreH1 : (mask < state_count)) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask <= state_count)) (PreH11 : (((@Zlength (@list Z)) (rows)) = count)) (PreH12 : (((@Zlength Z) (lens)) = count)) (PreH13 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH14 : ((@Forall Z) (Z.le (1)) lens )) (PreH15 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH16 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH17 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH18 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH19 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH20 : (FlatRows flat rows count number_width )) (PreH21 : (((@Zlength Z) (choices)) = mask)) (PreH22 : (DPTablePrefix rows lens count mask choices )),
  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.seg ( &( "best_first" ) ) 0 mask choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) mask state_count )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.undef_full result (sum (lens)) )
|--
  EX (choices_2: (@list Z)) ,
  “ (state_count = (Z.shiftl (1) (count))) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (1 <= mask) ”
  &&  “ (mask < state_count) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= count) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= state_count) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (((@Zlength Z) (lens)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ (FlatRows flat rows count number_width ) ”
  &&  “ (((@Zlength Z) (choices_2)) = mask) ”
  &&  “ (DPTablePrefix rows lens count mask choices_2 ) ”
  &&  “ (BitScanState mask count 0 1 ) ”
  &&  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.seg ( &( "best_first" ) ) 0 mask choices_2 )
  **  (IntArray.undef_seg ( &( "best_first" ) ) mask state_count )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.undef_full result (sum (lens)) )
) \/
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (choices: (@list Z)) (state_count: Z) (mask: Z)  (PreH1 : (mask < state_count)) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask <= state_count)) (PreH11 : (((@Zlength (@list Z)) (rows)) = count)) (PreH12 : (((@Zlength Z) (lens)) = count)) (PreH13 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH14 : ((@Forall Z) (Z.le (1)) lens )) (PreH15 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH16 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH17 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH18 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH19 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH20 : (FlatRows flat rows count number_width )) (PreH21 : (((@Zlength Z) (choices)) = mask)) (PreH22 : (DPTablePrefix rows lens count mask choices )),
  TT && emp 
|--
  “ (BitScanState mask count 0 1 ) ”
  &&  emp
).

Definition concatenating_numbers_dp_entail_wit_2_split_goal_1 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (choices: (@list Z)) (state_count: Z) (mask: Z)  (PreH1 : (mask < state_count)) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask <= state_count)) (PreH11 : (((@Zlength (@list Z)) (rows)) = count)) (PreH12 : (((@Zlength Z) (lens)) = count)) (PreH13 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH14 : ((@Forall Z) (Z.le (1)) lens )) (PreH15 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH16 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH17 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH18 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH19 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH20 : (FlatRows flat rows count number_width )) (PreH21 : (((@Zlength Z) (choices)) = mask)) (PreH22 : (DPTablePrefix rows lens count mask choices )),
  (BitScanState mask count 0 1 )
.

Definition concatenating_numbers_dp_entail_wit_3 :=
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (choices: (@list Z)) (state_count: Z) (mask: Z) (bit: Z) (bit_value: Z)  (PreH1 : ((Z.land mask bit_value) = 0)) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (0 <= bit)) (PreH12 : (bit <= count)) (PreH13 : (1 <= bit_value)) (PreH14 : (bit_value <= state_count)) (PreH15 : (((@Zlength (@list Z)) (rows)) = count)) (PreH16 : (((@Zlength Z) (lens)) = count)) (PreH17 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH18 : ((@Forall Z) (Z.le (1)) lens )) (PreH19 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH21 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH22 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH23 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH24 : (FlatRows flat rows count number_width )) (PreH25 : (((@Zlength Z) (choices)) = mask)) (PreH26 : (DPTablePrefix rows lens count mask choices )) (PreH27 : (BitScanState mask count bit bit_value )),
  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.seg ( &( "best_first" ) ) 0 mask choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) mask state_count )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.undef_full result (sum (lens)) )
|--
  EX (choices_2: (@list Z)) ,
  “ (state_count = (Z.shiftl (1) (count))) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (1 <= mask) ”
  &&  “ (mask < state_count) ”
  &&  “ (0 <= (bit + 1 )) ”
  &&  “ ((bit + 1 ) <= count) ”
  &&  “ (1 <= (Z.shiftl bit_value 1)) ”
  &&  “ ((Z.shiftl bit_value 1) <= state_count) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (((@Zlength Z) (lens)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ (FlatRows flat rows count number_width ) ”
  &&  “ (((@Zlength Z) (choices_2)) = mask) ”
  &&  “ (DPTablePrefix rows lens count mask choices_2 ) ”
  &&  “ (BitScanState mask count (bit + 1 ) (Z.shiftl bit_value 1) ) ”
  &&  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.seg ( &( "best_first" ) ) 0 mask choices_2 )
  **  (IntArray.undef_seg ( &( "best_first" ) ) mask state_count )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.undef_full result (sum (lens)) )
) \/
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (choices: (@list Z)) (state_count: Z) (mask: Z) (bit: Z) (bit_value: Z)  (PreH1 : ((Z.land mask bit_value) = 0)) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (0 <= bit)) (PreH12 : (bit <= count)) (PreH13 : (1 <= bit_value)) (PreH14 : (bit_value <= state_count)) (PreH15 : (((@Zlength (@list Z)) (rows)) = count)) (PreH16 : (((@Zlength Z) (lens)) = count)) (PreH17 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH18 : ((@Forall Z) (Z.le (1)) lens )) (PreH19 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH21 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH22 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH23 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH24 : (FlatRows flat rows count number_width )) (PreH25 : (((@Zlength Z) (choices)) = mask)) (PreH26 : (DPTablePrefix rows lens count mask choices )) (PreH27 : (BitScanState mask count bit bit_value )),
  TT && emp 
|--
  “ (BitScanState mask count (bit + 1 ) (Z.shiftl bit_value 1) ) ”
  &&  “ ((Z.shiftl bit_value 1) <= state_count) ”
  &&  “ (1 <= (Z.shiftl bit_value 1)) ”
  &&  “ ((bit + 1 ) <= count) ”
  &&  emp
).

Definition concatenating_numbers_dp_entail_wit_3_split_goal_1 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (choices: (@list Z)) (state_count: Z) (mask: Z) (bit: Z) (bit_value: Z)  (PreH1 : ((Z.land mask bit_value) = 0)) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (0 <= bit)) (PreH12 : (bit <= count)) (PreH13 : (1 <= bit_value)) (PreH14 : (bit_value <= state_count)) (PreH15 : (((@Zlength (@list Z)) (rows)) = count)) (PreH16 : (((@Zlength Z) (lens)) = count)) (PreH17 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH18 : ((@Forall Z) (Z.le (1)) lens )) (PreH19 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH21 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH22 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH23 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH24 : (FlatRows flat rows count number_width )) (PreH25 : (((@Zlength Z) (choices)) = mask)) (PreH26 : (DPTablePrefix rows lens count mask choices )) (PreH27 : (BitScanState mask count bit bit_value )),
  (BitScanState mask count (bit + 1 ) (Z.shiftl bit_value 1) )
.

Definition concatenating_numbers_dp_entail_wit_3_split_goal_2 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (choices: (@list Z)) (state_count: Z) (mask: Z) (bit: Z) (bit_value: Z)  (PreH1 : ((Z.land mask bit_value) = 0)) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (0 <= bit)) (PreH12 : (bit <= count)) (PreH13 : (1 <= bit_value)) (PreH14 : (bit_value <= state_count)) (PreH15 : (((@Zlength (@list Z)) (rows)) = count)) (PreH16 : (((@Zlength Z) (lens)) = count)) (PreH17 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH18 : ((@Forall Z) (Z.le (1)) lens )) (PreH19 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH21 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH22 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH23 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH24 : (FlatRows flat rows count number_width )) (PreH25 : (((@Zlength Z) (choices)) = mask)) (PreH26 : (DPTablePrefix rows lens count mask choices )) (PreH27 : (BitScanState mask count bit bit_value )),
  ((Z.shiftl bit_value 1) <= state_count)
.

Definition concatenating_numbers_dp_entail_wit_3_split_goal_3 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (choices: (@list Z)) (state_count: Z) (mask: Z) (bit: Z) (bit_value: Z)  (PreH1 : ((Z.land mask bit_value) = 0)) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (0 <= bit)) (PreH12 : (bit <= count)) (PreH13 : (1 <= bit_value)) (PreH14 : (bit_value <= state_count)) (PreH15 : (((@Zlength (@list Z)) (rows)) = count)) (PreH16 : (((@Zlength Z) (lens)) = count)) (PreH17 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH18 : ((@Forall Z) (Z.le (1)) lens )) (PreH19 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH21 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH22 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH23 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH24 : (FlatRows flat rows count number_width )) (PreH25 : (((@Zlength Z) (choices)) = mask)) (PreH26 : (DPTablePrefix rows lens count mask choices )) (PreH27 : (BitScanState mask count bit bit_value )),
  (1 <= (Z.shiftl bit_value 1))
.

Definition concatenating_numbers_dp_entail_wit_3_split_goal_4 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (choices: (@list Z)) (state_count: Z) (mask: Z) (bit: Z) (bit_value: Z)  (PreH1 : ((Z.land mask bit_value) = 0)) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (0 <= bit)) (PreH12 : (bit <= count)) (PreH13 : (1 <= bit_value)) (PreH14 : (bit_value <= state_count)) (PreH15 : (((@Zlength (@list Z)) (rows)) = count)) (PreH16 : (((@Zlength Z) (lens)) = count)) (PreH17 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH18 : ((@Forall Z) (Z.le (1)) lens )) (PreH19 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH21 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH22 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH23 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH24 : (FlatRows flat rows count number_width )) (PreH25 : (((@Zlength Z) (choices)) = mask)) (PreH26 : (DPTablePrefix rows lens count mask choices )) (PreH27 : (BitScanState mask count bit bit_value )),
  ((bit + 1 ) <= count)
.

Definition concatenating_numbers_dp_entail_wit_4 :=
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (choices: (@list Z)) (state_count: Z) (mask: Z) (bit: Z) (bit_value: Z)  (PreH1 : ((Z.land mask bit_value) <> 0)) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (0 <= bit)) (PreH12 : (bit <= count)) (PreH13 : (1 <= bit_value)) (PreH14 : (bit_value <= state_count)) (PreH15 : (((@Zlength (@list Z)) (rows)) = count)) (PreH16 : (((@Zlength Z) (lens)) = count)) (PreH17 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH18 : ((@Forall Z) (Z.le (1)) lens )) (PreH19 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH21 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH22 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH23 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH24 : (FlatRows flat rows count number_width )) (PreH25 : (((@Zlength Z) (choices)) = mask)) (PreH26 : (DPTablePrefix rows lens count mask choices )) (PreH27 : (BitScanState mask count bit bit_value )),
  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.seg ( &( "best_first" ) ) 0 mask choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) mask state_count )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.undef_full result (sum (lens)) )
|--
  EX (choices_2: (@list Z)) ,
  “ (state_count = (Z.shiftl (1) (count))) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (1 <= mask) ”
  &&  “ (mask < state_count) ”
  &&  “ (0 <= bit) ”
  &&  “ (bit < count) ”
  &&  “ (1 <= bit_value) ”
  &&  “ (bit_value < state_count) ”
  &&  “ (0 <= (Z.lxor mask bit_value)) ”
  &&  “ ((Z.lxor mask bit_value) < mask) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (((@Zlength Z) (lens)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ (FlatRows flat rows count number_width ) ”
  &&  “ (((@Zlength Z) (choices_2)) = mask) ”
  &&  “ (DPTablePrefix rows lens count mask choices_2 ) ”
  &&  “ (SelectedBitState mask count bit bit_value (Z.lxor mask bit_value) ) ”
  &&  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.seg ( &( "best_first" ) ) 0 mask choices_2 )
  **  (IntArray.undef_seg ( &( "best_first" ) ) mask state_count )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.undef_full result (sum (lens)) )
) \/
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (choices: (@list Z)) (state_count: Z) (mask: Z) (bit: Z) (bit_value: Z)  (PreH1 : ((Z.land mask bit_value) <> 0)) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (0 <= bit)) (PreH12 : (bit <= count)) (PreH13 : (1 <= bit_value)) (PreH14 : (bit_value <= state_count)) (PreH15 : (((@Zlength (@list Z)) (rows)) = count)) (PreH16 : (((@Zlength Z) (lens)) = count)) (PreH17 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH18 : ((@Forall Z) (Z.le (1)) lens )) (PreH19 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH21 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH22 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH23 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH24 : (FlatRows flat rows count number_width )) (PreH25 : (((@Zlength Z) (choices)) = mask)) (PreH26 : (DPTablePrefix rows lens count mask choices )) (PreH27 : (BitScanState mask count bit bit_value )),
  TT && emp 
|--
  “ (SelectedBitState mask count bit bit_value (Z.lxor mask bit_value) ) ”
  &&  “ ((Z.lxor mask bit_value) < mask) ”
  &&  “ (0 <= (Z.lxor mask bit_value)) ”
  &&  “ (bit_value < state_count) ”
  &&  “ (bit < count) ”
  &&  emp
).

Definition concatenating_numbers_dp_entail_wit_4_split_goal_1 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (choices: (@list Z)) (state_count: Z) (mask: Z) (bit: Z) (bit_value: Z)  (PreH1 : ((Z.land mask bit_value) <> 0)) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (0 <= bit)) (PreH12 : (bit <= count)) (PreH13 : (1 <= bit_value)) (PreH14 : (bit_value <= state_count)) (PreH15 : (((@Zlength (@list Z)) (rows)) = count)) (PreH16 : (((@Zlength Z) (lens)) = count)) (PreH17 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH18 : ((@Forall Z) (Z.le (1)) lens )) (PreH19 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH21 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH22 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH23 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH24 : (FlatRows flat rows count number_width )) (PreH25 : (((@Zlength Z) (choices)) = mask)) (PreH26 : (DPTablePrefix rows lens count mask choices )) (PreH27 : (BitScanState mask count bit bit_value )),
  (SelectedBitState mask count bit bit_value (Z.lxor mask bit_value) )
.

Definition concatenating_numbers_dp_entail_wit_4_split_goal_2 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (choices: (@list Z)) (state_count: Z) (mask: Z) (bit: Z) (bit_value: Z)  (PreH1 : ((Z.land mask bit_value) <> 0)) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (0 <= bit)) (PreH12 : (bit <= count)) (PreH13 : (1 <= bit_value)) (PreH14 : (bit_value <= state_count)) (PreH15 : (((@Zlength (@list Z)) (rows)) = count)) (PreH16 : (((@Zlength Z) (lens)) = count)) (PreH17 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH18 : ((@Forall Z) (Z.le (1)) lens )) (PreH19 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH21 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH22 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH23 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH24 : (FlatRows flat rows count number_width )) (PreH25 : (((@Zlength Z) (choices)) = mask)) (PreH26 : (DPTablePrefix rows lens count mask choices )) (PreH27 : (BitScanState mask count bit bit_value )),
  ((Z.lxor mask bit_value) < mask)
.

Definition concatenating_numbers_dp_entail_wit_4_split_goal_3 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (choices: (@list Z)) (state_count: Z) (mask: Z) (bit: Z) (bit_value: Z)  (PreH1 : ((Z.land mask bit_value) <> 0)) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (0 <= bit)) (PreH12 : (bit <= count)) (PreH13 : (1 <= bit_value)) (PreH14 : (bit_value <= state_count)) (PreH15 : (((@Zlength (@list Z)) (rows)) = count)) (PreH16 : (((@Zlength Z) (lens)) = count)) (PreH17 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH18 : ((@Forall Z) (Z.le (1)) lens )) (PreH19 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH21 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH22 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH23 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH24 : (FlatRows flat rows count number_width )) (PreH25 : (((@Zlength Z) (choices)) = mask)) (PreH26 : (DPTablePrefix rows lens count mask choices )) (PreH27 : (BitScanState mask count bit bit_value )),
  (0 <= (Z.lxor mask bit_value))
.

Definition concatenating_numbers_dp_entail_wit_4_split_goal_4 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (choices: (@list Z)) (state_count: Z) (mask: Z) (bit: Z) (bit_value: Z)  (PreH1 : ((Z.land mask bit_value) <> 0)) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (0 <= bit)) (PreH12 : (bit <= count)) (PreH13 : (1 <= bit_value)) (PreH14 : (bit_value <= state_count)) (PreH15 : (((@Zlength (@list Z)) (rows)) = count)) (PreH16 : (((@Zlength Z) (lens)) = count)) (PreH17 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH18 : ((@Forall Z) (Z.le (1)) lens )) (PreH19 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH21 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH22 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH23 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH24 : (FlatRows flat rows count number_width )) (PreH25 : (((@Zlength Z) (choices)) = mask)) (PreH26 : (DPTablePrefix rows lens count mask choices )) (PreH27 : (BitScanState mask count bit bit_value )),
  (bit_value < state_count)
.

Definition concatenating_numbers_dp_entail_wit_4_split_goal_5 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (choices: (@list Z)) (state_count: Z) (mask: Z) (bit: Z) (bit_value: Z)  (PreH1 : ((Z.land mask bit_value) <> 0)) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (0 <= bit)) (PreH12 : (bit <= count)) (PreH13 : (1 <= bit_value)) (PreH14 : (bit_value <= state_count)) (PreH15 : (((@Zlength (@list Z)) (rows)) = count)) (PreH16 : (((@Zlength Z) (lens)) = count)) (PreH17 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH18 : ((@Forall Z) (Z.le (1)) lens )) (PreH19 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH21 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH22 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH23 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH24 : (FlatRows flat rows count number_width )) (PreH25 : (((@Zlength Z) (choices)) = mask)) (PreH26 : (DPTablePrefix rows lens count mask choices )) (PreH27 : (BitScanState mask count bit bit_value )),
  (bit < count)
.

Definition concatenating_numbers_dp_entail_wit_5 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (choices: (@list Z)) (state_count: Z) (mask: Z) (bit: Z) (bit_value: Z) (rest: Z)  (PreH1 : (state_count = (Z.shiftl (1) (count)))) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (1 <= (sum (lens)))) (PreH7 : ((sum (lens)) <= 200)) (PreH8 : (1 <= mask)) (PreH9 : (mask < state_count)) (PreH10 : (0 <= bit)) (PreH11 : (bit < count)) (PreH12 : (1 <= bit_value)) (PreH13 : (bit_value < state_count)) (PreH14 : (0 <= rest)) (PreH15 : (rest < mask)) (PreH16 : (((@Zlength (@list Z)) (rows)) = count)) (PreH17 : (((@Zlength Z) (lens)) = count)) (PreH18 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH19 : ((@Forall Z) (Z.le (1)) lens )) (PreH20 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH21 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH22 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH23 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH24 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH25 : (FlatRows flat rows count number_width )) (PreH26 : (((@Zlength Z) (choices)) = mask)) (PreH27 : (DPTablePrefix rows lens count mask choices )) (PreH28 : (SelectedBitState mask count bit bit_value rest )),
  (IntArray.seg ( &( "best_first" ) ) 0 mask choices )
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.undef_seg ( &( "best_first" ) ) mask state_count )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.undef_full result (sum (lens)) )
|--
  (EX (choices_2: (@list Z)) ,
  “ (state_count = (Z.shiftl (1) (count))) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (1 <= mask) ”
  &&  “ (mask < state_count) ”
  &&  “ (0 <= bit) ”
  &&  “ (bit < count) ”
  &&  “ (0 <= rest) ”
  &&  “ (rest < mask) ”
  &&  “ (((@Zlength Z) (choices_2)) = mask) ”
  &&  “ ((Znth (rest - 0 ) choices 0) = ((@Znth Z) (rest) (choices_2) (0))) ”
  &&  “ (rest = 0) ”
  &&  “ ((Znth (rest - 0 ) choices 0) = (-1)) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (((@Zlength Z) (lens)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ (FlatRows flat rows count number_width ) ”
  &&  “ (DPTablePrefix rows lens count mask choices_2 ) ”
  &&  “ (SelectedBitState mask count bit bit_value rest ) ”
  &&  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.seg ( &( "best_first" ) ) 0 mask choices_2 )
  **  (IntArray.undef_seg ( &( "best_first" ) ) mask state_count )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.undef_full result (sum (lens)) ))
  ||
  (EX (choices_3: (@list Z)) ,
  “ (state_count = (Z.shiftl (1) (count))) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (1 <= mask) ”
  &&  “ (mask < state_count) ”
  &&  “ (0 <= bit) ”
  &&  “ (bit < count) ”
  &&  “ (0 <= rest) ”
  &&  “ (rest < mask) ”
  &&  “ (((@Zlength Z) (choices_3)) = mask) ”
  &&  “ ((Znth (rest - 0 ) choices 0) = ((@Znth Z) (rest) (choices_3) (0))) ”
  &&  “ (1 <= rest) ”
  &&  “ (0 <= (Znth (rest - 0 ) choices 0)) ”
  &&  “ ((Znth (rest - 0 ) choices 0) < count) ”
  &&  “ (BestIndexForMask rows lens count rest (Znth (rest - 0 ) choices 0) ) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (((@Zlength Z) (lens)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ (FlatRows flat rows count number_width ) ”
  &&  “ (DPTablePrefix rows lens count mask choices_3 ) ”
  &&  “ (SelectedBitState mask count bit bit_value rest ) ”
  &&  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.seg ( &( "best_first" ) ) 0 mask choices_3 )
  **  (IntArray.undef_seg ( &( "best_first" ) ) mask state_count )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.undef_full result (sum (lens)) ))
.

Definition concatenating_numbers_dp_entail_wit_6_1 :=
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (choices: (@list Z)) (state_count: Z) (mask: Z) (bit: Z) (rest: Z) (previous_best: Z) (bit_value: Z)  (PreH1 : (previous_best < 0)) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (0 <= bit)) (PreH12 : (bit < count)) (PreH13 : (0 <= rest)) (PreH14 : (rest < mask)) (PreH15 : (((@Zlength Z) (choices)) = mask)) (PreH16 : (previous_best = ((@Znth Z) (rest) (choices) (0)))) (PreH17 : (rest = 0)) (PreH18 : (previous_best = (-1))) (PreH19 : (((@Zlength (@list Z)) (rows)) = count)) (PreH20 : (((@Zlength Z) (lens)) = count)) (PreH21 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH22 : ((@Forall Z) (Z.le (1)) lens )) (PreH23 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH24 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH25 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH26 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH27 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH28 : (FlatRows flat rows count number_width )) (PreH29 : (DPTablePrefix rows lens count mask choices )) (PreH30 : (SelectedBitState mask count bit bit_value rest )),
  (IntArray.seg ( &( "best_first" ) ) 0 (mask + 1 ) ((@app Z) (choices) (((@cons Z) (bit) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (mask + 1 ) state_count )
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "rest" ) )) # Int  |-> rest)
  **  ((( &( "previous_best" ) )) # Int  |-> previous_best)
  **  ((( &( "bit_value" ) )) # Int  |-> bit_value)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.undef_full result (sum (lens)) )
|--
  EX (choices_2: (@list Z)) ,
  “ (state_count = (Z.shiftl (1) (count))) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (1 <= mask) ”
  &&  “ (mask < state_count) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (((@Zlength Z) (lens)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ (FlatRows flat rows count number_width ) ”
  &&  “ (((@Zlength Z) (choices_2)) = (mask + 1 )) ”
  &&  “ (DPTablePrefix rows lens count (mask + 1 ) choices_2 ) ”
  &&  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.seg ( &( "best_first" ) ) 0 (mask + 1 ) choices_2 )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (mask + 1 ) state_count )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.undef_full result (sum (lens)) )
  **  ((( &( "bit" ) )) # Int  |->_)
  **  ((( &( "bit_value" ) )) # Int  |->_)
  **  ((( &( "rest" ) )) # Int  |->_)
  **  ((( &( "previous_best" ) )) # Int  |->_)
) \/
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (choices: (@list Z)) (state_count: Z) (mask: Z) (bit: Z) (rest: Z) (previous_best: Z) (bit_value: Z)  (PreH1 : (previous_best < 0)) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (0 <= bit)) (PreH12 : (bit < count)) (PreH13 : (0 <= rest)) (PreH14 : (rest < mask)) (PreH15 : (((@Zlength Z) (choices)) = mask)) (PreH16 : (previous_best = ((@Znth Z) (rest) (choices) (0)))) (PreH17 : (rest = 0)) (PreH18 : (previous_best = (-1))) (PreH19 : (((@Zlength (@list Z)) (rows)) = count)) (PreH20 : (((@Zlength Z) (lens)) = count)) (PreH21 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH22 : ((@Forall Z) (Z.le (1)) lens )) (PreH23 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH24 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH25 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH26 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH27 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH28 : (FlatRows flat rows count number_width )) (PreH29 : (DPTablePrefix rows lens count mask choices )) (PreH30 : (SelectedBitState mask count bit bit_value rest )),
  TT && emp 
|--
  “ (DPTablePrefix rows lens count (mask + 1 ) ((@app Z) (choices) (((@cons Z) (bit) ((@nil Z))))) ) ”
  &&  “ (((@Zlength Z) (((@app Z) (choices) (((@cons Z) (bit) ((@nil Z))))))) = (mask + 1 )) ”
  &&  emp
).

Definition concatenating_numbers_dp_entail_wit_6_1_split_goal_1 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (choices: (@list Z)) (state_count: Z) (mask: Z) (bit: Z) (rest: Z) (previous_best: Z) (bit_value: Z)  (PreH1 : (previous_best < 0)) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (0 <= bit)) (PreH12 : (bit < count)) (PreH13 : (0 <= rest)) (PreH14 : (rest < mask)) (PreH15 : (((@Zlength Z) (choices)) = mask)) (PreH16 : (previous_best = ((@Znth Z) (rest) (choices) (0)))) (PreH17 : (rest = 0)) (PreH18 : (previous_best = (-1))) (PreH19 : (((@Zlength (@list Z)) (rows)) = count)) (PreH20 : (((@Zlength Z) (lens)) = count)) (PreH21 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH22 : ((@Forall Z) (Z.le (1)) lens )) (PreH23 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH24 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH25 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH26 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH27 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH28 : (FlatRows flat rows count number_width )) (PreH29 : (DPTablePrefix rows lens count mask choices )) (PreH30 : (SelectedBitState mask count bit bit_value rest )),
  (DPTablePrefix rows lens count (mask + 1 ) ((@app Z) (choices) (((@cons Z) (bit) ((@nil Z))))) )
.

Definition concatenating_numbers_dp_entail_wit_6_1_split_goal_2 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (choices: (@list Z)) (state_count: Z) (mask: Z) (bit: Z) (rest: Z) (previous_best: Z) (bit_value: Z)  (PreH1 : (previous_best < 0)) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (0 <= bit)) (PreH12 : (bit < count)) (PreH13 : (0 <= rest)) (PreH14 : (rest < mask)) (PreH15 : (((@Zlength Z) (choices)) = mask)) (PreH16 : (previous_best = ((@Znth Z) (rest) (choices) (0)))) (PreH17 : (rest = 0)) (PreH18 : (previous_best = (-1))) (PreH19 : (((@Zlength (@list Z)) (rows)) = count)) (PreH20 : (((@Zlength Z) (lens)) = count)) (PreH21 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH22 : ((@Forall Z) (Z.le (1)) lens )) (PreH23 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH24 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH25 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH26 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH27 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH28 : (FlatRows flat rows count number_width )) (PreH29 : (DPTablePrefix rows lens count mask choices )) (PreH30 : (SelectedBitState mask count bit bit_value rest )),
  (((@Zlength Z) (((@app Z) (choices) (((@cons Z) (bit) ((@nil Z))))))) = (mask + 1 ))
.

Definition concatenating_numbers_dp_entail_wit_6_2 :=
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (choices: (@list Z)) (state_count: Z) (mask: Z) (bit: Z) (rest: Z) (previous_best: Z) (bit_value: Z) (retval: Z)  (PreH1 : (retval > 0)) (PreH2 : (ConcatCompareSignOutcome rows lens bit previous_best retval )) (PreH3 : (previous_best >= 0)) (PreH4 : (state_count = (Z.shiftl (1) (count)))) (PreH5 : (1 <= count)) (PreH6 : (count <= 20)) (PreH7 : (1 <= number_width)) (PreH8 : (number_width <= 10)) (PreH9 : (1 <= (sum (lens)))) (PreH10 : ((sum (lens)) <= 200)) (PreH11 : (1 <= mask)) (PreH12 : (mask < state_count)) (PreH13 : (0 <= bit)) (PreH14 : (bit < count)) (PreH15 : (0 <= rest)) (PreH16 : (rest < mask)) (PreH17 : (((@Zlength Z) (choices)) = mask)) (PreH18 : (previous_best = ((@Znth Z) (rest) (choices) (0)))) (PreH19 : (1 <= rest)) (PreH20 : (0 <= previous_best)) (PreH21 : (previous_best < count)) (PreH22 : (BestIndexForMask rows lens count rest previous_best )) (PreH23 : (((@Zlength (@list Z)) (rows)) = count)) (PreH24 : (((@Zlength Z) (lens)) = count)) (PreH25 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH26 : ((@Forall Z) (Z.le (1)) lens )) (PreH27 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH28 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH29 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH30 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH31 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH32 : (FlatRows flat rows count number_width )) (PreH33 : (DPTablePrefix rows lens count mask choices )) (PreH34 : (SelectedBitState mask count bit bit_value rest )),
  (IntArray.seg ( &( "best_first" ) ) 0 (mask + 1 ) ((@app Z) (choices) (((@cons Z) (bit) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (mask + 1 ) state_count )
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "rest" ) )) # Int  |-> rest)
  **  ((( &( "previous_best" ) )) # Int  |-> previous_best)
  **  ((( &( "bit_value" ) )) # Int  |-> bit_value)
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.undef_full result (sum (lens)) )
|--
  EX (choices_2: (@list Z)) ,
  “ (state_count = (Z.shiftl (1) (count))) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (1 <= mask) ”
  &&  “ (mask < state_count) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (((@Zlength Z) (lens)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ (FlatRows flat rows count number_width ) ”
  &&  “ (((@Zlength Z) (choices_2)) = (mask + 1 )) ”
  &&  “ (DPTablePrefix rows lens count (mask + 1 ) choices_2 ) ”
  &&  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.seg ( &( "best_first" ) ) 0 (mask + 1 ) choices_2 )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (mask + 1 ) state_count )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.undef_full result (sum (lens)) )
  **  ((( &( "bit" ) )) # Int  |->_)
  **  ((( &( "bit_value" ) )) # Int  |->_)
  **  ((( &( "rest" ) )) # Int  |->_)
  **  ((( &( "previous_best" ) )) # Int  |->_)
) \/
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (choices: (@list Z)) (state_count: Z) (mask: Z) (bit: Z) (rest: Z) (previous_best: Z) (bit_value: Z) (retval: Z)  (PreH1 : (retval > 0)) (PreH2 : (ConcatCompareSignOutcome rows lens bit previous_best retval )) (PreH3 : (previous_best >= 0)) (PreH4 : (state_count = (Z.shiftl (1) (count)))) (PreH5 : (1 <= count)) (PreH6 : (count <= 20)) (PreH7 : (1 <= number_width)) (PreH8 : (number_width <= 10)) (PreH9 : (1 <= (sum (lens)))) (PreH10 : ((sum (lens)) <= 200)) (PreH11 : (1 <= mask)) (PreH12 : (mask < state_count)) (PreH13 : (0 <= bit)) (PreH14 : (bit < count)) (PreH15 : (0 <= rest)) (PreH16 : (rest < mask)) (PreH17 : (((@Zlength Z) (choices)) = mask)) (PreH18 : (previous_best = ((@Znth Z) (rest) (choices) (0)))) (PreH19 : (1 <= rest)) (PreH20 : (0 <= previous_best)) (PreH21 : (previous_best < count)) (PreH22 : (BestIndexForMask rows lens count rest previous_best )) (PreH23 : (((@Zlength (@list Z)) (rows)) = count)) (PreH24 : (((@Zlength Z) (lens)) = count)) (PreH25 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH26 : ((@Forall Z) (Z.le (1)) lens )) (PreH27 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH28 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH29 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH30 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH31 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH32 : (FlatRows flat rows count number_width )) (PreH33 : (DPTablePrefix rows lens count mask choices )) (PreH34 : (SelectedBitState mask count bit bit_value rest )),
  TT && emp 
|--
  “ (DPTablePrefix rows lens count (mask + 1 ) ((@app Z) (choices) (((@cons Z) (bit) ((@nil Z))))) ) ”
  &&  “ (((@Zlength Z) (((@app Z) (choices) (((@cons Z) (bit) ((@nil Z))))))) = (mask + 1 )) ”
  &&  emp
).

Definition concatenating_numbers_dp_entail_wit_6_2_split_goal_1 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (choices: (@list Z)) (state_count: Z) (mask: Z) (bit: Z) (rest: Z) (previous_best: Z) (bit_value: Z) (retval: Z)  (PreH1 : (retval > 0)) (PreH2 : (ConcatCompareSignOutcome rows lens bit previous_best retval )) (PreH3 : (previous_best >= 0)) (PreH4 : (state_count = (Z.shiftl (1) (count)))) (PreH5 : (1 <= count)) (PreH6 : (count <= 20)) (PreH7 : (1 <= number_width)) (PreH8 : (number_width <= 10)) (PreH9 : (1 <= (sum (lens)))) (PreH10 : ((sum (lens)) <= 200)) (PreH11 : (1 <= mask)) (PreH12 : (mask < state_count)) (PreH13 : (0 <= bit)) (PreH14 : (bit < count)) (PreH15 : (0 <= rest)) (PreH16 : (rest < mask)) (PreH17 : (((@Zlength Z) (choices)) = mask)) (PreH18 : (previous_best = ((@Znth Z) (rest) (choices) (0)))) (PreH19 : (1 <= rest)) (PreH20 : (0 <= previous_best)) (PreH21 : (previous_best < count)) (PreH22 : (BestIndexForMask rows lens count rest previous_best )) (PreH23 : (((@Zlength (@list Z)) (rows)) = count)) (PreH24 : (((@Zlength Z) (lens)) = count)) (PreH25 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH26 : ((@Forall Z) (Z.le (1)) lens )) (PreH27 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH28 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH29 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH30 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH31 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH32 : (FlatRows flat rows count number_width )) (PreH33 : (DPTablePrefix rows lens count mask choices )) (PreH34 : (SelectedBitState mask count bit bit_value rest )),
  (DPTablePrefix rows lens count (mask + 1 ) ((@app Z) (choices) (((@cons Z) (bit) ((@nil Z))))) )
.

Definition concatenating_numbers_dp_entail_wit_6_2_split_goal_2 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (choices: (@list Z)) (state_count: Z) (mask: Z) (bit: Z) (rest: Z) (previous_best: Z) (bit_value: Z) (retval: Z)  (PreH1 : (retval > 0)) (PreH2 : (ConcatCompareSignOutcome rows lens bit previous_best retval )) (PreH3 : (previous_best >= 0)) (PreH4 : (state_count = (Z.shiftl (1) (count)))) (PreH5 : (1 <= count)) (PreH6 : (count <= 20)) (PreH7 : (1 <= number_width)) (PreH8 : (number_width <= 10)) (PreH9 : (1 <= (sum (lens)))) (PreH10 : ((sum (lens)) <= 200)) (PreH11 : (1 <= mask)) (PreH12 : (mask < state_count)) (PreH13 : (0 <= bit)) (PreH14 : (bit < count)) (PreH15 : (0 <= rest)) (PreH16 : (rest < mask)) (PreH17 : (((@Zlength Z) (choices)) = mask)) (PreH18 : (previous_best = ((@Znth Z) (rest) (choices) (0)))) (PreH19 : (1 <= rest)) (PreH20 : (0 <= previous_best)) (PreH21 : (previous_best < count)) (PreH22 : (BestIndexForMask rows lens count rest previous_best )) (PreH23 : (((@Zlength (@list Z)) (rows)) = count)) (PreH24 : (((@Zlength Z) (lens)) = count)) (PreH25 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH26 : ((@Forall Z) (Z.le (1)) lens )) (PreH27 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH28 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH29 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH30 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH31 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH32 : (FlatRows flat rows count number_width )) (PreH33 : (DPTablePrefix rows lens count mask choices )) (PreH34 : (SelectedBitState mask count bit bit_value rest )),
  (((@Zlength Z) (((@app Z) (choices) (((@cons Z) (bit) ((@nil Z))))))) = (mask + 1 ))
.

Definition concatenating_numbers_dp_entail_wit_6_3 :=
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (choices: (@list Z)) (state_count: Z) (mask: Z) (bit: Z) (rest: Z) (previous_best: Z) (bit_value: Z) (retval: Z)  (PreH1 : (retval <= 0)) (PreH2 : (ConcatCompareSignOutcome rows lens bit previous_best retval )) (PreH3 : (previous_best >= 0)) (PreH4 : (state_count = (Z.shiftl (1) (count)))) (PreH5 : (1 <= count)) (PreH6 : (count <= 20)) (PreH7 : (1 <= number_width)) (PreH8 : (number_width <= 10)) (PreH9 : (1 <= (sum (lens)))) (PreH10 : ((sum (lens)) <= 200)) (PreH11 : (1 <= mask)) (PreH12 : (mask < state_count)) (PreH13 : (0 <= bit)) (PreH14 : (bit < count)) (PreH15 : (0 <= rest)) (PreH16 : (rest < mask)) (PreH17 : (((@Zlength Z) (choices)) = mask)) (PreH18 : (previous_best = ((@Znth Z) (rest) (choices) (0)))) (PreH19 : (1 <= rest)) (PreH20 : (0 <= previous_best)) (PreH21 : (previous_best < count)) (PreH22 : (BestIndexForMask rows lens count rest previous_best )) (PreH23 : (((@Zlength (@list Z)) (rows)) = count)) (PreH24 : (((@Zlength Z) (lens)) = count)) (PreH25 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH26 : ((@Forall Z) (Z.le (1)) lens )) (PreH27 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH28 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH29 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH30 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH31 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH32 : (FlatRows flat rows count number_width )) (PreH33 : (DPTablePrefix rows lens count mask choices )) (PreH34 : (SelectedBitState mask count bit bit_value rest )),
  (IntArray.seg ( &( "best_first" ) ) 0 (mask + 1 ) ((@app Z) (choices) (((@cons Z) (previous_best) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (mask + 1 ) state_count )
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "rest" ) )) # Int  |-> rest)
  **  ((( &( "previous_best" ) )) # Int  |-> previous_best)
  **  ((( &( "bit_value" ) )) # Int  |-> bit_value)
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.undef_full result (sum (lens)) )
|--
  EX (choices_2: (@list Z)) ,
  “ (state_count = (Z.shiftl (1) (count))) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (1 <= mask) ”
  &&  “ (mask < state_count) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (((@Zlength Z) (lens)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ (FlatRows flat rows count number_width ) ”
  &&  “ (((@Zlength Z) (choices_2)) = (mask + 1 )) ”
  &&  “ (DPTablePrefix rows lens count (mask + 1 ) choices_2 ) ”
  &&  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.seg ( &( "best_first" ) ) 0 (mask + 1 ) choices_2 )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (mask + 1 ) state_count )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.undef_full result (sum (lens)) )
  **  ((( &( "bit" ) )) # Int  |->_)
  **  ((( &( "bit_value" ) )) # Int  |->_)
  **  ((( &( "rest" ) )) # Int  |->_)
  **  ((( &( "previous_best" ) )) # Int  |->_)
) \/
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (choices: (@list Z)) (state_count: Z) (mask: Z) (bit: Z) (rest: Z) (previous_best: Z) (bit_value: Z) (retval: Z)  (PreH1 : (retval <= 0)) (PreH2 : (ConcatCompareSignOutcome rows lens bit previous_best retval )) (PreH3 : (previous_best >= 0)) (PreH4 : (state_count = (Z.shiftl (1) (count)))) (PreH5 : (1 <= count)) (PreH6 : (count <= 20)) (PreH7 : (1 <= number_width)) (PreH8 : (number_width <= 10)) (PreH9 : (1 <= (sum (lens)))) (PreH10 : ((sum (lens)) <= 200)) (PreH11 : (1 <= mask)) (PreH12 : (mask < state_count)) (PreH13 : (0 <= bit)) (PreH14 : (bit < count)) (PreH15 : (0 <= rest)) (PreH16 : (rest < mask)) (PreH17 : (((@Zlength Z) (choices)) = mask)) (PreH18 : (previous_best = ((@Znth Z) (rest) (choices) (0)))) (PreH19 : (1 <= rest)) (PreH20 : (0 <= previous_best)) (PreH21 : (previous_best < count)) (PreH22 : (BestIndexForMask rows lens count rest previous_best )) (PreH23 : (((@Zlength (@list Z)) (rows)) = count)) (PreH24 : (((@Zlength Z) (lens)) = count)) (PreH25 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH26 : ((@Forall Z) (Z.le (1)) lens )) (PreH27 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH28 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH29 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH30 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH31 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH32 : (FlatRows flat rows count number_width )) (PreH33 : (DPTablePrefix rows lens count mask choices )) (PreH34 : (SelectedBitState mask count bit bit_value rest )),
  TT && emp 
|--
  “ (DPTablePrefix rows lens count (mask + 1 ) ((@app Z) (choices) (((@cons Z) (previous_best) ((@nil Z))))) ) ”
  &&  “ (((@Zlength Z) (((@app Z) (choices) (((@cons Z) (previous_best) ((@nil Z))))))) = (mask + 1 )) ”
  &&  emp
).

Definition concatenating_numbers_dp_entail_wit_6_3_split_goal_1 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (choices: (@list Z)) (state_count: Z) (mask: Z) (bit: Z) (rest: Z) (previous_best: Z) (bit_value: Z) (retval: Z)  (PreH1 : (retval <= 0)) (PreH2 : (ConcatCompareSignOutcome rows lens bit previous_best retval )) (PreH3 : (previous_best >= 0)) (PreH4 : (state_count = (Z.shiftl (1) (count)))) (PreH5 : (1 <= count)) (PreH6 : (count <= 20)) (PreH7 : (1 <= number_width)) (PreH8 : (number_width <= 10)) (PreH9 : (1 <= (sum (lens)))) (PreH10 : ((sum (lens)) <= 200)) (PreH11 : (1 <= mask)) (PreH12 : (mask < state_count)) (PreH13 : (0 <= bit)) (PreH14 : (bit < count)) (PreH15 : (0 <= rest)) (PreH16 : (rest < mask)) (PreH17 : (((@Zlength Z) (choices)) = mask)) (PreH18 : (previous_best = ((@Znth Z) (rest) (choices) (0)))) (PreH19 : (1 <= rest)) (PreH20 : (0 <= previous_best)) (PreH21 : (previous_best < count)) (PreH22 : (BestIndexForMask rows lens count rest previous_best )) (PreH23 : (((@Zlength (@list Z)) (rows)) = count)) (PreH24 : (((@Zlength Z) (lens)) = count)) (PreH25 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH26 : ((@Forall Z) (Z.le (1)) lens )) (PreH27 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH28 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH29 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH30 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH31 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH32 : (FlatRows flat rows count number_width )) (PreH33 : (DPTablePrefix rows lens count mask choices )) (PreH34 : (SelectedBitState mask count bit bit_value rest )),
  (DPTablePrefix rows lens count (mask + 1 ) ((@app Z) (choices) (((@cons Z) (previous_best) ((@nil Z))))) )
.

Definition concatenating_numbers_dp_entail_wit_6_3_split_goal_2 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (choices: (@list Z)) (state_count: Z) (mask: Z) (bit: Z) (rest: Z) (previous_best: Z) (bit_value: Z) (retval: Z)  (PreH1 : (retval <= 0)) (PreH2 : (ConcatCompareSignOutcome rows lens bit previous_best retval )) (PreH3 : (previous_best >= 0)) (PreH4 : (state_count = (Z.shiftl (1) (count)))) (PreH5 : (1 <= count)) (PreH6 : (count <= 20)) (PreH7 : (1 <= number_width)) (PreH8 : (number_width <= 10)) (PreH9 : (1 <= (sum (lens)))) (PreH10 : ((sum (lens)) <= 200)) (PreH11 : (1 <= mask)) (PreH12 : (mask < state_count)) (PreH13 : (0 <= bit)) (PreH14 : (bit < count)) (PreH15 : (0 <= rest)) (PreH16 : (rest < mask)) (PreH17 : (((@Zlength Z) (choices)) = mask)) (PreH18 : (previous_best = ((@Znth Z) (rest) (choices) (0)))) (PreH19 : (1 <= rest)) (PreH20 : (0 <= previous_best)) (PreH21 : (previous_best < count)) (PreH22 : (BestIndexForMask rows lens count rest previous_best )) (PreH23 : (((@Zlength (@list Z)) (rows)) = count)) (PreH24 : (((@Zlength Z) (lens)) = count)) (PreH25 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH26 : ((@Forall Z) (Z.le (1)) lens )) (PreH27 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH28 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH29 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH30 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH31 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH32 : (FlatRows flat rows count number_width )) (PreH33 : (DPTablePrefix rows lens count mask choices )) (PreH34 : (SelectedBitState mask count bit bit_value rest )),
  (((@Zlength Z) (((@app Z) (choices) (((@cons Z) (previous_best) ((@nil Z))))))) = (mask + 1 ))
.

Definition concatenating_numbers_dp_entail_wit_7 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (choices: (@list Z)) (state_count: Z) (mask: Z)  (PreH1 : (state_count = (Z.shiftl (1) (count)))) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (1 <= (sum (lens)))) (PreH7 : ((sum (lens)) <= 200)) (PreH8 : (1 <= mask)) (PreH9 : (mask < state_count)) (PreH10 : (((@Zlength (@list Z)) (rows)) = count)) (PreH11 : (((@Zlength Z) (lens)) = count)) (PreH12 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH13 : ((@Forall Z) (Z.le (1)) lens )) (PreH14 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH15 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH16 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH17 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH18 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH19 : (FlatRows flat rows count number_width )) (PreH20 : (((@Zlength Z) (choices)) = (mask + 1 ))) (PreH21 : (DPTablePrefix rows lens count (mask + 1 ) choices )),
  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.seg ( &( "best_first" ) ) 0 (mask + 1 ) choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (mask + 1 ) state_count )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.undef_full result (sum (lens)) )
|--
  EX (choices_2: (@list Z)) ,
  “ (state_count = (Z.shiftl (1) (count))) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (1 <= (mask + 1 )) ”
  &&  “ ((mask + 1 ) <= state_count) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (((@Zlength Z) (lens)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ (FlatRows flat rows count number_width ) ”
  &&  “ (((@Zlength Z) (choices_2)) = (mask + 1 )) ”
  &&  “ (DPTablePrefix rows lens count (mask + 1 ) choices_2 ) ”
  &&  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.seg ( &( "best_first" ) ) 0 (mask + 1 ) choices_2 )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (mask + 1 ) state_count )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.undef_full result (sum (lens)) )
.

Definition concatenating_numbers_dp_entail_wit_8 :=
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (choices: (@list Z)) (state_count: Z) (mask: Z)  (PreH1 : (mask >= state_count)) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask <= state_count)) (PreH11 : (((@Zlength (@list Z)) (rows)) = count)) (PreH12 : (((@Zlength Z) (lens)) = count)) (PreH13 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH14 : ((@Forall Z) (Z.le (1)) lens )) (PreH15 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH16 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH17 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH18 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH19 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH20 : (FlatRows flat rows count number_width )) (PreH21 : (((@Zlength Z) (choices)) = mask)) (PreH22 : (DPTablePrefix rows lens count mask choices )),
  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.seg ( &( "best_first" ) ) 0 mask choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) mask state_count )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.undef_full result (sum (lens)) )
|--
  EX (choices_2: (@list Z))  (output: (@list Z)) ,
  “ (state_count = (Z.shiftl (1) (count))) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (0 <= (state_count - 1 )) ”
  &&  “ ((state_count - 1 ) < state_count) ”
  &&  “ (0 = ((@Zlength Z) (output))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (sum (lens))) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (((@Zlength Z) (lens)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ (FlatRows flat rows count number_width ) ”
  &&  “ (((@Zlength Z) (choices_2)) = state_count) ”
  &&  “ (DPTablePrefix rows lens count state_count choices_2 ) ”
  &&  “ (GreedyOutputPrefix rows lens count (state_count - 1 ) output ) ”
  &&  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.full ( &( "best_first" ) ) state_count choices_2 )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.seg result 0 0 output )
  **  (IntArray.undef_seg result 0 (sum (lens)) )
) \/
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (choices: (@list Z)) (state_count: Z) (mask: Z)  (PreH1 : (mask >= state_count)) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask <= state_count)) (PreH11 : (((@Zlength (@list Z)) (rows)) = count)) (PreH12 : (((@Zlength Z) (lens)) = count)) (PreH13 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH14 : ((@Forall Z) (Z.le (1)) lens )) (PreH15 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH16 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH17 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH18 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH19 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH20 : (FlatRows flat rows count number_width )) (PreH21 : (((@Zlength Z) (choices)) = mask)) (PreH22 : (DPTablePrefix rows lens count mask choices )),
  TT && emp 
|--
  “ (GreedyOutputPrefix rows lens count (state_count - 1 ) (@nil Z) ) ”
  &&  “ (DPTablePrefix rows lens count state_count choices ) ”
  &&  “ (0 = ((@Zlength Z) ((@nil Z)))) ”
  &&  emp
).

Definition concatenating_numbers_dp_entail_wit_8_split_goal_1 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (choices: (@list Z)) (state_count: Z) (mask: Z)  (PreH1 : (mask >= state_count)) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask <= state_count)) (PreH11 : (((@Zlength (@list Z)) (rows)) = count)) (PreH12 : (((@Zlength Z) (lens)) = count)) (PreH13 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH14 : ((@Forall Z) (Z.le (1)) lens )) (PreH15 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH16 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH17 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH18 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH19 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH20 : (FlatRows flat rows count number_width )) (PreH21 : (((@Zlength Z) (choices)) = mask)) (PreH22 : (DPTablePrefix rows lens count mask choices )),
  (GreedyOutputPrefix rows lens count (state_count - 1 ) (@nil Z) )
.

Definition concatenating_numbers_dp_entail_wit_8_split_goal_2 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (choices: (@list Z)) (state_count: Z) (mask: Z)  (PreH1 : (mask >= state_count)) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask <= state_count)) (PreH11 : (((@Zlength (@list Z)) (rows)) = count)) (PreH12 : (((@Zlength Z) (lens)) = count)) (PreH13 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH14 : ((@Forall Z) (Z.le (1)) lens )) (PreH15 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH16 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH17 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH18 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH19 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH20 : (FlatRows flat rows count number_width )) (PreH21 : (((@Zlength Z) (choices)) = mask)) (PreH22 : (DPTablePrefix rows lens count mask choices )),
  (DPTablePrefix rows lens count state_count choices )
.

Definition concatenating_numbers_dp_entail_wit_8_split_goal_3 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (choices: (@list Z)) (state_count: Z) (mask: Z)  (PreH1 : (mask >= state_count)) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask <= state_count)) (PreH11 : (((@Zlength (@list Z)) (rows)) = count)) (PreH12 : (((@Zlength Z) (lens)) = count)) (PreH13 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH14 : ((@Forall Z) (Z.le (1)) lens )) (PreH15 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH16 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH17 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH18 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH19 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH20 : (FlatRows flat rows count number_width )) (PreH21 : (((@Zlength Z) (choices)) = mask)) (PreH22 : (DPTablePrefix rows lens count mask choices )),
  (0 = ((@Zlength Z) ((@nil Z))))
.

Definition concatenating_numbers_dp_entail_wit_9 :=
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (choices: (@list Z)) (output: (@list Z)) (state_count: Z) (mask: Z) (result_length: Z)  (PreH1 : (mask <> 0)) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (0 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (result_length = ((@Zlength Z) (output)))) (PreH12 : (0 <= result_length)) (PreH13 : (result_length <= (sum (lens)))) (PreH14 : (((@Zlength (@list Z)) (rows)) = count)) (PreH15 : (((@Zlength Z) (lens)) = count)) (PreH16 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH17 : ((@Forall Z) (Z.le (1)) lens )) (PreH18 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH19 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH20 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH21 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH22 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH23 : (FlatRows flat rows count number_width )) (PreH24 : (((@Zlength Z) (choices)) = state_count)) (PreH25 : (DPTablePrefix rows lens count state_count choices )) (PreH26 : (GreedyOutputPrefix rows lens count mask output )),
  (IntArray.full ( &( "best_first" ) ) state_count choices )
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.seg result 0 result_length output )
  **  (IntArray.undef_seg result result_length (sum (lens)) )
|--
  EX (choices_2: (@list Z))  (prior: (@list Z))  (output_2: (@list Z)) ,
  “ (state_count = (Z.shiftl (1) (count))) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (1 <= mask) ”
  &&  “ (mask < state_count) ”
  &&  “ (((@Zlength Z) (choices_2)) = state_count) ”
  &&  “ ((Znth mask choices 0) = ((@Znth Z) (mask) (choices_2) (0))) ”
  &&  “ (0 <= (Znth mask choices 0)) ”
  &&  “ ((Znth mask choices 0) < count) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= ((@Znth Z) ((Znth mask choices 0)) (lens) (0))) ”
  &&  “ (1 <= ((@Znth Z) ((Znth mask choices 0)) (lens) (0))) ”
  &&  “ (((@Znth Z) ((Znth mask choices 0)) (lens) (0)) <= number_width) ”
  &&  “ (result_length = ((@Zlength Z) (output_2))) ”
  &&  “ (0 <= result_length) ”
  &&  “ ((result_length + (((@Znth Z) ((Znth mask choices 0)) (lens) (0)) - 0 ) ) <= (sum (lens))) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (((@Zlength Z) (lens)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ (FlatRows flat rows count number_width ) ”
  &&  “ (DPTablePrefix rows lens count state_count choices_2 ) ”
  &&  “ (BestIndexForMask rows lens count mask (Znth mask choices 0) ) ”
  &&  “ (GreedyOutputPrefix rows lens count mask prior ) ”
  &&  “ (AppendRowPrefix rows lens prior (Znth mask choices 0) 0 output_2 ) ”
  &&  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.full ( &( "best_first" ) ) state_count choices_2 )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.seg result 0 result_length output_2 )
  **  (IntArray.undef_seg result result_length (sum (lens)) )
) \/
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (choices: (@list Z)) (output: (@list Z)) (state_count: Z) (mask: Z) (result_length: Z)  (PreH1 : (mask <> 0)) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (0 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (result_length = ((@Zlength Z) (output)))) (PreH12 : (0 <= result_length)) (PreH13 : (result_length <= (sum (lens)))) (PreH14 : (((@Zlength (@list Z)) (rows)) = count)) (PreH15 : (((@Zlength Z) (lens)) = count)) (PreH16 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH17 : ((@Forall Z) (Z.le (1)) lens )) (PreH18 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH19 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH20 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH21 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH22 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH23 : (FlatRows flat rows count number_width )) (PreH24 : (((@Zlength Z) (choices)) = state_count)) (PreH25 : (DPTablePrefix rows lens count state_count choices )) (PreH26 : (GreedyOutputPrefix rows lens count mask output )),
  TT && emp 
|--
  EX (prior: (@list Z)) ,
  “ (1 <= mask) ”
  &&  “ ((Znth mask choices 0) = ((@Znth Z) (mask) (choices) (0))) ”
  &&  “ (0 <= (Znth mask choices 0)) ”
  &&  “ ((Znth mask choices 0) < ((@Zlength (@list Z)) (rows))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= ((@Znth Z) ((Znth mask choices 0)) (lens) (0))) ”
  &&  “ (1 <= ((@Znth Z) ((Znth mask choices 0)) (lens) (0))) ”
  &&  “ (((@Znth Z) ((Znth mask choices 0)) (lens) (0)) <= number_width) ”
  &&  “ ((((@Zlength Z) (output)) + (((@Znth Z) ((Znth mask choices 0)) (lens) (0)) - 0 ) ) <= (sum (lens))) ”
  &&  “ (BestIndexForMask rows lens ((@Zlength (@list Z)) (rows)) mask (Znth mask choices 0) ) ”
  &&  “ (GreedyOutputPrefix rows lens ((@Zlength (@list Z)) (rows)) mask prior ) ”
  &&  “ (AppendRowPrefix rows lens prior (Znth mask choices 0) 0 output ) ”
  &&  emp
).

Definition concatenating_numbers_dp_entail_wit_10 :=
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (choices: (@list Z)) (prior: (@list Z)) (output: (@list Z)) (state_count: Z) (mask: Z) (first: Z) (position: Z) (result_length: Z)  (PreH1 : (position < (Znth first lens 0))) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (((@Zlength Z) (choices)) = state_count)) (PreH12 : (first = ((@Znth Z) (mask) (choices) (0)))) (PreH13 : (0 <= first)) (PreH14 : (first < count)) (PreH15 : (0 <= position)) (PreH16 : (position <= ((@Znth Z) (first) (lens) (0)))) (PreH17 : (1 <= ((@Znth Z) (first) (lens) (0)))) (PreH18 : (((@Znth Z) (first) (lens) (0)) <= number_width)) (PreH19 : (result_length = ((@Zlength Z) (output)))) (PreH20 : (0 <= result_length)) (PreH21 : ((result_length + (((@Znth Z) (first) (lens) (0)) - position ) ) <= (sum (lens)))) (PreH22 : (((@Zlength (@list Z)) (rows)) = count)) (PreH23 : (((@Zlength Z) (lens)) = count)) (PreH24 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH25 : ((@Forall Z) (Z.le (1)) lens )) (PreH26 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH27 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH29 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH30 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH31 : (FlatRows flat rows count number_width )) (PreH32 : (DPTablePrefix rows lens count state_count choices )) (PreH33 : (BestIndexForMask rows lens count mask first )) (PreH34 : (GreedyOutputPrefix rows lens count mask prior )) (PreH35 : (AppendRowPrefix rows lens prior first position output )),
  (IntArray.full lengths count lens )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "state_count" ) )) # Int  |-> state_count)
  **  ((( &( "mask" ) )) # Int  |-> mask)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "result_length" ) )) # Int  |-> result_length)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full ( &( "best_first" ) ) state_count choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.seg result 0 result_length output )
  **  (IntArray.undef_seg result result_length (sum (lens)) )
|--
  “ (0 <= ((first * number_width ) + position )) ”
  &&  “ (((first * number_width ) + position ) < (count * number_width )) ”
  &&  “ (0 <= result_length) ”
  &&  “ (result_length < (sum (lens))) ”
  &&  “ (mask <= INT_MAX) ”
  &&  “ (state_count <= INT_MAX) ”
  &&  “ (mask >= INT_MIN) ”
  &&  “ (state_count >= INT_MIN) ”
  &&  “ (position < (Znth first lens 0)) ”
  &&  “ (state_count = (Z.shiftl (1) (count))) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (1 <= mask) ”
  &&  “ (mask < state_count) ”
  &&  “ (((@Zlength Z) (choices)) = state_count) ”
  &&  “ (first = ((@Znth Z) (mask) (choices) (0))) ”
  &&  “ (0 <= first) ”
  &&  “ (first < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= ((@Znth Z) (first) (lens) (0))) ”
  &&  “ (1 <= ((@Znth Z) (first) (lens) (0))) ”
  &&  “ (((@Znth Z) (first) (lens) (0)) <= number_width) ”
  &&  “ (result_length = ((@Zlength Z) (output))) ”
  &&  “ (0 <= result_length) ”
  &&  “ ((result_length + (((@Znth Z) (first) (lens) (0)) - position ) ) <= (sum (lens))) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (((@Zlength Z) (lens)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ (FlatRows flat rows count number_width ) ”
  &&  “ (DPTablePrefix rows lens count state_count choices ) ”
  &&  “ (BestIndexForMask rows lens count mask first ) ”
  &&  “ (GreedyOutputPrefix rows lens count mask prior ) ”
  &&  “ (AppendRowPrefix rows lens prior first position output ) ”
  &&  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "result_length" ) )) # Int  |-> result_length)
  **  (IntArray.full lengths count lens )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  ((( &( "state_count" ) )) # Int  |-> state_count)
  **  ((( &( "mask" ) )) # Int  |-> mask)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full ( &( "best_first" ) ) state_count choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.seg result 0 result_length output )
  **  (IntArray.undef_seg result result_length (sum (lens)) )
) \/
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (choices: (@list Z)) (prior: (@list Z)) (output: (@list Z)) (state_count: Z) (mask: Z) (first: Z) (position: Z) (result_length: Z)  (PreH1 : (result_length <= INT_MAX)) (PreH2 : (position <= INT_MAX)) (PreH3 : (first <= INT_MAX)) (PreH4 : (mask <= INT_MAX)) (PreH5 : (state_count <= INT_MAX)) (PreH6 : (number_width <= INT_MAX)) (PreH7 : (count <= INT_MAX)) (PreH8 : (result_length >= INT_MIN)) (PreH9 : (position >= INT_MIN)) (PreH10 : (first >= INT_MIN)) (PreH11 : (mask >= INT_MIN)) (PreH12 : (state_count >= INT_MIN)) (PreH13 : (number_width >= INT_MIN)) (PreH14 : (count >= INT_MIN)) (PreH15 : (position < (Znth first lens 0))) (PreH16 : (state_count = (Z.shiftl (1) (count)))) (PreH17 : (1 <= count)) (PreH18 : (count <= 20)) (PreH19 : (1 <= number_width)) (PreH20 : (number_width <= 10)) (PreH21 : (1 <= (sum (lens)))) (PreH22 : ((sum (lens)) <= 200)) (PreH23 : (1 <= mask)) (PreH24 : (mask < state_count)) (PreH25 : (((@Zlength Z) (choices)) = state_count)) (PreH26 : (first = ((@Znth Z) (mask) (choices) (0)))) (PreH27 : (0 <= first)) (PreH28 : (first < count)) (PreH29 : (0 <= position)) (PreH30 : (position <= ((@Znth Z) (first) (lens) (0)))) (PreH31 : (1 <= ((@Znth Z) (first) (lens) (0)))) (PreH32 : (((@Znth Z) (first) (lens) (0)) <= number_width)) (PreH33 : (result_length = ((@Zlength Z) (output)))) (PreH34 : (0 <= result_length)) (PreH35 : ((result_length + (((@Znth Z) (first) (lens) (0)) - position ) ) <= (sum (lens)))) (PreH36 : (((@Zlength (@list Z)) (rows)) = count)) (PreH37 : (((@Zlength Z) (lens)) = count)) (PreH38 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH39 : ((@Forall Z) (Z.le (1)) lens )) (PreH40 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH41 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH42 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH43 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH44 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH45 : (FlatRows flat rows count number_width )) (PreH46 : (DPTablePrefix rows lens count state_count choices )) (PreH47 : (BestIndexForMask rows lens count mask first )) (PreH48 : (GreedyOutputPrefix rows lens count mask prior )) (PreH49 : (AppendRowPrefix rows lens prior first position output )),
  TT && emp 
|--
  “ (((first * number_width ) + position ) < (count * number_width )) ”
  &&  emp
).

Definition concatenating_numbers_dp_entail_wit_10_split_goal_1 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (choices: (@list Z)) (prior: (@list Z)) (output: (@list Z)) (state_count: Z) (mask: Z) (first: Z) (position: Z) (result_length: Z)  (PreH1 : (result_length <= INT_MAX)) (PreH2 : (position <= INT_MAX)) (PreH3 : (first <= INT_MAX)) (PreH4 : (mask <= INT_MAX)) (PreH5 : (state_count <= INT_MAX)) (PreH6 : (number_width <= INT_MAX)) (PreH7 : (count <= INT_MAX)) (PreH8 : (result_length >= INT_MIN)) (PreH9 : (position >= INT_MIN)) (PreH10 : (first >= INT_MIN)) (PreH11 : (mask >= INT_MIN)) (PreH12 : (state_count >= INT_MIN)) (PreH13 : (number_width >= INT_MIN)) (PreH14 : (count >= INT_MIN)) (PreH15 : (position < (Znth first lens 0))) (PreH16 : (state_count = (Z.shiftl (1) (count)))) (PreH17 : (1 <= count)) (PreH18 : (count <= 20)) (PreH19 : (1 <= number_width)) (PreH20 : (number_width <= 10)) (PreH21 : (1 <= (sum (lens)))) (PreH22 : ((sum (lens)) <= 200)) (PreH23 : (1 <= mask)) (PreH24 : (mask < state_count)) (PreH25 : (((@Zlength Z) (choices)) = state_count)) (PreH26 : (first = ((@Znth Z) (mask) (choices) (0)))) (PreH27 : (0 <= first)) (PreH28 : (first < count)) (PreH29 : (0 <= position)) (PreH30 : (position <= ((@Znth Z) (first) (lens) (0)))) (PreH31 : (1 <= ((@Znth Z) (first) (lens) (0)))) (PreH32 : (((@Znth Z) (first) (lens) (0)) <= number_width)) (PreH33 : (result_length = ((@Zlength Z) (output)))) (PreH34 : (0 <= result_length)) (PreH35 : ((result_length + (((@Znth Z) (first) (lens) (0)) - position ) ) <= (sum (lens)))) (PreH36 : (((@Zlength (@list Z)) (rows)) = count)) (PreH37 : (((@Zlength Z) (lens)) = count)) (PreH38 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH39 : ((@Forall Z) (Z.le (1)) lens )) (PreH40 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH41 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH42 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH43 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH44 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH45 : (FlatRows flat rows count number_width )) (PreH46 : (DPTablePrefix rows lens count state_count choices )) (PreH47 : (BestIndexForMask rows lens count mask first )) (PreH48 : (GreedyOutputPrefix rows lens count mask prior )) (PreH49 : (AppendRowPrefix rows lens prior first position output )),
  (((first * number_width ) + position ) < (count * number_width ))
.

Definition concatenating_numbers_dp_entail_wit_11 :=
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (choices: (@list Z)) (prior: (@list Z)) (output: (@list Z)) (state_count: Z) (mask: Z) (first: Z) (position: Z) (result_length: Z)  (PreH1 : (0 <= ((first * number_width ) + position ))) (PreH2 : (((first * number_width ) + position ) < (count * number_width ))) (PreH3 : (0 <= result_length)) (PreH4 : (result_length < (sum (lens)))) (PreH5 : (mask <= INT_MAX)) (PreH6 : (state_count <= INT_MAX)) (PreH7 : (mask >= INT_MIN)) (PreH8 : (state_count >= INT_MIN)) (PreH9 : (position < (Znth first lens 0))) (PreH10 : (state_count = (Z.shiftl (1) (count)))) (PreH11 : (1 <= count)) (PreH12 : (count <= 20)) (PreH13 : (1 <= number_width)) (PreH14 : (number_width <= 10)) (PreH15 : (1 <= (sum (lens)))) (PreH16 : ((sum (lens)) <= 200)) (PreH17 : (1 <= mask)) (PreH18 : (mask < state_count)) (PreH19 : (((@Zlength Z) (choices)) = state_count)) (PreH20 : (first = ((@Znth Z) (mask) (choices) (0)))) (PreH21 : (0 <= first)) (PreH22 : (first < count)) (PreH23 : (0 <= position)) (PreH24 : (position <= ((@Znth Z) (first) (lens) (0)))) (PreH25 : (1 <= ((@Znth Z) (first) (lens) (0)))) (PreH26 : (((@Znth Z) (first) (lens) (0)) <= number_width)) (PreH27 : (result_length = ((@Zlength Z) (output)))) (PreH28 : (0 <= result_length)) (PreH29 : ((result_length + (((@Znth Z) (first) (lens) (0)) - position ) ) <= (sum (lens)))) (PreH30 : (((@Zlength (@list Z)) (rows)) = count)) (PreH31 : (((@Zlength Z) (lens)) = count)) (PreH32 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH33 : ((@Forall Z) (Z.le (1)) lens )) (PreH34 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH35 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH36 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH37 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH38 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH39 : (FlatRows flat rows count number_width )) (PreH40 : (DPTablePrefix rows lens count state_count choices )) (PreH41 : (BestIndexForMask rows lens count mask first )) (PreH42 : (GreedyOutputPrefix rows lens count mask prior )) (PreH43 : (AppendRowPrefix rows lens prior first position output )),
  (IntArray.seg result 0 (result_length + 1 ) ((@app Z) (output) (((@cons Z) ((Znth ((first * number_width ) + position ) flat 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg result (result_length + 1 ) (sum (lens)) )
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.full ( &( "best_first" ) ) state_count choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
|--
  EX (choices_2: (@list Z))  (prior_2: (@list Z))  (output_2: (@list Z)) ,
  “ (state_count = (Z.shiftl (1) (count))) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (1 <= mask) ”
  &&  “ (mask < state_count) ”
  &&  “ (((@Zlength Z) (choices_2)) = state_count) ”
  &&  “ (first = ((@Znth Z) (mask) (choices_2) (0))) ”
  &&  “ (0 <= first) ”
  &&  “ (first < count) ”
  &&  “ (0 <= (position + 1 )) ”
  &&  “ ((position + 1 ) <= ((@Znth Z) (first) (lens) (0))) ”
  &&  “ (1 <= ((@Znth Z) (first) (lens) (0))) ”
  &&  “ (((@Znth Z) (first) (lens) (0)) <= number_width) ”
  &&  “ ((result_length + 1 ) = ((@Zlength Z) (output_2))) ”
  &&  “ (0 <= (result_length + 1 )) ”
  &&  “ (((result_length + 1 ) + (((@Znth Z) (first) (lens) (0)) - (position + 1 ) ) ) <= (sum (lens))) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (((@Zlength Z) (lens)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ (FlatRows flat rows count number_width ) ”
  &&  “ (DPTablePrefix rows lens count state_count choices_2 ) ”
  &&  “ (BestIndexForMask rows lens count mask first ) ”
  &&  “ (GreedyOutputPrefix rows lens count mask prior_2 ) ”
  &&  “ (AppendRowPrefix rows lens prior_2 first (position + 1 ) output_2 ) ”
  &&  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.full ( &( "best_first" ) ) state_count choices_2 )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.seg result 0 (result_length + 1 ) output_2 )
  **  (IntArray.undef_seg result (result_length + 1 ) (sum (lens)) )
) \/
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (choices: (@list Z)) (prior: (@list Z)) (output: (@list Z)) (state_count: Z) (mask: Z) (first: Z) (position: Z) (result_length: Z)  (PreH1 : (0 <= ((first * number_width ) + position ))) (PreH2 : (((first * number_width ) + position ) < (count * number_width ))) (PreH3 : (0 <= result_length)) (PreH4 : (result_length < (sum (lens)))) (PreH5 : (mask <= INT_MAX)) (PreH6 : (state_count <= INT_MAX)) (PreH7 : (mask >= INT_MIN)) (PreH8 : (state_count >= INT_MIN)) (PreH9 : (position < (Znth first lens 0))) (PreH10 : (state_count = (Z.shiftl (1) (count)))) (PreH11 : (1 <= count)) (PreH12 : (count <= 20)) (PreH13 : (1 <= number_width)) (PreH14 : (number_width <= 10)) (PreH15 : (1 <= (sum (lens)))) (PreH16 : ((sum (lens)) <= 200)) (PreH17 : (1 <= mask)) (PreH18 : (mask < state_count)) (PreH19 : (((@Zlength Z) (choices)) = state_count)) (PreH20 : (first = ((@Znth Z) (mask) (choices) (0)))) (PreH21 : (0 <= first)) (PreH22 : (first < count)) (PreH23 : (0 <= position)) (PreH24 : (position <= ((@Znth Z) (first) (lens) (0)))) (PreH25 : (1 <= ((@Znth Z) (first) (lens) (0)))) (PreH26 : (((@Znth Z) (first) (lens) (0)) <= number_width)) (PreH27 : (result_length = ((@Zlength Z) (output)))) (PreH28 : (0 <= result_length)) (PreH29 : ((result_length + (((@Znth Z) (first) (lens) (0)) - position ) ) <= (sum (lens)))) (PreH30 : (((@Zlength (@list Z)) (rows)) = count)) (PreH31 : (((@Zlength Z) (lens)) = count)) (PreH32 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH33 : ((@Forall Z) (Z.le (1)) lens )) (PreH34 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH35 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH36 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH37 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH38 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH39 : (FlatRows flat rows count number_width )) (PreH40 : (DPTablePrefix rows lens count state_count choices )) (PreH41 : (BestIndexForMask rows lens count mask first )) (PreH42 : (GreedyOutputPrefix rows lens count mask prior )) (PreH43 : (AppendRowPrefix rows lens prior first position output )),
  TT && emp 
|--
  EX (prior_2: (@list Z)) ,
  “ (0 <= (position + 1 )) ”
  &&  “ ((position + 1 ) <= ((@Znth Z) (((@Znth Z) (mask) (choices) (0))) (lens) (0))) ”
  &&  “ ((((@Zlength Z) (output)) + 1 ) = ((@Zlength Z) (((@app Z) (output) (((@cons Z) ((Znth ((((@Znth Z) (mask) (choices) (0)) * number_width ) + position ) flat 0)) ((@nil Z)))))))) ”
  &&  “ (0 <= (((@Zlength Z) (output)) + 1 )) ”
  &&  “ (((((@Zlength Z) (output)) + 1 ) + (((@Znth Z) (((@Znth Z) (mask) (choices) (0))) (lens) (0)) - (position + 1 ) ) ) <= (sum (lens))) ”
  &&  “ (GreedyOutputPrefix rows lens ((@Zlength (@list Z)) (rows)) mask prior_2 ) ”
  &&  “ (AppendRowPrefix rows lens prior_2 ((@Znth Z) (mask) (choices) (0)) (position + 1 ) ((@app Z) (output) (((@cons Z) ((Znth ((((@Znth Z) (mask) (choices) (0)) * number_width ) + position ) flat 0)) ((@nil Z))))) ) ”
  &&  emp
).

Definition concatenating_numbers_dp_entail_wit_12 :=
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (choices: (@list Z)) (prior: (@list Z)) (output: (@list Z)) (state_count: Z) (mask: Z) (first: Z) (position: Z) (result_length: Z)  (PreH1 : (position >= (Znth first lens 0))) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (((@Zlength Z) (choices)) = state_count)) (PreH12 : (first = ((@Znth Z) (mask) (choices) (0)))) (PreH13 : (0 <= first)) (PreH14 : (first < count)) (PreH15 : (0 <= position)) (PreH16 : (position <= ((@Znth Z) (first) (lens) (0)))) (PreH17 : (1 <= ((@Znth Z) (first) (lens) (0)))) (PreH18 : (((@Znth Z) (first) (lens) (0)) <= number_width)) (PreH19 : (result_length = ((@Zlength Z) (output)))) (PreH20 : (0 <= result_length)) (PreH21 : ((result_length + (((@Znth Z) (first) (lens) (0)) - position ) ) <= (sum (lens)))) (PreH22 : (((@Zlength (@list Z)) (rows)) = count)) (PreH23 : (((@Zlength Z) (lens)) = count)) (PreH24 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH25 : ((@Forall Z) (Z.le (1)) lens )) (PreH26 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH27 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH29 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH30 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH31 : (FlatRows flat rows count number_width )) (PreH32 : (DPTablePrefix rows lens count state_count choices )) (PreH33 : (BestIndexForMask rows lens count mask first )) (PreH34 : (GreedyOutputPrefix rows lens count mask prior )) (PreH35 : (AppendRowPrefix rows lens prior first position output )),
  (IntArray.full lengths count lens )
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full ( &( "best_first" ) ) state_count choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.seg result 0 result_length output )
  **  (IntArray.undef_seg result result_length (sum (lens)) )
|--
  EX (choices_2: (@list Z))  (output_2: (@list Z)) ,
  “ (state_count = (Z.shiftl (1) (count))) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (0 <= (Z.lxor mask (Z.shiftl 1 first))) ”
  &&  “ ((Z.lxor mask (Z.shiftl 1 first)) < state_count) ”
  &&  “ (result_length = ((@Zlength Z) (output_2))) ”
  &&  “ (0 <= result_length) ”
  &&  “ (result_length <= (sum (lens))) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (((@Zlength Z) (lens)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ (FlatRows flat rows count number_width ) ”
  &&  “ (((@Zlength Z) (choices_2)) = state_count) ”
  &&  “ (DPTablePrefix rows lens count state_count choices_2 ) ”
  &&  “ (GreedyOutputPrefix rows lens count (Z.lxor mask (Z.shiftl 1 first)) output_2 ) ”
  &&  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.full ( &( "best_first" ) ) state_count choices_2 )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.seg result 0 result_length output_2 )
  **  (IntArray.undef_seg result result_length (sum (lens)) )
) \/
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (choices: (@list Z)) (prior: (@list Z)) (output: (@list Z)) (state_count: Z) (mask: Z) (first: Z) (position: Z) (result_length: Z)  (PreH1 : (position >= (Znth first lens 0))) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (((@Zlength Z) (choices)) = state_count)) (PreH12 : (first = ((@Znth Z) (mask) (choices) (0)))) (PreH13 : (0 <= first)) (PreH14 : (first < count)) (PreH15 : (0 <= position)) (PreH16 : (position <= ((@Znth Z) (first) (lens) (0)))) (PreH17 : (1 <= ((@Znth Z) (first) (lens) (0)))) (PreH18 : (((@Znth Z) (first) (lens) (0)) <= number_width)) (PreH19 : (result_length = ((@Zlength Z) (output)))) (PreH20 : (0 <= result_length)) (PreH21 : ((result_length + (((@Znth Z) (first) (lens) (0)) - position ) ) <= (sum (lens)))) (PreH22 : (((@Zlength (@list Z)) (rows)) = count)) (PreH23 : (((@Zlength Z) (lens)) = count)) (PreH24 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH25 : ((@Forall Z) (Z.le (1)) lens )) (PreH26 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH27 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH29 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH30 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH31 : (FlatRows flat rows count number_width )) (PreH32 : (DPTablePrefix rows lens count state_count choices )) (PreH33 : (BestIndexForMask rows lens count mask first )) (PreH34 : (GreedyOutputPrefix rows lens count mask prior )) (PreH35 : (AppendRowPrefix rows lens prior first position output )),
  TT && emp 
|--
  “ (GreedyOutputPrefix rows lens count (Z.lxor mask (Z.shiftl 1 first)) output ) ”
  &&  “ ((Z.lxor mask (Z.shiftl 1 first)) < state_count) ”
  &&  “ (0 <= (Z.lxor mask (Z.shiftl 1 first))) ”
  &&  emp
).

Definition concatenating_numbers_dp_entail_wit_12_split_goal_1 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (choices: (@list Z)) (prior: (@list Z)) (output: (@list Z)) (state_count: Z) (mask: Z) (first: Z) (position: Z) (result_length: Z)  (PreH1 : (position >= (Znth first lens 0))) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (((@Zlength Z) (choices)) = state_count)) (PreH12 : (first = ((@Znth Z) (mask) (choices) (0)))) (PreH13 : (0 <= first)) (PreH14 : (first < count)) (PreH15 : (0 <= position)) (PreH16 : (position <= ((@Znth Z) (first) (lens) (0)))) (PreH17 : (1 <= ((@Znth Z) (first) (lens) (0)))) (PreH18 : (((@Znth Z) (first) (lens) (0)) <= number_width)) (PreH19 : (result_length = ((@Zlength Z) (output)))) (PreH20 : (0 <= result_length)) (PreH21 : ((result_length + (((@Znth Z) (first) (lens) (0)) - position ) ) <= (sum (lens)))) (PreH22 : (((@Zlength (@list Z)) (rows)) = count)) (PreH23 : (((@Zlength Z) (lens)) = count)) (PreH24 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH25 : ((@Forall Z) (Z.le (1)) lens )) (PreH26 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH27 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH29 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH30 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH31 : (FlatRows flat rows count number_width )) (PreH32 : (DPTablePrefix rows lens count state_count choices )) (PreH33 : (BestIndexForMask rows lens count mask first )) (PreH34 : (GreedyOutputPrefix rows lens count mask prior )) (PreH35 : (AppendRowPrefix rows lens prior first position output )),
  (GreedyOutputPrefix rows lens count (Z.lxor mask (Z.shiftl 1 first)) output )
.

Definition concatenating_numbers_dp_entail_wit_12_split_goal_2 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (choices: (@list Z)) (prior: (@list Z)) (output: (@list Z)) (state_count: Z) (mask: Z) (first: Z) (position: Z) (result_length: Z)  (PreH1 : (position >= (Znth first lens 0))) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (((@Zlength Z) (choices)) = state_count)) (PreH12 : (first = ((@Znth Z) (mask) (choices) (0)))) (PreH13 : (0 <= first)) (PreH14 : (first < count)) (PreH15 : (0 <= position)) (PreH16 : (position <= ((@Znth Z) (first) (lens) (0)))) (PreH17 : (1 <= ((@Znth Z) (first) (lens) (0)))) (PreH18 : (((@Znth Z) (first) (lens) (0)) <= number_width)) (PreH19 : (result_length = ((@Zlength Z) (output)))) (PreH20 : (0 <= result_length)) (PreH21 : ((result_length + (((@Znth Z) (first) (lens) (0)) - position ) ) <= (sum (lens)))) (PreH22 : (((@Zlength (@list Z)) (rows)) = count)) (PreH23 : (((@Zlength Z) (lens)) = count)) (PreH24 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH25 : ((@Forall Z) (Z.le (1)) lens )) (PreH26 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH27 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH29 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH30 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH31 : (FlatRows flat rows count number_width )) (PreH32 : (DPTablePrefix rows lens count state_count choices )) (PreH33 : (BestIndexForMask rows lens count mask first )) (PreH34 : (GreedyOutputPrefix rows lens count mask prior )) (PreH35 : (AppendRowPrefix rows lens prior first position output )),
  ((Z.lxor mask (Z.shiftl 1 first)) < state_count)
.

Definition concatenating_numbers_dp_entail_wit_12_split_goal_3 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (choices: (@list Z)) (prior: (@list Z)) (output: (@list Z)) (state_count: Z) (mask: Z) (first: Z) (position: Z) (result_length: Z)  (PreH1 : (position >= (Znth first lens 0))) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (((@Zlength Z) (choices)) = state_count)) (PreH12 : (first = ((@Znth Z) (mask) (choices) (0)))) (PreH13 : (0 <= first)) (PreH14 : (first < count)) (PreH15 : (0 <= position)) (PreH16 : (position <= ((@Znth Z) (first) (lens) (0)))) (PreH17 : (1 <= ((@Znth Z) (first) (lens) (0)))) (PreH18 : (((@Znth Z) (first) (lens) (0)) <= number_width)) (PreH19 : (result_length = ((@Zlength Z) (output)))) (PreH20 : (0 <= result_length)) (PreH21 : ((result_length + (((@Znth Z) (first) (lens) (0)) - position ) ) <= (sum (lens)))) (PreH22 : (((@Zlength (@list Z)) (rows)) = count)) (PreH23 : (((@Zlength Z) (lens)) = count)) (PreH24 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH25 : ((@Forall Z) (Z.le (1)) lens )) (PreH26 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH27 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH29 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH30 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH31 : (FlatRows flat rows count number_width )) (PreH32 : (DPTablePrefix rows lens count state_count choices )) (PreH33 : (BestIndexForMask rows lens count mask first )) (PreH34 : (GreedyOutputPrefix rows lens count mask prior )) (PreH35 : (AppendRowPrefix rows lens prior first position output )),
  (0 <= (Z.lxor mask (Z.shiftl 1 first)))
.

Definition concatenating_numbers_dp_entail_wit_13 :=
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (choices: (@list Z)) (output: (@list Z)) (state_count: Z) (mask: Z) (result_length: Z)  (PreH1 : (mask = 0)) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (0 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (result_length = ((@Zlength Z) (output)))) (PreH12 : (0 <= result_length)) (PreH13 : (result_length <= (sum (lens)))) (PreH14 : (((@Zlength (@list Z)) (rows)) = count)) (PreH15 : (((@Zlength Z) (lens)) = count)) (PreH16 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH17 : ((@Forall Z) (Z.le (1)) lens )) (PreH18 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH19 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH20 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH21 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH22 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH23 : (FlatRows flat rows count number_width )) (PreH24 : (((@Zlength Z) (choices)) = state_count)) (PreH25 : (DPTablePrefix rows lens count state_count choices )) (PreH26 : (GreedyOutputPrefix rows lens count mask output )),
  ((( &( "state_count" ) )) # Int  |-> state_count)
  **  ((( &( "mask" ) )) # Int  |-> mask)
  **  ((( &( "result_length" ) )) # Int  |-> result_length)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.full ( &( "best_first" ) ) state_count choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.seg result 0 result_length output )
  **  (IntArray.undef_seg result result_length (sum (lens)) )
|--
  EX (output_2: (@list Z)) ,
  “ (LargestConcatenation rows lens output_2 ) ”
  &&  (IntArray2.full numbers count number_width rows )
  **  (IntArray.full lengths count lens )
  **  (IntArray.full result (sum (lens)) output_2 )
  **  (IntArray.undef_full ( &( "best_first" ) ) 1048576 )
  **  ((( &( "state_count" ) )) # Int  |->_)
  **  ((( &( "mask" ) )) # Int  |->_)
  **  ((( &( "result_length" ) )) # Int  |->_)
) \/
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (result: Z) (choices: (@list Z)) (output: (@list Z)) (state_count: Z) (mask: Z) (result_length: Z)  (PreH1 : (mask = 0)) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (0 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (result_length = ((@Zlength Z) (output)))) (PreH12 : (0 <= result_length)) (PreH13 : (result_length <= (sum (lens)))) (PreH14 : (((@Zlength (@list Z)) (rows)) = count)) (PreH15 : (((@Zlength Z) (lens)) = count)) (PreH16 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH17 : ((@Forall Z) (Z.le (1)) lens )) (PreH18 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH19 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH20 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH21 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH22 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH23 : (FlatRows flat rows count number_width )) (PreH24 : (((@Zlength Z) (choices)) = state_count)) (PreH25 : (DPTablePrefix rows lens count state_count choices )) (PreH26 : (GreedyOutputPrefix rows lens count mask output )),
  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full ( &( "best_first" ) ) state_count choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.seg result 0 result_length output )
  **  (IntArray.undef_seg result result_length (sum (lens)) )
|--
  EX (output_2: (@list Z)) ,
  “ (LargestConcatenation rows lens output_2 ) ”
  &&  (IntArray2.full numbers count number_width rows )
  **  (IntArray.full result (sum (lens)) output_2 )
  **  (IntArray.undef_full ( &( "best_first" ) ) 1048576 )
).

Definition concatenating_numbers_dp_return_wit_1 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (output: (@list Z))  (PreH1 : (LargestConcatenation rows lens output )),
  (IntArray2.full numbers count number_width rows )
  **  (IntArray.full lengths count lens )
  **  (IntArray.full result (sum (lens)) output )
|--
  EX (output_2: (@list Z)) ,
  “ (result = result) ”
  &&  “ (LargestConcatenation rows lens output_2 ) ”
  &&  (IntArray2.full numbers count number_width rows )
  **  (IntArray.full lengths count lens )
  **  (IntArray.full result (sum (lens)) output_2 )
.

Definition concatenating_numbers_dp_partial_solve_wit_1 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : (2 <= (Z.shiftl (1) (count)))) (PreH6 : ((Z.shiftl (1) (count)) <= 1048576)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (((@Zlength (@list Z)) (rows)) = count)) (PreH10 : (((@Zlength Z) (lens)) = count)) (PreH11 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH12 : ((@Forall Z) (Z.le (1)) lens )) (PreH13 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH14 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH15 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH16 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH17 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH18 : (flat = ((@concat Z) (rows)))) (PreH19 : ((@Forall Z) (Z.ge (1000000000)) (DecimalRowValues (rows) (lens)) )),
  (IntArray.undef_full ( &( "best_first" ) ) 1048576 )
  **  (IntArray2.full numbers count number_width rows )
  **  (IntArray.full lengths count lens )
  **  (IntArray.undef_full result (sum (lens)) )
|--
  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (2 <= (Z.shiftl (1) (count))) ”
  &&  “ ((Z.shiftl (1) (count)) <= 1048576) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (((@Zlength Z) (lens)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ (flat = ((@concat Z) (rows))) ”
  &&  “ ((@Forall Z) (Z.ge (1000000000)) (DecimalRowValues (rows) (lens)) ) ”
  &&  (((( &( "best_first" ) ) + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ( &( "best_first" ) ) 1 1048576 )
  **  (IntArray2.full numbers count number_width rows )
  **  (IntArray.full lengths count lens )
  **  (IntArray.undef_full result (sum (lens)) )
.

Definition concatenating_numbers_dp_partial_solve_wit_2 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (choices: (@list Z)) (state_count: Z) (mask: Z) (bit: Z) (bit_value: Z) (rest: Z)  (PreH1 : (state_count = (Z.shiftl (1) (count)))) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (1 <= (sum (lens)))) (PreH7 : ((sum (lens)) <= 200)) (PreH8 : (1 <= mask)) (PreH9 : (mask < state_count)) (PreH10 : (0 <= bit)) (PreH11 : (bit < count)) (PreH12 : (1 <= bit_value)) (PreH13 : (bit_value < state_count)) (PreH14 : (0 <= rest)) (PreH15 : (rest < mask)) (PreH16 : (((@Zlength (@list Z)) (rows)) = count)) (PreH17 : (((@Zlength Z) (lens)) = count)) (PreH18 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH19 : ((@Forall Z) (Z.le (1)) lens )) (PreH20 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH21 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH22 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH23 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH24 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH25 : (FlatRows flat rows count number_width )) (PreH26 : (((@Zlength Z) (choices)) = mask)) (PreH27 : (DPTablePrefix rows lens count mask choices )) (PreH28 : (SelectedBitState mask count bit bit_value rest )),
  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.seg ( &( "best_first" ) ) 0 mask choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) mask state_count )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.undef_full result (sum (lens)) )
|--
  “ (state_count = (Z.shiftl (1) (count))) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (1 <= mask) ”
  &&  “ (mask < state_count) ”
  &&  “ (0 <= bit) ”
  &&  “ (bit < count) ”
  &&  “ (1 <= bit_value) ”
  &&  “ (bit_value < state_count) ”
  &&  “ (0 <= rest) ”
  &&  “ (rest < mask) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (((@Zlength Z) (lens)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ (FlatRows flat rows count number_width ) ”
  &&  “ (((@Zlength Z) (choices)) = mask) ”
  &&  “ (DPTablePrefix rows lens count mask choices ) ”
  &&  “ (SelectedBitState mask count bit bit_value rest ) ”
  &&  (((( &( "best_first" ) ) + (rest * sizeof(INT)))) # Int  |-> (Znth (rest - 0 ) choices 0))
  **  (IntArray.missing_i ( &( "best_first" ) ) rest 0 mask choices )
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.undef_seg ( &( "best_first" ) ) mask state_count )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.undef_full result (sum (lens)) )
.

Definition concatenating_numbers_dp_partial_solve_wit_3 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (choices: (@list Z)) (state_count: Z) (mask: Z) (bit: Z) (rest: Z) (previous_best: Z) (bit_value: Z)  (PreH1 : (previous_best >= 0)) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (0 <= bit)) (PreH12 : (bit < count)) (PreH13 : (0 <= rest)) (PreH14 : (rest < mask)) (PreH15 : (((@Zlength Z) (choices)) = mask)) (PreH16 : (previous_best = ((@Znth Z) (rest) (choices) (0)))) (PreH17 : (1 <= rest)) (PreH18 : (0 <= previous_best)) (PreH19 : (previous_best < count)) (PreH20 : (BestIndexForMask rows lens count rest previous_best )) (PreH21 : (((@Zlength (@list Z)) (rows)) = count)) (PreH22 : (((@Zlength Z) (lens)) = count)) (PreH23 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH24 : ((@Forall Z) (Z.le (1)) lens )) (PreH25 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH26 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH27 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH28 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH29 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH30 : (FlatRows flat rows count number_width )) (PreH31 : (DPTablePrefix rows lens count mask choices )) (PreH32 : (SelectedBitState mask count bit bit_value rest )),
  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.seg ( &( "best_first" ) ) 0 mask choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) mask state_count )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.undef_full result (sum (lens)) )
|--
  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (0 <= bit) ”
  &&  “ (bit < count) ”
  &&  “ (0 <= previous_best) ”
  &&  “ (previous_best < count) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (((@Zlength Z) (lens)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ (FlatRows flat rows count number_width ) ”
  &&  “ (previous_best >= 0) ”
  &&  “ (state_count = (Z.shiftl (1) (count))) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (1 <= mask) ”
  &&  “ (mask < state_count) ”
  &&  “ (0 <= bit) ”
  &&  “ (bit < count) ”
  &&  “ (0 <= rest) ”
  &&  “ (rest < mask) ”
  &&  “ (((@Zlength Z) (choices)) = mask) ”
  &&  “ (previous_best = ((@Znth Z) (rest) (choices) (0))) ”
  &&  “ (1 <= rest) ”
  &&  “ (0 <= previous_best) ”
  &&  “ (previous_best < count) ”
  &&  “ (BestIndexForMask rows lens count rest previous_best ) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (((@Zlength Z) (lens)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ (FlatRows flat rows count number_width ) ”
  &&  “ (DPTablePrefix rows lens count mask choices ) ”
  &&  “ (SelectedBitState mask count bit bit_value rest ) ”
  &&  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.seg ( &( "best_first" ) ) 0 mask choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) mask state_count )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.undef_full result (sum (lens)) )
.

Definition concatenating_numbers_dp_partial_solve_wit_4 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (choices: (@list Z)) (state_count: Z) (mask: Z) (bit: Z) (rest: Z) (previous_best: Z) (bit_value: Z)  (PreH1 : (previous_best < 0)) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (0 <= bit)) (PreH12 : (bit < count)) (PreH13 : (0 <= rest)) (PreH14 : (rest < mask)) (PreH15 : (((@Zlength Z) (choices)) = mask)) (PreH16 : (previous_best = ((@Znth Z) (rest) (choices) (0)))) (PreH17 : (rest = 0)) (PreH18 : (previous_best = (-1))) (PreH19 : (((@Zlength (@list Z)) (rows)) = count)) (PreH20 : (((@Zlength Z) (lens)) = count)) (PreH21 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH22 : ((@Forall Z) (Z.le (1)) lens )) (PreH23 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH24 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH25 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH26 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH27 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH28 : (FlatRows flat rows count number_width )) (PreH29 : (DPTablePrefix rows lens count mask choices )) (PreH30 : (SelectedBitState mask count bit bit_value rest )),
  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.seg ( &( "best_first" ) ) 0 mask choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) mask state_count )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.undef_full result (sum (lens)) )
|--
  “ (previous_best < 0) ”
  &&  “ (state_count = (Z.shiftl (1) (count))) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (1 <= mask) ”
  &&  “ (mask < state_count) ”
  &&  “ (0 <= bit) ”
  &&  “ (bit < count) ”
  &&  “ (0 <= rest) ”
  &&  “ (rest < mask) ”
  &&  “ (((@Zlength Z) (choices)) = mask) ”
  &&  “ (previous_best = ((@Znth Z) (rest) (choices) (0))) ”
  &&  “ (rest = 0) ”
  &&  “ (previous_best = (-1)) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (((@Zlength Z) (lens)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ (FlatRows flat rows count number_width ) ”
  &&  “ (DPTablePrefix rows lens count mask choices ) ”
  &&  “ (SelectedBitState mask count bit bit_value rest ) ”
  &&  (((( &( "best_first" ) ) + (mask * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ( &( "best_first" ) ) (mask + 1 ) state_count )
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.seg ( &( "best_first" ) ) 0 mask choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.undef_full result (sum (lens)) )
.

Definition concatenating_numbers_dp_partial_solve_wit_5 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (choices: (@list Z)) (state_count: Z) (mask: Z) (bit: Z) (rest: Z) (previous_best: Z) (bit_value: Z) (retval: Z)  (PreH1 : (retval > 0)) (PreH2 : (ConcatCompareSignOutcome rows lens bit previous_best retval )) (PreH3 : (previous_best >= 0)) (PreH4 : (state_count = (Z.shiftl (1) (count)))) (PreH5 : (1 <= count)) (PreH6 : (count <= 20)) (PreH7 : (1 <= number_width)) (PreH8 : (number_width <= 10)) (PreH9 : (1 <= (sum (lens)))) (PreH10 : ((sum (lens)) <= 200)) (PreH11 : (1 <= mask)) (PreH12 : (mask < state_count)) (PreH13 : (0 <= bit)) (PreH14 : (bit < count)) (PreH15 : (0 <= rest)) (PreH16 : (rest < mask)) (PreH17 : (((@Zlength Z) (choices)) = mask)) (PreH18 : (previous_best = ((@Znth Z) (rest) (choices) (0)))) (PreH19 : (1 <= rest)) (PreH20 : (0 <= previous_best)) (PreH21 : (previous_best < count)) (PreH22 : (BestIndexForMask rows lens count rest previous_best )) (PreH23 : (((@Zlength (@list Z)) (rows)) = count)) (PreH24 : (((@Zlength Z) (lens)) = count)) (PreH25 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH26 : ((@Forall Z) (Z.le (1)) lens )) (PreH27 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH28 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH29 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH30 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH31 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH32 : (FlatRows flat rows count number_width )) (PreH33 : (DPTablePrefix rows lens count mask choices )) (PreH34 : (SelectedBitState mask count bit bit_value rest )),
  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.seg ( &( "best_first" ) ) 0 mask choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) mask state_count )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.undef_full result (sum (lens)) )
|--
  “ (retval > 0) ”
  &&  “ (ConcatCompareSignOutcome rows lens bit previous_best retval ) ”
  &&  “ (previous_best >= 0) ”
  &&  “ (state_count = (Z.shiftl (1) (count))) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (1 <= mask) ”
  &&  “ (mask < state_count) ”
  &&  “ (0 <= bit) ”
  &&  “ (bit < count) ”
  &&  “ (0 <= rest) ”
  &&  “ (rest < mask) ”
  &&  “ (((@Zlength Z) (choices)) = mask) ”
  &&  “ (previous_best = ((@Znth Z) (rest) (choices) (0))) ”
  &&  “ (1 <= rest) ”
  &&  “ (0 <= previous_best) ”
  &&  “ (previous_best < count) ”
  &&  “ (BestIndexForMask rows lens count rest previous_best ) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (((@Zlength Z) (lens)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ (FlatRows flat rows count number_width ) ”
  &&  “ (DPTablePrefix rows lens count mask choices ) ”
  &&  “ (SelectedBitState mask count bit bit_value rest ) ”
  &&  (((( &( "best_first" ) ) + (mask * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ( &( "best_first" ) ) (mask + 1 ) state_count )
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.seg ( &( "best_first" ) ) 0 mask choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.undef_full result (sum (lens)) )
.

Definition concatenating_numbers_dp_partial_solve_wit_6 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (choices: (@list Z)) (state_count: Z) (mask: Z) (bit: Z) (rest: Z) (previous_best: Z) (bit_value: Z) (retval: Z)  (PreH1 : (retval <= 0)) (PreH2 : (ConcatCompareSignOutcome rows lens bit previous_best retval )) (PreH3 : (previous_best >= 0)) (PreH4 : (state_count = (Z.shiftl (1) (count)))) (PreH5 : (1 <= count)) (PreH6 : (count <= 20)) (PreH7 : (1 <= number_width)) (PreH8 : (number_width <= 10)) (PreH9 : (1 <= (sum (lens)))) (PreH10 : ((sum (lens)) <= 200)) (PreH11 : (1 <= mask)) (PreH12 : (mask < state_count)) (PreH13 : (0 <= bit)) (PreH14 : (bit < count)) (PreH15 : (0 <= rest)) (PreH16 : (rest < mask)) (PreH17 : (((@Zlength Z) (choices)) = mask)) (PreH18 : (previous_best = ((@Znth Z) (rest) (choices) (0)))) (PreH19 : (1 <= rest)) (PreH20 : (0 <= previous_best)) (PreH21 : (previous_best < count)) (PreH22 : (BestIndexForMask rows lens count rest previous_best )) (PreH23 : (((@Zlength (@list Z)) (rows)) = count)) (PreH24 : (((@Zlength Z) (lens)) = count)) (PreH25 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH26 : ((@Forall Z) (Z.le (1)) lens )) (PreH27 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH28 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH29 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH30 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH31 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH32 : (FlatRows flat rows count number_width )) (PreH33 : (DPTablePrefix rows lens count mask choices )) (PreH34 : (SelectedBitState mask count bit bit_value rest )),
  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.seg ( &( "best_first" ) ) 0 mask choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) mask state_count )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.undef_full result (sum (lens)) )
|--
  “ (retval <= 0) ”
  &&  “ (ConcatCompareSignOutcome rows lens bit previous_best retval ) ”
  &&  “ (previous_best >= 0) ”
  &&  “ (state_count = (Z.shiftl (1) (count))) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (1 <= mask) ”
  &&  “ (mask < state_count) ”
  &&  “ (0 <= bit) ”
  &&  “ (bit < count) ”
  &&  “ (0 <= rest) ”
  &&  “ (rest < mask) ”
  &&  “ (((@Zlength Z) (choices)) = mask) ”
  &&  “ (previous_best = ((@Znth Z) (rest) (choices) (0))) ”
  &&  “ (1 <= rest) ”
  &&  “ (0 <= previous_best) ”
  &&  “ (previous_best < count) ”
  &&  “ (BestIndexForMask rows lens count rest previous_best ) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (((@Zlength Z) (lens)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ (FlatRows flat rows count number_width ) ”
  &&  “ (DPTablePrefix rows lens count mask choices ) ”
  &&  “ (SelectedBitState mask count bit bit_value rest ) ”
  &&  (((( &( "best_first" ) ) + (mask * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ( &( "best_first" ) ) (mask + 1 ) state_count )
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.seg ( &( "best_first" ) ) 0 mask choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.undef_full result (sum (lens)) )
.

Definition concatenating_numbers_dp_partial_solve_wit_7 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (choices: (@list Z)) (output: (@list Z)) (state_count: Z) (mask: Z) (result_length: Z)  (PreH1 : (mask <> 0)) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (0 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (result_length = ((@Zlength Z) (output)))) (PreH12 : (0 <= result_length)) (PreH13 : (result_length <= (sum (lens)))) (PreH14 : (((@Zlength (@list Z)) (rows)) = count)) (PreH15 : (((@Zlength Z) (lens)) = count)) (PreH16 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH17 : ((@Forall Z) (Z.le (1)) lens )) (PreH18 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH19 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH20 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH21 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH22 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH23 : (FlatRows flat rows count number_width )) (PreH24 : (((@Zlength Z) (choices)) = state_count)) (PreH25 : (DPTablePrefix rows lens count state_count choices )) (PreH26 : (GreedyOutputPrefix rows lens count mask output )),
  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.full ( &( "best_first" ) ) state_count choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.seg result 0 result_length output )
  **  (IntArray.undef_seg result result_length (sum (lens)) )
|--
  “ (mask <> 0) ”
  &&  “ (state_count = (Z.shiftl (1) (count))) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (0 <= mask) ”
  &&  “ (mask < state_count) ”
  &&  “ (result_length = ((@Zlength Z) (output))) ”
  &&  “ (0 <= result_length) ”
  &&  “ (result_length <= (sum (lens))) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (((@Zlength Z) (lens)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ (FlatRows flat rows count number_width ) ”
  &&  “ (((@Zlength Z) (choices)) = state_count) ”
  &&  “ (DPTablePrefix rows lens count state_count choices ) ”
  &&  “ (GreedyOutputPrefix rows lens count mask output ) ”
  &&  (((( &( "best_first" ) ) + (mask * sizeof(INT)))) # Int  |-> (Znth mask choices 0))
  **  (IntArray.missing_i ( &( "best_first" ) ) mask 0 state_count choices )
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.seg result 0 result_length output )
  **  (IntArray.undef_seg result result_length (sum (lens)) )
.

Definition concatenating_numbers_dp_partial_solve_wit_8 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (choices: (@list Z)) (prior: (@list Z)) (output: (@list Z)) (state_count: Z) (mask: Z) (first: Z) (position: Z) (result_length: Z)  (PreH1 : (state_count = (Z.shiftl (1) (count)))) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (1 <= (sum (lens)))) (PreH7 : ((sum (lens)) <= 200)) (PreH8 : (1 <= mask)) (PreH9 : (mask < state_count)) (PreH10 : (((@Zlength Z) (choices)) = state_count)) (PreH11 : (first = ((@Znth Z) (mask) (choices) (0)))) (PreH12 : (0 <= first)) (PreH13 : (first < count)) (PreH14 : (0 <= position)) (PreH15 : (position <= ((@Znth Z) (first) (lens) (0)))) (PreH16 : (1 <= ((@Znth Z) (first) (lens) (0)))) (PreH17 : (((@Znth Z) (first) (lens) (0)) <= number_width)) (PreH18 : (result_length = ((@Zlength Z) (output)))) (PreH19 : (0 <= result_length)) (PreH20 : ((result_length + (((@Znth Z) (first) (lens) (0)) - position ) ) <= (sum (lens)))) (PreH21 : (((@Zlength (@list Z)) (rows)) = count)) (PreH22 : (((@Zlength Z) (lens)) = count)) (PreH23 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH24 : ((@Forall Z) (Z.le (1)) lens )) (PreH25 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH26 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH27 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH28 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH29 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH30 : (FlatRows flat rows count number_width )) (PreH31 : (DPTablePrefix rows lens count state_count choices )) (PreH32 : (BestIndexForMask rows lens count mask first )) (PreH33 : (GreedyOutputPrefix rows lens count mask prior )) (PreH34 : (AppendRowPrefix rows lens prior first position output )),
  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.full ( &( "best_first" ) ) state_count choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.seg result 0 result_length output )
  **  (IntArray.undef_seg result result_length (sum (lens)) )
|--
  “ (state_count = (Z.shiftl (1) (count))) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (1 <= mask) ”
  &&  “ (mask < state_count) ”
  &&  “ (((@Zlength Z) (choices)) = state_count) ”
  &&  “ (first = ((@Znth Z) (mask) (choices) (0))) ”
  &&  “ (0 <= first) ”
  &&  “ (first < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= ((@Znth Z) (first) (lens) (0))) ”
  &&  “ (1 <= ((@Znth Z) (first) (lens) (0))) ”
  &&  “ (((@Znth Z) (first) (lens) (0)) <= number_width) ”
  &&  “ (result_length = ((@Zlength Z) (output))) ”
  &&  “ (0 <= result_length) ”
  &&  “ ((result_length + (((@Znth Z) (first) (lens) (0)) - position ) ) <= (sum (lens))) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (((@Zlength Z) (lens)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ (FlatRows flat rows count number_width ) ”
  &&  “ (DPTablePrefix rows lens count state_count choices ) ”
  &&  “ (BestIndexForMask rows lens count mask first ) ”
  &&  “ (GreedyOutputPrefix rows lens count mask prior ) ”
  &&  “ (AppendRowPrefix rows lens prior first position output ) ”
  &&  (((lengths + (first * sizeof(INT)))) # Int  |-> (Znth first lens 0))
  **  (IntArray.missing_i lengths first 0 count lens )
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full ( &( "best_first" ) ) state_count choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.seg result 0 result_length output )
  **  (IntArray.undef_seg result result_length (sum (lens)) )
.

Definition concatenating_numbers_dp_partial_solve_wit_9 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (choices: (@list Z)) (prior: (@list Z)) (output: (@list Z)) (state_count: Z) (mask: Z) (first: Z) (position: Z) (result_length: Z)  (PreH1 : (0 <= ((first * number_width ) + position ))) (PreH2 : (((first * number_width ) + position ) < (count * number_width ))) (PreH3 : (0 <= result_length)) (PreH4 : (result_length < (sum (lens)))) (PreH5 : (mask <= INT_MAX)) (PreH6 : (state_count <= INT_MAX)) (PreH7 : (mask >= INT_MIN)) (PreH8 : (state_count >= INT_MIN)) (PreH9 : (position < (Znth first lens 0))) (PreH10 : (state_count = (Z.shiftl (1) (count)))) (PreH11 : (1 <= count)) (PreH12 : (count <= 20)) (PreH13 : (1 <= number_width)) (PreH14 : (number_width <= 10)) (PreH15 : (1 <= (sum (lens)))) (PreH16 : ((sum (lens)) <= 200)) (PreH17 : (1 <= mask)) (PreH18 : (mask < state_count)) (PreH19 : (((@Zlength Z) (choices)) = state_count)) (PreH20 : (first = ((@Znth Z) (mask) (choices) (0)))) (PreH21 : (0 <= first)) (PreH22 : (first < count)) (PreH23 : (0 <= position)) (PreH24 : (position <= ((@Znth Z) (first) (lens) (0)))) (PreH25 : (1 <= ((@Znth Z) (first) (lens) (0)))) (PreH26 : (((@Znth Z) (first) (lens) (0)) <= number_width)) (PreH27 : (result_length = ((@Zlength Z) (output)))) (PreH28 : (0 <= result_length)) (PreH29 : ((result_length + (((@Znth Z) (first) (lens) (0)) - position ) ) <= (sum (lens)))) (PreH30 : (((@Zlength (@list Z)) (rows)) = count)) (PreH31 : (((@Zlength Z) (lens)) = count)) (PreH32 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH33 : ((@Forall Z) (Z.le (1)) lens )) (PreH34 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH35 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH36 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH37 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH38 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH39 : (FlatRows flat rows count number_width )) (PreH40 : (DPTablePrefix rows lens count state_count choices )) (PreH41 : (BestIndexForMask rows lens count mask first )) (PreH42 : (GreedyOutputPrefix rows lens count mask prior )) (PreH43 : (AppendRowPrefix rows lens prior first position output )),
  (IntArray.full lengths count lens )
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full ( &( "best_first" ) ) state_count choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.seg result 0 result_length output )
  **  (IntArray.undef_seg result result_length (sum (lens)) )
|--
  “ (0 <= ((first * number_width ) + position )) ”
  &&  “ (((first * number_width ) + position ) < (count * number_width )) ”
  &&  “ (0 <= result_length) ”
  &&  “ (result_length < (sum (lens))) ”
  &&  “ (mask <= INT_MAX) ”
  &&  “ (state_count <= INT_MAX) ”
  &&  “ (mask >= INT_MIN) ”
  &&  “ (state_count >= INT_MIN) ”
  &&  “ (position < (Znth first lens 0)) ”
  &&  “ (state_count = (Z.shiftl (1) (count))) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (1 <= mask) ”
  &&  “ (mask < state_count) ”
  &&  “ (((@Zlength Z) (choices)) = state_count) ”
  &&  “ (first = ((@Znth Z) (mask) (choices) (0))) ”
  &&  “ (0 <= first) ”
  &&  “ (first < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= ((@Znth Z) (first) (lens) (0))) ”
  &&  “ (1 <= ((@Znth Z) (first) (lens) (0))) ”
  &&  “ (((@Znth Z) (first) (lens) (0)) <= number_width) ”
  &&  “ (result_length = ((@Zlength Z) (output))) ”
  &&  “ (0 <= result_length) ”
  &&  “ ((result_length + (((@Znth Z) (first) (lens) (0)) - position ) ) <= (sum (lens))) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (((@Zlength Z) (lens)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ (FlatRows flat rows count number_width ) ”
  &&  “ (DPTablePrefix rows lens count state_count choices ) ”
  &&  “ (BestIndexForMask rows lens count mask first ) ”
  &&  “ (GreedyOutputPrefix rows lens count mask prior ) ”
  &&  “ (AppendRowPrefix rows lens prior first position output ) ”
  &&  (((numbers + (((first * number_width ) + position ) * sizeof(INT)))) # Int  |-> (Znth ((first * number_width ) + position ) flat 0))
  **  (IntArray.missing_i numbers ((first * number_width ) + position ) 0 (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.full ( &( "best_first" ) ) state_count choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.seg result 0 result_length output )
  **  (IntArray.undef_seg result result_length (sum (lens)) )
.

Definition concatenating_numbers_dp_partial_solve_wit_10 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (choices: (@list Z)) (prior: (@list Z)) (output: (@list Z)) (state_count: Z) (mask: Z) (first: Z) (position: Z) (result_length: Z)  (PreH1 : (0 <= ((first * number_width ) + position ))) (PreH2 : (((first * number_width ) + position ) < (count * number_width ))) (PreH3 : (0 <= result_length)) (PreH4 : (result_length < (sum (lens)))) (PreH5 : (mask <= INT_MAX)) (PreH6 : (state_count <= INT_MAX)) (PreH7 : (mask >= INT_MIN)) (PreH8 : (state_count >= INT_MIN)) (PreH9 : (position < (Znth first lens 0))) (PreH10 : (state_count = (Z.shiftl (1) (count)))) (PreH11 : (1 <= count)) (PreH12 : (count <= 20)) (PreH13 : (1 <= number_width)) (PreH14 : (number_width <= 10)) (PreH15 : (1 <= (sum (lens)))) (PreH16 : ((sum (lens)) <= 200)) (PreH17 : (1 <= mask)) (PreH18 : (mask < state_count)) (PreH19 : (((@Zlength Z) (choices)) = state_count)) (PreH20 : (first = ((@Znth Z) (mask) (choices) (0)))) (PreH21 : (0 <= first)) (PreH22 : (first < count)) (PreH23 : (0 <= position)) (PreH24 : (position <= ((@Znth Z) (first) (lens) (0)))) (PreH25 : (1 <= ((@Znth Z) (first) (lens) (0)))) (PreH26 : (((@Znth Z) (first) (lens) (0)) <= number_width)) (PreH27 : (result_length = ((@Zlength Z) (output)))) (PreH28 : (0 <= result_length)) (PreH29 : ((result_length + (((@Znth Z) (first) (lens) (0)) - position ) ) <= (sum (lens)))) (PreH30 : (((@Zlength (@list Z)) (rows)) = count)) (PreH31 : (((@Zlength Z) (lens)) = count)) (PreH32 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH33 : ((@Forall Z) (Z.le (1)) lens )) (PreH34 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH35 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH36 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH37 : ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH38 : ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) )) (PreH39 : (FlatRows flat rows count number_width )) (PreH40 : (DPTablePrefix rows lens count state_count choices )) (PreH41 : (BestIndexForMask rows lens count mask first )) (PreH42 : (GreedyOutputPrefix rows lens count mask prior )) (PreH43 : (AppendRowPrefix rows lens prior first position output )),
  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.full ( &( "best_first" ) ) state_count choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.seg result 0 result_length output )
  **  (IntArray.undef_seg result result_length (sum (lens)) )
|--
  “ (0 <= ((first * number_width ) + position )) ”
  &&  “ (((first * number_width ) + position ) < (count * number_width )) ”
  &&  “ (0 <= result_length) ”
  &&  “ (result_length < (sum (lens))) ”
  &&  “ (mask <= INT_MAX) ”
  &&  “ (state_count <= INT_MAX) ”
  &&  “ (mask >= INT_MIN) ”
  &&  “ (state_count >= INT_MIN) ”
  &&  “ (position < (Znth first lens 0)) ”
  &&  “ (state_count = (Z.shiftl (1) (count))) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (1 <= mask) ”
  &&  “ (mask < state_count) ”
  &&  “ (((@Zlength Z) (choices)) = state_count) ”
  &&  “ (first = ((@Znth Z) (mask) (choices) (0))) ”
  &&  “ (0 <= first) ”
  &&  “ (first < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= ((@Znth Z) (first) (lens) (0))) ”
  &&  “ (1 <= ((@Znth Z) (first) (lens) (0))) ”
  &&  “ (((@Znth Z) (first) (lens) (0)) <= number_width) ”
  &&  “ (result_length = ((@Zlength Z) (output))) ”
  &&  “ (0 <= result_length) ”
  &&  “ ((result_length + (((@Znth Z) (first) (lens) (0)) - position ) ) <= (sum (lens))) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (((@Zlength Z) (lens)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ (FlatRows flat rows count number_width ) ”
  &&  “ (DPTablePrefix rows lens count state_count choices ) ”
  &&  “ (BestIndexForMask rows lens count mask first ) ”
  &&  “ (GreedyOutputPrefix rows lens count mask prior ) ”
  &&  “ (AppendRowPrefix rows lens prior first position output ) ”
  &&  (((result + (result_length * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg result (result_length + 1 ) (sum (lens)) )
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.full ( &( "best_first" ) ) state_count choices )
  **  (IntArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576 )
  **  (IntArray.seg result 0 result_length output )
.

Module Type VC_Correct.

Include array2_Strategy_Correct.

Axiom proof_of_compare_concatenated_order_safety_wit_1 : compare_concatenated_order_safety_wit_1.
Axiom proof_of_compare_concatenated_order_safety_wit_2 : compare_concatenated_order_safety_wit_2.
Axiom proof_of_compare_concatenated_order_safety_wit_3 : compare_concatenated_order_safety_wit_3.
Axiom proof_of_compare_concatenated_order_safety_wit_4 : compare_concatenated_order_safety_wit_4.
Axiom proof_of_compare_concatenated_order_safety_wit_5 : compare_concatenated_order_safety_wit_5.
Axiom proof_of_compare_concatenated_order_safety_wit_6 : compare_concatenated_order_safety_wit_6.
Axiom proof_of_compare_concatenated_order_safety_wit_7 : compare_concatenated_order_safety_wit_7.
Axiom proof_of_compare_concatenated_order_safety_wit_8 : compare_concatenated_order_safety_wit_8.
Axiom proof_of_compare_concatenated_order_safety_wit_9 : compare_concatenated_order_safety_wit_9.
Axiom proof_of_compare_concatenated_order_safety_wit_10 : compare_concatenated_order_safety_wit_10.
Axiom proof_of_compare_concatenated_order_safety_wit_11 : compare_concatenated_order_safety_wit_11.
Axiom proof_of_compare_concatenated_order_safety_wit_12 : compare_concatenated_order_safety_wit_12.
Axiom proof_of_compare_concatenated_order_safety_wit_13 : compare_concatenated_order_safety_wit_13.
Axiom proof_of_compare_concatenated_order_safety_wit_14 : compare_concatenated_order_safety_wit_14.
Axiom proof_of_compare_concatenated_order_safety_wit_15 : compare_concatenated_order_safety_wit_15.
Axiom proof_of_compare_concatenated_order_safety_wit_16 : compare_concatenated_order_safety_wit_16.
Axiom proof_of_compare_concatenated_order_safety_wit_17 : compare_concatenated_order_safety_wit_17.
Axiom proof_of_compare_concatenated_order_safety_wit_18 : compare_concatenated_order_safety_wit_18.
Axiom proof_of_compare_concatenated_order_entail_wit_1 : compare_concatenated_order_entail_wit_1.
Axiom proof_of_compare_concatenated_order_entail_wit_2 : compare_concatenated_order_entail_wit_2.
Axiom proof_of_compare_concatenated_order_entail_wit_3 : compare_concatenated_order_entail_wit_3.
Axiom proof_of_compare_concatenated_order_entail_wit_4_1 : compare_concatenated_order_entail_wit_4_1.
Axiom proof_of_compare_concatenated_order_entail_wit_4_2 : compare_concatenated_order_entail_wit_4_2.
Axiom proof_of_compare_concatenated_order_entail_wit_5 : compare_concatenated_order_entail_wit_5.
Axiom proof_of_compare_concatenated_order_entail_wit_6 : compare_concatenated_order_entail_wit_6.
Axiom proof_of_compare_concatenated_order_entail_wit_7_1 : compare_concatenated_order_entail_wit_7_1.
Axiom proof_of_compare_concatenated_order_entail_wit_7_2 : compare_concatenated_order_entail_wit_7_2.
Axiom proof_of_compare_concatenated_order_entail_wit_8 : compare_concatenated_order_entail_wit_8.
Axiom proof_of_compare_concatenated_order_return_wit_1 : compare_concatenated_order_return_wit_1.
Axiom proof_of_compare_concatenated_order_return_wit_2 : compare_concatenated_order_return_wit_2.
Axiom proof_of_compare_concatenated_order_return_wit_3 : compare_concatenated_order_return_wit_3.
Axiom proof_of_compare_concatenated_order_partial_solve_wit_1 : compare_concatenated_order_partial_solve_wit_1.
Axiom proof_of_compare_concatenated_order_partial_solve_wit_2 : compare_concatenated_order_partial_solve_wit_2.
Axiom proof_of_compare_concatenated_order_partial_solve_wit_3 : compare_concatenated_order_partial_solve_wit_3.
Axiom proof_of_compare_concatenated_order_partial_solve_wit_4 : compare_concatenated_order_partial_solve_wit_4.
Axiom proof_of_compare_concatenated_order_partial_solve_wit_5 : compare_concatenated_order_partial_solve_wit_5.
Axiom proof_of_compare_concatenated_order_partial_solve_wit_6 : compare_concatenated_order_partial_solve_wit_6.
Axiom proof_of_concatenating_numbers_dp_safety_wit_1 : concatenating_numbers_dp_safety_wit_1.
Axiom proof_of_concatenating_numbers_dp_safety_wit_2 : concatenating_numbers_dp_safety_wit_2.
Axiom proof_of_concatenating_numbers_dp_safety_wit_3 : concatenating_numbers_dp_safety_wit_3.
Axiom proof_of_concatenating_numbers_dp_safety_wit_4 : concatenating_numbers_dp_safety_wit_4.
Axiom proof_of_concatenating_numbers_dp_safety_wit_5 : concatenating_numbers_dp_safety_wit_5.
Axiom proof_of_concatenating_numbers_dp_safety_wit_6 : concatenating_numbers_dp_safety_wit_6.
Axiom proof_of_concatenating_numbers_dp_safety_wit_7 : concatenating_numbers_dp_safety_wit_7.
Axiom proof_of_concatenating_numbers_dp_safety_wit_8 : concatenating_numbers_dp_safety_wit_8.
Axiom proof_of_concatenating_numbers_dp_safety_wit_9 : concatenating_numbers_dp_safety_wit_9.
Axiom proof_of_concatenating_numbers_dp_safety_wit_10 : concatenating_numbers_dp_safety_wit_10.
Axiom proof_of_concatenating_numbers_dp_safety_wit_11 : concatenating_numbers_dp_safety_wit_11.
Axiom proof_of_concatenating_numbers_dp_safety_wit_12 : concatenating_numbers_dp_safety_wit_12.
Axiom proof_of_concatenating_numbers_dp_safety_wit_13 : concatenating_numbers_dp_safety_wit_13.
Axiom proof_of_concatenating_numbers_dp_safety_wit_14 : concatenating_numbers_dp_safety_wit_14.
Axiom proof_of_concatenating_numbers_dp_safety_wit_15 : concatenating_numbers_dp_safety_wit_15.
Axiom proof_of_concatenating_numbers_dp_safety_wit_16 : concatenating_numbers_dp_safety_wit_16.
Axiom proof_of_concatenating_numbers_dp_safety_wit_17 : concatenating_numbers_dp_safety_wit_17.
Axiom proof_of_concatenating_numbers_dp_safety_wit_18 : concatenating_numbers_dp_safety_wit_18.
Axiom proof_of_concatenating_numbers_dp_safety_wit_19 : concatenating_numbers_dp_safety_wit_19.
Axiom proof_of_concatenating_numbers_dp_safety_wit_20 : concatenating_numbers_dp_safety_wit_20.
Axiom proof_of_concatenating_numbers_dp_safety_wit_21 : concatenating_numbers_dp_safety_wit_21.
Axiom proof_of_concatenating_numbers_dp_safety_wit_22 : concatenating_numbers_dp_safety_wit_22.
Axiom proof_of_concatenating_numbers_dp_safety_wit_23 : concatenating_numbers_dp_safety_wit_23.
Axiom proof_of_concatenating_numbers_dp_safety_wit_24 : concatenating_numbers_dp_safety_wit_24.
Axiom proof_of_concatenating_numbers_dp_safety_wit_25 : concatenating_numbers_dp_safety_wit_25.
Axiom proof_of_concatenating_numbers_dp_safety_wit_26 : concatenating_numbers_dp_safety_wit_26.
Axiom proof_of_concatenating_numbers_dp_safety_wit_27 : concatenating_numbers_dp_safety_wit_27.
Axiom proof_of_concatenating_numbers_dp_safety_wit_28 : concatenating_numbers_dp_safety_wit_28.
Axiom proof_of_concatenating_numbers_dp_safety_wit_29 : concatenating_numbers_dp_safety_wit_29.
Axiom proof_of_concatenating_numbers_dp_safety_wit_30 : concatenating_numbers_dp_safety_wit_30.
Axiom proof_of_concatenating_numbers_dp_safety_wit_31 : concatenating_numbers_dp_safety_wit_31.
Axiom proof_of_concatenating_numbers_dp_safety_wit_32 : concatenating_numbers_dp_safety_wit_32.
Axiom proof_of_concatenating_numbers_dp_safety_wit_33 : concatenating_numbers_dp_safety_wit_33.
Axiom proof_of_concatenating_numbers_dp_entail_wit_1 : concatenating_numbers_dp_entail_wit_1.
Axiom proof_of_concatenating_numbers_dp_entail_wit_2 : concatenating_numbers_dp_entail_wit_2.
Axiom proof_of_concatenating_numbers_dp_entail_wit_3 : concatenating_numbers_dp_entail_wit_3.
Axiom proof_of_concatenating_numbers_dp_entail_wit_4 : concatenating_numbers_dp_entail_wit_4.
Axiom proof_of_concatenating_numbers_dp_entail_wit_5 : concatenating_numbers_dp_entail_wit_5.
Axiom proof_of_concatenating_numbers_dp_entail_wit_6_1 : concatenating_numbers_dp_entail_wit_6_1.
Axiom proof_of_concatenating_numbers_dp_entail_wit_6_2 : concatenating_numbers_dp_entail_wit_6_2.
Axiom proof_of_concatenating_numbers_dp_entail_wit_6_3 : concatenating_numbers_dp_entail_wit_6_3.
Axiom proof_of_concatenating_numbers_dp_entail_wit_7 : concatenating_numbers_dp_entail_wit_7.
Axiom proof_of_concatenating_numbers_dp_entail_wit_8 : concatenating_numbers_dp_entail_wit_8.
Axiom proof_of_concatenating_numbers_dp_entail_wit_9 : concatenating_numbers_dp_entail_wit_9.
Axiom proof_of_concatenating_numbers_dp_entail_wit_10 : concatenating_numbers_dp_entail_wit_10.
Axiom proof_of_concatenating_numbers_dp_entail_wit_11 : concatenating_numbers_dp_entail_wit_11.
Axiom proof_of_concatenating_numbers_dp_entail_wit_12 : concatenating_numbers_dp_entail_wit_12.
Axiom proof_of_concatenating_numbers_dp_entail_wit_13 : concatenating_numbers_dp_entail_wit_13.
Axiom proof_of_concatenating_numbers_dp_return_wit_1 : concatenating_numbers_dp_return_wit_1.
Axiom proof_of_concatenating_numbers_dp_partial_solve_wit_1 : concatenating_numbers_dp_partial_solve_wit_1.
Axiom proof_of_concatenating_numbers_dp_partial_solve_wit_2 : concatenating_numbers_dp_partial_solve_wit_2.
Axiom proof_of_concatenating_numbers_dp_partial_solve_wit_3 : concatenating_numbers_dp_partial_solve_wit_3.
Axiom proof_of_concatenating_numbers_dp_partial_solve_wit_4 : concatenating_numbers_dp_partial_solve_wit_4.
Axiom proof_of_concatenating_numbers_dp_partial_solve_wit_5 : concatenating_numbers_dp_partial_solve_wit_5.
Axiom proof_of_concatenating_numbers_dp_partial_solve_wit_6 : concatenating_numbers_dp_partial_solve_wit_6.
Axiom proof_of_concatenating_numbers_dp_partial_solve_wit_7 : concatenating_numbers_dp_partial_solve_wit_7.
Axiom proof_of_concatenating_numbers_dp_partial_solve_wit_8 : concatenating_numbers_dp_partial_solve_wit_8.
Axiom proof_of_concatenating_numbers_dp_partial_solve_wit_9 : concatenating_numbers_dp_partial_solve_wit_9.
Axiom proof_of_concatenating_numbers_dp_partial_solve_wit_10 : concatenating_numbers_dp_partial_solve_wit_10.

End VC_Correct.
