From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_lib.
Local Open Scope sac.

Module Specs.
Module choir_singing.
Definition default : naive_C_Rules.Spec ([ * i32; i32], i32)%ctype :=
  fun F =>
ALL (heights: (@list Z)),
HoareFun ([ * i32; i32], i32)%ctype
  (fun '((_ as nums), (_ as numsSize)) =>
  (“ (2 <= numsSize) ”
  &&  “ (numsSize <= 100) ”
  &&  “ (((@Zlength Z) (heights)) = numsSize) ”
  &&  “ ((@Forall Z) (Z.le (130)) heights ) ”
  &&  “ ((@Forall Z) (Z.ge (230)) heights ) ”
  &&  (IntArray.full nums numsSize heights )))
  (fun '((_ as nums), (_ as numsSize)) retval =>
  (“ (ChoirMinimumRemovals heights retval ) ”
  &&  (IntArray.full nums numsSize heights )))
  F.
End choir_singing.
End Specs.

Module FnPtrSpec.
Module choir_singing.
Definition default : Assertion :=
  func_ptr_spec ( &( "choir_singing" ) ) Specs.choir_singing.default.
End choir_singing.
End FnPtrSpec.

(*----- Function choir_singing -----*)

Definition choir_singing_safety_wit_1 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z)  (PreH1 : (2 <= numsSize)) (PreH2 : (numsSize <= 100)) (PreH3 : (((@Zlength Z) (heights)) = numsSize)) (PreH4 : ((@Forall Z) (Z.le (130)) heights )) (PreH5 : ((@Forall Z) (Z.ge (230)) heights )),
  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.undef_full ( &( "dp_right" ) ) 100 )
  **  (IntArray.undef_full ( &( "dp_left" ) ) 100 )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  (IntArray.full nums numsSize heights )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition choir_singing_safety_wit_2 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_written: (@list Z)) (right_written: (@list Z)) (i: Z)  (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Z) (heights)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : ((@Forall Z) ((@eq Z) (1)) left_written )) (PreH8 : ((@Forall Z) ((@eq Z) (1)) right_written )),
  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.seg ( &( "dp_left" ) ) 0 i left_written )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) i numsSize )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.seg ( &( "dp_right" ) ) 0 i right_written )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) i numsSize )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition choir_singing_safety_wit_3 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_written: (@list Z)) (right_written: (@list Z)) (i: Z)  (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Z) (heights)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : ((@Forall Z) ((@eq Z) (1)) left_written )) (PreH8 : ((@Forall Z) ((@eq Z) (1)) right_written )),
  (IntArray.seg ( &( "dp_left" ) ) 0 (i + 1 ) ((@app Z) (left_written) (((@cons Z) (1) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) (i + 1 ) numsSize )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.seg ( &( "dp_right" ) ) 0 i right_written )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) i numsSize )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition choir_singing_safety_wit_4 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_written: (@list Z)) (right_written: (@list Z)) (i: Z)  (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Z) (heights)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : ((@Forall Z) ((@eq Z) (1)) left_written )) (PreH8 : ((@Forall Z) ((@eq Z) (1)) right_written )),
  (IntArray.seg ( &( "dp_right" ) ) 0 (i + 1 ) ((@app Z) (right_written) (((@cons Z) (1) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) (i + 1 ) numsSize )
  **  (IntArray.seg ( &( "dp_left" ) ) 0 (i + 1 ) ((@app Z) (left_written) (((@cons Z) (1) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) (i + 1 ) numsSize )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition choir_singing_safety_wit_5 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_written: (@list Z)) (right_written: (@list Z)) (i: Z)  (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Z) (heights)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : ((@Forall Z) ((@eq Z) (1)) left_written )) (PreH8 : ((@Forall Z) ((@eq Z) (1)) right_written )),
  (IntArray.seg ( &( "dp_right" ) ) 0 (i + 1 ) ((@app Z) (right_written) (((@cons Z) (1) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) (i + 1 ) numsSize )
  **  (IntArray.seg ( &( "dp_left" ) ) 0 (i + 1 ) ((@app Z) (left_written) (((@cons Z) (1) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) (i + 1 ) numsSize )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition choir_singing_safety_wit_6 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_written: (@list Z)) (right_written: (@list Z)) (i: Z)  (PreH1 : (i >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Z) (heights)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : ((@Forall Z) ((@eq Z) (1)) left_written )) (PreH8 : ((@Forall Z) ((@eq Z) (1)) right_written )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.seg ( &( "dp_left" ) ) 0 i left_written )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) i numsSize )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.seg ( &( "dp_right" ) ) 0 i right_written )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) i numsSize )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition choir_singing_safety_wit_7 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z)  (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Z) (heights)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (ChoirDPLeftPrefix heights left_values i )) (PreH8 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition choir_singing_safety_wit_8 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z)  (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Z) (heights)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (ChoirDPLeftPrefix heights left_values i )) (PreH8 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition choir_singing_safety_wit_9 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (1 <= numsSize)) (PreH2 : (numsSize <= 100)) (PreH3 : (((@Zlength Z) (heights)) = numsSize)) (PreH4 : (0 <= i)) (PreH5 : (i < numsSize)) (PreH6 : ((-1) <= j)) (PreH7 : (j < i)) (PreH8 : (ChoirLeftInnerProgress heights left_values i (j + 1 ) )) (PreH9 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition choir_singing_safety_wit_10 :=
(
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j heights 0) < (Znth i heights 0))) (PreH2 : (j >= 0)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Z) (heights)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((-1) <= j)) (PreH9 : (j < i)) (PreH10 : (ChoirLeftInnerProgress heights left_values i (j + 1 ) )) (PreH11 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.full nums numsSize heights )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ (((Znth j left_values 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth j left_values 0) + 1 )) ”
) \/
(
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j heights 0) < (Znth i heights 0))) (PreH2 : (j >= 0)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Z) (heights)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((-1) <= j)) (PreH9 : (j < i)) (PreH10 : (ChoirLeftInnerProgress heights left_values i (j + 1 ) )) (PreH11 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.full nums numsSize heights )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ (((Znth j left_values 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth j left_values 0) + 1 )) ”
).

Definition choir_singing_safety_wit_10_split_goal_1 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j heights 0) < (Znth i heights 0))) (PreH2 : (j >= 0)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Z) (heights)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((-1) <= j)) (PreH9 : (j < i)) (PreH10 : (ChoirLeftInnerProgress heights left_values i (j + 1 ) )) (PreH11 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.full nums numsSize heights )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ (((Znth j left_values 0) + 1 ) <= INT_MAX) ”
.

Definition choir_singing_safety_wit_10_split_goal_2 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j heights 0) < (Znth i heights 0))) (PreH2 : (j >= 0)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Z) (heights)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((-1) <= j)) (PreH9 : (j < i)) (PreH10 : (ChoirLeftInnerProgress heights left_values i (j + 1 ) )) (PreH11 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.full nums numsSize heights )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ ((INT_MIN) <= ((Znth j left_values 0) + 1 )) ”
.

Definition choir_singing_safety_wit_11 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j heights 0) < (Znth i heights 0))) (PreH2 : (j >= 0)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Z) (heights)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((-1) <= j)) (PreH9 : (j < i)) (PreH10 : (ChoirLeftInnerProgress heights left_values i (j + 1 ) )) (PreH11 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.full nums numsSize heights )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition choir_singing_safety_wit_12 :=
(
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j left_values 0) + 1 ) > (Znth i left_values 0))) (PreH2 : ((Znth j heights 0) < (Znth i heights 0))) (PreH3 : (j >= 0)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Z) (heights)) = numsSize)) (PreH7 : (0 <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((-1) <= j)) (PreH10 : (j < i)) (PreH11 : (ChoirLeftInnerProgress heights left_values i (j + 1 ) )) (PreH12 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.full nums numsSize heights )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ (((Znth j left_values 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth j left_values 0) + 1 )) ”
) \/
(
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j left_values 0) + 1 ) > (Znth i left_values 0))) (PreH2 : ((Znth j heights 0) < (Znth i heights 0))) (PreH3 : (j >= 0)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Z) (heights)) = numsSize)) (PreH7 : (0 <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((-1) <= j)) (PreH10 : (j < i)) (PreH11 : (ChoirLeftInnerProgress heights left_values i (j + 1 ) )) (PreH12 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.full nums numsSize heights )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ (((Znth j left_values 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth j left_values 0) + 1 )) ”
).

Definition choir_singing_safety_wit_12_split_goal_1 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j left_values 0) + 1 ) > (Znth i left_values 0))) (PreH2 : ((Znth j heights 0) < (Znth i heights 0))) (PreH3 : (j >= 0)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Z) (heights)) = numsSize)) (PreH7 : (0 <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((-1) <= j)) (PreH10 : (j < i)) (PreH11 : (ChoirLeftInnerProgress heights left_values i (j + 1 ) )) (PreH12 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.full nums numsSize heights )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ (((Znth j left_values 0) + 1 ) <= INT_MAX) ”
.

Definition choir_singing_safety_wit_12_split_goal_2 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j left_values 0) + 1 ) > (Znth i left_values 0))) (PreH2 : ((Znth j heights 0) < (Znth i heights 0))) (PreH3 : (j >= 0)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Z) (heights)) = numsSize)) (PreH7 : (0 <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((-1) <= j)) (PreH10 : (j < i)) (PreH11 : (ChoirLeftInnerProgress heights left_values i (j + 1 ) )) (PreH12 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.full nums numsSize heights )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ ((INT_MIN) <= ((Znth j left_values 0) + 1 )) ”
.

Definition choir_singing_safety_wit_13 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j left_values 0) + 1 ) > (Znth i left_values 0))) (PreH2 : ((Znth j heights 0) < (Znth i heights 0))) (PreH3 : (j >= 0)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Z) (heights)) = numsSize)) (PreH7 : (0 <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((-1) <= j)) (PreH10 : (j < i)) (PreH11 : (ChoirLeftInnerProgress heights left_values i (j + 1 ) )) (PreH12 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.full nums numsSize heights )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition choir_singing_safety_wit_14 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j left_values 0) + 1 ) > (Znth i left_values 0))) (PreH2 : ((Znth j heights 0) < (Znth i heights 0))) (PreH3 : (j >= 0)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Z) (heights)) = numsSize)) (PreH7 : (0 <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((-1) <= j)) (PreH10 : (j < i)) (PreH11 : (ChoirLeftInnerProgress heights left_values i (j + 1 ) )) (PreH12 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (IntArray.full ( &( "dp_left" ) ) numsSize ((@replace_Znth Z) (i) (((Znth j left_values 0) + 1 )) (left_values)) )
  **  (IntArray.full nums numsSize heights )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ ((j - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition choir_singing_safety_wit_15 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j left_values 0) + 1 ) > (Znth i left_values 0))) (PreH2 : ((Znth j heights 0) < (Znth i heights 0))) (PreH3 : (j >= 0)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Z) (heights)) = numsSize)) (PreH7 : (0 <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((-1) <= j)) (PreH10 : (j < i)) (PreH11 : (ChoirLeftInnerProgress heights left_values i (j + 1 ) )) (PreH12 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (IntArray.full ( &( "dp_left" ) ) numsSize ((@replace_Znth Z) (i) (((Znth j left_values 0) + 1 )) (left_values)) )
  **  (IntArray.full nums numsSize heights )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition choir_singing_safety_wit_16 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j heights 0) >= (Znth i heights 0))) (PreH2 : (j >= 0)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Z) (heights)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((-1) <= j)) (PreH9 : (j < i)) (PreH10 : (ChoirLeftInnerProgress heights left_values i (j + 1 ) )) (PreH11 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (IntArray.full nums numsSize heights )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ ((j - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition choir_singing_safety_wit_17 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j heights 0) >= (Znth i heights 0))) (PreH2 : (j >= 0)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Z) (heights)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((-1) <= j)) (PreH9 : (j < i)) (PreH10 : (ChoirLeftInnerProgress heights left_values i (j + 1 ) )) (PreH11 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (IntArray.full nums numsSize heights )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition choir_singing_safety_wit_18 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j left_values 0) + 1 ) <= (Znth i left_values 0))) (PreH2 : ((Znth j heights 0) < (Znth i heights 0))) (PreH3 : (j >= 0)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Z) (heights)) = numsSize)) (PreH7 : (0 <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((-1) <= j)) (PreH10 : (j < i)) (PreH11 : (ChoirLeftInnerProgress heights left_values i (j + 1 ) )) (PreH12 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.full nums numsSize heights )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ ((j - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition choir_singing_safety_wit_19 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j left_values 0) + 1 ) <= (Znth i left_values 0))) (PreH2 : ((Znth j heights 0) < (Znth i heights 0))) (PreH3 : (j >= 0)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Z) (heights)) = numsSize)) (PreH7 : (0 <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((-1) <= j)) (PreH10 : (j < i)) (PreH11 : (ChoirLeftInnerProgress heights left_values i (j + 1 ) )) (PreH12 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.full nums numsSize heights )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition choir_singing_safety_wit_20 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j < 0)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Z) (heights)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((-1) <= j)) (PreH8 : (j < i)) (PreH9 : (ChoirLeftInnerProgress heights left_values i (j + 1 ) )) (PreH10 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition choir_singing_safety_wit_21 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j < 0)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Z) (heights)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((-1) <= j)) (PreH8 : (j < i)) (PreH9 : (ChoirLeftInnerProgress heights left_values i (j + 1 ) )) (PreH10 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition choir_singing_safety_wit_22 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z)  (PreH1 : (i >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Z) (heights)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (ChoirDPLeftPrefix heights left_values i )) (PreH8 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ ((numsSize - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (numsSize - 1 )) ”
.

Definition choir_singing_safety_wit_23 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z)  (PreH1 : (i >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Z) (heights)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (ChoirDPLeftPrefix heights left_values i )) (PreH8 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition choir_singing_safety_wit_24 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z)  (PreH1 : (1 <= numsSize)) (PreH2 : (numsSize <= 100)) (PreH3 : (((@Zlength Z) (heights)) = numsSize)) (PreH4 : (0 <= (i + 1 ))) (PreH5 : ((i + 1 ) <= numsSize)) (PreH6 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH7 : (ChoirDPRightSuffix heights right_values (i + 1 ) )),
  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition choir_singing_safety_wit_25 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z)  (PreH1 : (i >= 0)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Z) (heights)) = numsSize)) (PreH5 : (0 <= (i + 1 ))) (PreH6 : ((i + 1 ) <= numsSize)) (PreH7 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH8 : (ChoirDPRightSuffix heights right_values (i + 1 ) )),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition choir_singing_safety_wit_26 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z)  (PreH1 : (i >= 0)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Z) (heights)) = numsSize)) (PreH5 : (0 <= (i + 1 ))) (PreH6 : ((i + 1 ) <= numsSize)) (PreH7 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH8 : (ChoirDPRightSuffix heights right_values (i + 1 ) )),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition choir_singing_safety_wit_27 :=
(
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j heights 0) < (Znth i heights 0))) (PreH2 : (j < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Z) (heights)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((i + 1 ) <= j)) (PreH9 : (j <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH11 : (ChoirRightInnerProgress heights right_values i j )),
  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.full nums numsSize heights )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ (((Znth j right_values 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth j right_values 0) + 1 )) ”
) \/
(
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j heights 0) < (Znth i heights 0))) (PreH2 : (j < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Z) (heights)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((i + 1 ) <= j)) (PreH9 : (j <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH11 : (ChoirRightInnerProgress heights right_values i j )),
  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.full nums numsSize heights )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ (((Znth j right_values 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth j right_values 0) + 1 )) ”
).

Definition choir_singing_safety_wit_27_split_goal_1 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j heights 0) < (Znth i heights 0))) (PreH2 : (j < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Z) (heights)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((i + 1 ) <= j)) (PreH9 : (j <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH11 : (ChoirRightInnerProgress heights right_values i j )),
  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.full nums numsSize heights )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ (((Znth j right_values 0) + 1 ) <= INT_MAX) ”
.

Definition choir_singing_safety_wit_27_split_goal_2 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j heights 0) < (Znth i heights 0))) (PreH2 : (j < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Z) (heights)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((i + 1 ) <= j)) (PreH9 : (j <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH11 : (ChoirRightInnerProgress heights right_values i j )),
  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.full nums numsSize heights )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ ((INT_MIN) <= ((Znth j right_values 0) + 1 )) ”
.

Definition choir_singing_safety_wit_28 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j heights 0) < (Znth i heights 0))) (PreH2 : (j < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Z) (heights)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((i + 1 ) <= j)) (PreH9 : (j <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH11 : (ChoirRightInnerProgress heights right_values i j )),
  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.full nums numsSize heights )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition choir_singing_safety_wit_29 :=
(
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j right_values 0) + 1 ) > (Znth i right_values 0))) (PreH2 : ((Znth j heights 0) < (Znth i heights 0))) (PreH3 : (j < numsSize)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Z) (heights)) = numsSize)) (PreH7 : (0 <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((i + 1 ) <= j)) (PreH10 : (j <= numsSize)) (PreH11 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH12 : (ChoirRightInnerProgress heights right_values i j )),
  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.full nums numsSize heights )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ (((Znth j right_values 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth j right_values 0) + 1 )) ”
) \/
(
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j right_values 0) + 1 ) > (Znth i right_values 0))) (PreH2 : ((Znth j heights 0) < (Znth i heights 0))) (PreH3 : (j < numsSize)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Z) (heights)) = numsSize)) (PreH7 : (0 <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((i + 1 ) <= j)) (PreH10 : (j <= numsSize)) (PreH11 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH12 : (ChoirRightInnerProgress heights right_values i j )),
  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.full nums numsSize heights )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ (((Znth j right_values 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth j right_values 0) + 1 )) ”
).

Definition choir_singing_safety_wit_29_split_goal_1 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j right_values 0) + 1 ) > (Znth i right_values 0))) (PreH2 : ((Znth j heights 0) < (Znth i heights 0))) (PreH3 : (j < numsSize)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Z) (heights)) = numsSize)) (PreH7 : (0 <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((i + 1 ) <= j)) (PreH10 : (j <= numsSize)) (PreH11 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH12 : (ChoirRightInnerProgress heights right_values i j )),
  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.full nums numsSize heights )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ (((Znth j right_values 0) + 1 ) <= INT_MAX) ”
.

Definition choir_singing_safety_wit_29_split_goal_2 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j right_values 0) + 1 ) > (Znth i right_values 0))) (PreH2 : ((Znth j heights 0) < (Znth i heights 0))) (PreH3 : (j < numsSize)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Z) (heights)) = numsSize)) (PreH7 : (0 <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((i + 1 ) <= j)) (PreH10 : (j <= numsSize)) (PreH11 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH12 : (ChoirRightInnerProgress heights right_values i j )),
  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.full nums numsSize heights )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ ((INT_MIN) <= ((Znth j right_values 0) + 1 )) ”
.

Definition choir_singing_safety_wit_30 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j right_values 0) + 1 ) > (Znth i right_values 0))) (PreH2 : ((Znth j heights 0) < (Znth i heights 0))) (PreH3 : (j < numsSize)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Z) (heights)) = numsSize)) (PreH7 : (0 <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((i + 1 ) <= j)) (PreH10 : (j <= numsSize)) (PreH11 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH12 : (ChoirRightInnerProgress heights right_values i j )),
  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.full nums numsSize heights )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition choir_singing_safety_wit_31 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j right_values 0) + 1 ) > (Znth i right_values 0))) (PreH2 : ((Znth j heights 0) < (Znth i heights 0))) (PreH3 : (j < numsSize)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Z) (heights)) = numsSize)) (PreH7 : (0 <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((i + 1 ) <= j)) (PreH10 : (j <= numsSize)) (PreH11 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH12 : (ChoirRightInnerProgress heights right_values i j )),
  (IntArray.full ( &( "dp_right" ) ) numsSize ((@replace_Znth Z) (i) (((Znth j right_values 0) + 1 )) (right_values)) )
  **  (IntArray.full nums numsSize heights )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition choir_singing_safety_wit_32 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j right_values 0) + 1 ) > (Znth i right_values 0))) (PreH2 : ((Znth j heights 0) < (Znth i heights 0))) (PreH3 : (j < numsSize)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Z) (heights)) = numsSize)) (PreH7 : (0 <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((i + 1 ) <= j)) (PreH10 : (j <= numsSize)) (PreH11 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH12 : (ChoirRightInnerProgress heights right_values i j )),
  (IntArray.full ( &( "dp_right" ) ) numsSize ((@replace_Znth Z) (i) (((Znth j right_values 0) + 1 )) (right_values)) )
  **  (IntArray.full nums numsSize heights )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition choir_singing_safety_wit_33 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j heights 0) >= (Znth i heights 0))) (PreH2 : (j < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Z) (heights)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((i + 1 ) <= j)) (PreH9 : (j <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH11 : (ChoirRightInnerProgress heights right_values i j )),
  (IntArray.full nums numsSize heights )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition choir_singing_safety_wit_34 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j heights 0) >= (Znth i heights 0))) (PreH2 : (j < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Z) (heights)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((i + 1 ) <= j)) (PreH9 : (j <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH11 : (ChoirRightInnerProgress heights right_values i j )),
  (IntArray.full nums numsSize heights )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition choir_singing_safety_wit_35 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j right_values 0) + 1 ) <= (Znth i right_values 0))) (PreH2 : ((Znth j heights 0) < (Znth i heights 0))) (PreH3 : (j < numsSize)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Z) (heights)) = numsSize)) (PreH7 : (0 <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((i + 1 ) <= j)) (PreH10 : (j <= numsSize)) (PreH11 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH12 : (ChoirRightInnerProgress heights right_values i j )),
  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.full nums numsSize heights )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition choir_singing_safety_wit_36 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j right_values 0) + 1 ) <= (Znth i right_values 0))) (PreH2 : ((Znth j heights 0) < (Znth i heights 0))) (PreH3 : (j < numsSize)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Z) (heights)) = numsSize)) (PreH7 : (0 <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((i + 1 ) <= j)) (PreH10 : (j <= numsSize)) (PreH11 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH12 : (ChoirRightInnerProgress heights right_values i j )),
  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.full nums numsSize heights )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition choir_singing_safety_wit_37 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Z) (heights)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((i + 1 ) <= j)) (PreH8 : (j <= numsSize)) (PreH9 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH10 : (ChoirRightInnerProgress heights right_values i j )),
  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition choir_singing_safety_wit_38 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Z) (heights)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((i + 1 ) <= j)) (PreH8 : (j <= numsSize)) (PreH9 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH10 : (ChoirRightInnerProgress heights right_values i j )),
  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition choir_singing_safety_wit_39 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z)  (PreH1 : (i < 0)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Z) (heights)) = numsSize)) (PreH5 : (0 <= (i + 1 ))) (PreH6 : ((i + 1 ) <= numsSize)) (PreH7 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH8 : (ChoirDPRightSuffix heights right_values (i + 1 ) )),
  ((( &( "max_choir" ) )) # Int  |->_)
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition choir_singing_safety_wit_40 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z)  (PreH1 : (i < 0)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Z) (heights)) = numsSize)) (PreH5 : (0 <= (i + 1 ))) (PreH6 : ((i + 1 ) <= numsSize)) (PreH7 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH8 : (ChoirDPRightSuffix heights right_values (i + 1 ) )),
  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "max_choir" ) )) # Int  |-> 0)
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition choir_singing_safety_wit_41 :=
(
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (k: Z) (max_choir: Z)  (PreH1 : (k < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Z) (heights)) = numsSize)) (PreH5 : (0 <= k)) (PreH6 : (k <= numsSize)) (PreH7 : (0 <= max_choir)) (PreH8 : (max_choir <= numsSize)) (PreH9 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH10 : (ChoirDPRightSuffix heights right_values 0 )) (PreH11 : (ChoirBestPrefix heights k max_choir )),
  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "max_choir" ) )) # Int  |-> max_choir)
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ (((Znth k left_values 0) + (Znth k right_values 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth k left_values 0) + (Znth k right_values 0) )) ”
) \/
(
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (k: Z) (max_choir: Z)  (PreH1 : (k < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Z) (heights)) = numsSize)) (PreH5 : (0 <= k)) (PreH6 : (k <= numsSize)) (PreH7 : (0 <= max_choir)) (PreH8 : (max_choir <= numsSize)) (PreH9 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH10 : (ChoirDPRightSuffix heights right_values 0 )) (PreH11 : (ChoirBestPrefix heights k max_choir )),
  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "max_choir" ) )) # Int  |-> max_choir)
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ (((Znth k left_values 0) + (Znth k right_values 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth k left_values 0) + (Znth k right_values 0) )) ”
).

Definition choir_singing_safety_wit_41_split_goal_1 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (k: Z) (max_choir: Z)  (PreH1 : (k < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Z) (heights)) = numsSize)) (PreH5 : (0 <= k)) (PreH6 : (k <= numsSize)) (PreH7 : (0 <= max_choir)) (PreH8 : (max_choir <= numsSize)) (PreH9 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH10 : (ChoirDPRightSuffix heights right_values 0 )) (PreH11 : (ChoirBestPrefix heights k max_choir )),
  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "max_choir" ) )) # Int  |-> max_choir)
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ (((Znth k left_values 0) + (Znth k right_values 0) ) <= INT_MAX) ”
.

Definition choir_singing_safety_wit_41_split_goal_2 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (k: Z) (max_choir: Z)  (PreH1 : (k < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Z) (heights)) = numsSize)) (PreH5 : (0 <= k)) (PreH6 : (k <= numsSize)) (PreH7 : (0 <= max_choir)) (PreH8 : (max_choir <= numsSize)) (PreH9 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH10 : (ChoirDPRightSuffix heights right_values 0 )) (PreH11 : (ChoirBestPrefix heights k max_choir )),
  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "max_choir" ) )) # Int  |-> max_choir)
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ ((INT_MIN) <= ((Znth k left_values 0) + (Znth k right_values 0) )) ”
.

Definition choir_singing_safety_wit_42 :=
(
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (k: Z) (max_choir: Z)  (PreH1 : (((Znth k left_values 0) + (Znth k right_values 0) ) > max_choir)) (PreH2 : (k < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Z) (heights)) = numsSize)) (PreH6 : (0 <= k)) (PreH7 : (k <= numsSize)) (PreH8 : (0 <= max_choir)) (PreH9 : (max_choir <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH11 : (ChoirDPRightSuffix heights right_values 0 )) (PreH12 : (ChoirBestPrefix heights k max_choir )),
  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "max_choir" ) )) # Int  |-> max_choir)
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ ((((Znth k left_values 0) + (Znth k right_values 0) ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((Znth k left_values 0) + (Znth k right_values 0) ) - 1 )) ”
) \/
(
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (k: Z) (max_choir: Z)  (PreH1 : (((Znth k left_values 0) + (Znth k right_values 0) ) > max_choir)) (PreH2 : (k < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Z) (heights)) = numsSize)) (PreH6 : (0 <= k)) (PreH7 : (k <= numsSize)) (PreH8 : (0 <= max_choir)) (PreH9 : (max_choir <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH11 : (ChoirDPRightSuffix heights right_values 0 )) (PreH12 : (ChoirBestPrefix heights k max_choir )),
  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "max_choir" ) )) # Int  |-> max_choir)
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ ((((Znth k left_values 0) + (Znth k right_values 0) ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((Znth k left_values 0) + (Znth k right_values 0) ) - 1 )) ”
).

Definition choir_singing_safety_wit_42_split_goal_1 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (k: Z) (max_choir: Z)  (PreH1 : (((Znth k left_values 0) + (Znth k right_values 0) ) > max_choir)) (PreH2 : (k < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Z) (heights)) = numsSize)) (PreH6 : (0 <= k)) (PreH7 : (k <= numsSize)) (PreH8 : (0 <= max_choir)) (PreH9 : (max_choir <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH11 : (ChoirDPRightSuffix heights right_values 0 )) (PreH12 : (ChoirBestPrefix heights k max_choir )),
  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "max_choir" ) )) # Int  |-> max_choir)
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ ((((Znth k left_values 0) + (Znth k right_values 0) ) - 1 ) <= INT_MAX) ”
.

Definition choir_singing_safety_wit_42_split_goal_2 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (k: Z) (max_choir: Z)  (PreH1 : (((Znth k left_values 0) + (Znth k right_values 0) ) > max_choir)) (PreH2 : (k < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Z) (heights)) = numsSize)) (PreH6 : (0 <= k)) (PreH7 : (k <= numsSize)) (PreH8 : (0 <= max_choir)) (PreH9 : (max_choir <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH11 : (ChoirDPRightSuffix heights right_values 0 )) (PreH12 : (ChoirBestPrefix heights k max_choir )),
  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "max_choir" ) )) # Int  |-> max_choir)
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ ((INT_MIN) <= (((Znth k left_values 0) + (Znth k right_values 0) ) - 1 )) ”
.

Definition choir_singing_safety_wit_43 :=
(
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (k: Z) (max_choir: Z)  (PreH1 : (((Znth k left_values 0) + (Znth k right_values 0) ) > max_choir)) (PreH2 : (k < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Z) (heights)) = numsSize)) (PreH6 : (0 <= k)) (PreH7 : (k <= numsSize)) (PreH8 : (0 <= max_choir)) (PreH9 : (max_choir <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH11 : (ChoirDPRightSuffix heights right_values 0 )) (PreH12 : (ChoirBestPrefix heights k max_choir )),
  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "max_choir" ) )) # Int  |-> max_choir)
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ (((Znth k left_values 0) + (Znth k right_values 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth k left_values 0) + (Znth k right_values 0) )) ”
) \/
(
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (k: Z) (max_choir: Z)  (PreH1 : (((Znth k left_values 0) + (Znth k right_values 0) ) > max_choir)) (PreH2 : (k < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Z) (heights)) = numsSize)) (PreH6 : (0 <= k)) (PreH7 : (k <= numsSize)) (PreH8 : (0 <= max_choir)) (PreH9 : (max_choir <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH11 : (ChoirDPRightSuffix heights right_values 0 )) (PreH12 : (ChoirBestPrefix heights k max_choir )),
  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "max_choir" ) )) # Int  |-> max_choir)
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ (((Znth k left_values 0) + (Znth k right_values 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth k left_values 0) + (Znth k right_values 0) )) ”
).

Definition choir_singing_safety_wit_43_split_goal_1 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (k: Z) (max_choir: Z)  (PreH1 : (((Znth k left_values 0) + (Znth k right_values 0) ) > max_choir)) (PreH2 : (k < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Z) (heights)) = numsSize)) (PreH6 : (0 <= k)) (PreH7 : (k <= numsSize)) (PreH8 : (0 <= max_choir)) (PreH9 : (max_choir <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH11 : (ChoirDPRightSuffix heights right_values 0 )) (PreH12 : (ChoirBestPrefix heights k max_choir )),
  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "max_choir" ) )) # Int  |-> max_choir)
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ (((Znth k left_values 0) + (Znth k right_values 0) ) <= INT_MAX) ”
.

Definition choir_singing_safety_wit_43_split_goal_2 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (k: Z) (max_choir: Z)  (PreH1 : (((Znth k left_values 0) + (Znth k right_values 0) ) > max_choir)) (PreH2 : (k < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Z) (heights)) = numsSize)) (PreH6 : (0 <= k)) (PreH7 : (k <= numsSize)) (PreH8 : (0 <= max_choir)) (PreH9 : (max_choir <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH11 : (ChoirDPRightSuffix heights right_values 0 )) (PreH12 : (ChoirBestPrefix heights k max_choir )),
  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "max_choir" ) )) # Int  |-> max_choir)
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ ((INT_MIN) <= ((Znth k left_values 0) + (Znth k right_values 0) )) ”
.

Definition choir_singing_safety_wit_44 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (k: Z) (max_choir: Z)  (PreH1 : (((Znth k left_values 0) + (Znth k right_values 0) ) > max_choir)) (PreH2 : (k < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Z) (heights)) = numsSize)) (PreH6 : (0 <= k)) (PreH7 : (k <= numsSize)) (PreH8 : (0 <= max_choir)) (PreH9 : (max_choir <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH11 : (ChoirDPRightSuffix heights right_values 0 )) (PreH12 : (ChoirBestPrefix heights k max_choir )),
  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "max_choir" ) )) # Int  |-> max_choir)
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition choir_singing_safety_wit_45 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (k: Z) (max_choir: Z)  (PreH1 : (((Znth k left_values 0) + (Znth k right_values 0) ) > max_choir)) (PreH2 : (k < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Z) (heights)) = numsSize)) (PreH6 : (0 <= k)) (PreH7 : (k <= numsSize)) (PreH8 : (0 <= max_choir)) (PreH9 : (max_choir <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH11 : (ChoirDPRightSuffix heights right_values 0 )) (PreH12 : (ChoirBestPrefix heights k max_choir )),
  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "max_choir" ) )) # Int  |-> (((Znth k left_values 0) + (Znth k right_values 0) ) - 1 ))
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition choir_singing_safety_wit_46 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (k: Z) (max_choir: Z)  (PreH1 : (((Znth k left_values 0) + (Znth k right_values 0) ) > max_choir)) (PreH2 : (k < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Z) (heights)) = numsSize)) (PreH6 : (0 <= k)) (PreH7 : (k <= numsSize)) (PreH8 : (0 <= max_choir)) (PreH9 : (max_choir <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH11 : (ChoirDPRightSuffix heights right_values 0 )) (PreH12 : (ChoirBestPrefix heights k max_choir )),
  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "max_choir" ) )) # Int  |-> (((Znth k left_values 0) + (Znth k right_values 0) ) - 1 ))
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition choir_singing_safety_wit_47 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (k: Z) (max_choir: Z)  (PreH1 : (((Znth k left_values 0) + (Znth k right_values 0) ) <= max_choir)) (PreH2 : (k < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Z) (heights)) = numsSize)) (PreH6 : (0 <= k)) (PreH7 : (k <= numsSize)) (PreH8 : (0 <= max_choir)) (PreH9 : (max_choir <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH11 : (ChoirDPRightSuffix heights right_values 0 )) (PreH12 : (ChoirBestPrefix heights k max_choir )),
  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "max_choir" ) )) # Int  |-> max_choir)
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition choir_singing_safety_wit_48 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (k: Z) (max_choir: Z)  (PreH1 : (((Znth k left_values 0) + (Znth k right_values 0) ) <= max_choir)) (PreH2 : (k < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Z) (heights)) = numsSize)) (PreH6 : (0 <= k)) (PreH7 : (k <= numsSize)) (PreH8 : (0 <= max_choir)) (PreH9 : (max_choir <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH11 : (ChoirDPRightSuffix heights right_values 0 )) (PreH12 : (ChoirBestPrefix heights k max_choir )),
  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "max_choir" ) )) # Int  |-> max_choir)
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition choir_singing_safety_wit_49 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (max_choir: Z)  (PreH1 : (1 <= numsSize)) (PreH2 : (numsSize <= 100)) (PreH3 : (0 <= max_choir)) (PreH4 : (max_choir <= numsSize)) (PreH5 : (ChoirMinimumRemovals heights (numsSize - max_choir ) )),
  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "max_choir" ) )) # Int  |-> max_choir)
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.undef_full ( &( "dp_left" ) ) 100 )
  **  (IntArray.undef_full ( &( "dp_right" ) ) 100 )
|--
  “ ((numsSize - max_choir ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (numsSize - max_choir )) ”
.

Definition choir_singing_entail_wit_1 :=
(
forall (heights: (@list Z)) (nums: Z) (numsSize: Z)  (PreH1 : (2 <= numsSize)) (PreH2 : (numsSize <= 100)) (PreH3 : (((@Zlength Z) (heights)) = numsSize)) (PreH4 : ((@Forall Z) (Z.le (130)) heights )) (PreH5 : ((@Forall Z) (Z.ge (230)) heights )),
  (IntArray.undef_full ( &( "dp_right" ) ) 100 )
  **  (IntArray.undef_full ( &( "dp_left" ) ) 100 )
  **  (IntArray.full nums numsSize heights )
|--
  EX (left_written: (@list Z))  (right_written: (@list Z)) ,
  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100) ”
  &&  “ (((@Zlength Z) (heights)) = numsSize) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= numsSize) ”
  &&  “ ((@Forall Z) ((@eq Z) (1)) left_written ) ”
  &&  “ ((@Forall Z) ((@eq Z) (1)) right_written ) ”
  &&  (IntArray.full nums numsSize heights )
  **  (IntArray.seg ( &( "dp_left" ) ) 0 0 left_written )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) 0 numsSize )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.seg ( &( "dp_right" ) ) 0 0 right_written )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) 0 numsSize )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
) \/
(
forall (heights: (@list Z)) (numsSize: Z)  (PreH1 : (2 <= numsSize)) (PreH2 : (numsSize <= 100)) (PreH3 : (((@Zlength Z) (heights)) = numsSize)) (PreH4 : ((@Forall Z) (Z.le (130)) heights )) (PreH5 : ((@Forall Z) (Z.ge (230)) heights )),
  (IntArray.undef_full ( &( "dp_right" ) ) 100 )
  **  (IntArray.undef_full ( &( "dp_left" ) ) 100 )
|--
  “ ((@Forall Z) ((@eq Z) (1)) (@nil Z) ) ”
  &&  “ ((@Forall Z) ((@eq Z) (1)) (@nil Z) ) ”
  &&  (IntArray.undef_seg ( &( "dp_left" ) ) 0 numsSize )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) 0 numsSize )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
).

Definition choir_singing_entail_wit_1_split_goal_1 :=
forall (heights: (@list Z)) (numsSize: Z)  (PreH1 : (2 <= numsSize)) (PreH2 : (numsSize <= 100)) (PreH3 : (((@Zlength Z) (heights)) = numsSize)) (PreH4 : ((@Forall Z) (Z.le (130)) heights )) (PreH5 : ((@Forall Z) (Z.ge (230)) heights )),
  (IntArray.undef_full ( &( "dp_right" ) ) 100 )
  **  (IntArray.undef_full ( &( "dp_left" ) ) 100 )
|--
  “ ((@Forall Z) ((@eq Z) (1)) (@nil Z) ) ”
.

Definition choir_singing_entail_wit_1_split_goal_2 :=
forall (heights: (@list Z)) (numsSize: Z)  (PreH1 : (2 <= numsSize)) (PreH2 : (numsSize <= 100)) (PreH3 : (((@Zlength Z) (heights)) = numsSize)) (PreH4 : ((@Forall Z) (Z.le (130)) heights )) (PreH5 : ((@Forall Z) (Z.ge (230)) heights )),
  (IntArray.undef_full ( &( "dp_right" ) ) 100 )
  **  (IntArray.undef_full ( &( "dp_left" ) ) 100 )
|--
  “ ((@Forall Z) ((@eq Z) (1)) (@nil Z) ) ”
.

Definition choir_singing_entail_wit_1_split_goal_spatial :=
forall (heights: (@list Z)) (numsSize: Z)  (PreH1 : (2 <= numsSize)) (PreH2 : (numsSize <= 100)) (PreH3 : (((@Zlength Z) (heights)) = numsSize)) (PreH4 : ((@Forall Z) (Z.le (130)) heights )) (PreH5 : ((@Forall Z) (Z.ge (230)) heights )),
  (IntArray.undef_full ( &( "dp_right" ) ) 100 )
  **  (IntArray.undef_full ( &( "dp_left" ) ) 100 )
|--
  (IntArray.undef_seg ( &( "dp_left" ) ) 0 numsSize )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) 0 numsSize )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
.

Definition choir_singing_entail_wit_2 :=
(
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_written: (@list Z)) (right_written: (@list Z)) (i: Z)  (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Z) (heights)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : ((@Forall Z) ((@eq Z) (1)) left_written )) (PreH8 : ((@Forall Z) ((@eq Z) (1)) right_written )),
  (IntArray.seg ( &( "dp_right" ) ) 0 (i + 1 ) ((@app Z) (right_written) (((@cons Z) (1) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) (i + 1 ) numsSize )
  **  (IntArray.seg ( &( "dp_left" ) ) 0 (i + 1 ) ((@app Z) (left_written) (((@cons Z) (1) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) (i + 1 ) numsSize )
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  EX (left_written_2: (@list Z))  (right_written_2: (@list Z)) ,
  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100) ”
  &&  “ (((@Zlength Z) (heights)) = numsSize) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= numsSize) ”
  &&  “ ((@Forall Z) ((@eq Z) (1)) left_written_2 ) ”
  &&  “ ((@Forall Z) ((@eq Z) (1)) right_written_2 ) ”
  &&  (IntArray.full nums numsSize heights )
  **  (IntArray.seg ( &( "dp_left" ) ) 0 (i + 1 ) left_written_2 )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) (i + 1 ) numsSize )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.seg ( &( "dp_right" ) ) 0 (i + 1 ) right_written_2 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) (i + 1 ) numsSize )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
) \/
(
forall (heights: (@list Z)) (numsSize: Z) (left_written: (@list Z)) (right_written: (@list Z)) (i: Z)  (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Z) (heights)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : ((@Forall Z) ((@eq Z) (1)) left_written )) (PreH8 : ((@Forall Z) ((@eq Z) (1)) right_written )),
  TT && emp 
|--
  “ ((@Forall Z) ((@eq Z) (1)) ((@app Z) (right_written) (((@cons Z) (1) ((@nil Z))))) ) ”
  &&  “ ((@Forall Z) ((@eq Z) (1)) ((@app Z) (left_written) (((@cons Z) (1) ((@nil Z))))) ) ”
  &&  emp
).

Definition choir_singing_entail_wit_2_split_goal_1 :=
forall (heights: (@list Z)) (numsSize: Z) (left_written: (@list Z)) (right_written: (@list Z)) (i: Z)  (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Z) (heights)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : ((@Forall Z) ((@eq Z) (1)) left_written )) (PreH8 : ((@Forall Z) ((@eq Z) (1)) right_written )),
  ((@Forall Z) ((@eq Z) (1)) ((@app Z) (right_written) (((@cons Z) (1) ((@nil Z))))) )
.

Definition choir_singing_entail_wit_2_split_goal_2 :=
forall (heights: (@list Z)) (numsSize: Z) (left_written: (@list Z)) (right_written: (@list Z)) (i: Z)  (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Z) (heights)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : ((@Forall Z) ((@eq Z) (1)) left_written )) (PreH8 : ((@Forall Z) ((@eq Z) (1)) right_written )),
  ((@Forall Z) ((@eq Z) (1)) ((@app Z) (left_written) (((@cons Z) (1) ((@nil Z))))) )
.

Definition choir_singing_entail_wit_3 :=
(
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_written: (@list Z)) (right_written: (@list Z)) (i: Z)  (PreH1 : (i >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Z) (heights)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : ((@Forall Z) ((@eq Z) (1)) left_written )) (PreH8 : ((@Forall Z) ((@eq Z) (1)) right_written )),
  (IntArray.full nums numsSize heights )
  **  (IntArray.seg ( &( "dp_left" ) ) 0 i left_written )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) i numsSize )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.seg ( &( "dp_right" ) ) 0 i right_written )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) i numsSize )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  EX (left_values: (@list Z))  (right_values: (@list Z)) ,
  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100) ”
  &&  “ (((@Zlength Z) (heights)) = numsSize) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= numsSize) ”
  &&  “ (ChoirDPLeftPrefix heights left_values 0 ) ”
  &&  “ ((@Forall Z) ((@eq Z) (1)) right_values ) ”
  &&  (IntArray.full nums numsSize heights )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
) \/
(
forall (heights: (@list Z)) (numsSize: Z) (left_written: (@list Z)) (right_written: (@list Z)) (i: Z)  (PreH1 : (i >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Z) (heights)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : ((@Forall Z) ((@eq Z) (1)) left_written )) (PreH8 : ((@Forall Z) ((@eq Z) (1)) right_written )),
  TT && emp 
|--
  “ (ChoirDPLeftPrefix heights left_written 0 ) ”
  &&  emp
).

Definition choir_singing_entail_wit_3_split_goal_1 :=
forall (heights: (@list Z)) (numsSize: Z) (left_written: (@list Z)) (right_written: (@list Z)) (i: Z)  (PreH1 : (i >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Z) (heights)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : ((@Forall Z) ((@eq Z) (1)) left_written )) (PreH8 : ((@Forall Z) ((@eq Z) (1)) right_written )),
  (ChoirDPLeftPrefix heights left_written 0 )
.

Definition choir_singing_entail_wit_4 :=
(
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z)  (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Z) (heights)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (ChoirDPLeftPrefix heights left_values i )) (PreH8 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (IntArray.full nums numsSize heights )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  EX (left_values_2: (@list Z))  (right_values_2: (@list Z)) ,
  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100) ”
  &&  “ (((@Zlength Z) (heights)) = numsSize) ”
  &&  “ (0 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ ((-1) <= (i - 1 )) ”
  &&  “ ((i - 1 ) < i) ”
  &&  “ (ChoirLeftInnerProgress heights left_values_2 i ((i - 1 ) + 1 ) ) ”
  &&  “ ((@Forall Z) ((@eq Z) (1)) right_values_2 ) ”
  &&  (IntArray.full nums numsSize heights )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values_2 )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values_2 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
) \/
(
forall (heights: (@list Z)) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z)  (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Z) (heights)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (ChoirDPLeftPrefix heights left_values i )) (PreH8 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  TT && emp 
|--
  “ (ChoirLeftInnerProgress heights left_values i ((i - 1 ) + 1 ) ) ”
  &&  emp
).

Definition choir_singing_entail_wit_4_split_goal_1 :=
forall (heights: (@list Z)) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z)  (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Z) (heights)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (ChoirDPLeftPrefix heights left_values i )) (PreH8 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (ChoirLeftInnerProgress heights left_values i ((i - 1 ) + 1 ) )
.

Definition choir_singing_entail_wit_5_1 :=
(
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j left_values 0) + 1 ) > (Znth i left_values 0))) (PreH2 : ((Znth j heights 0) < (Znth i heights 0))) (PreH3 : (j >= 0)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Z) (heights)) = numsSize)) (PreH7 : (0 <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((-1) <= j)) (PreH10 : (j < i)) (PreH11 : (ChoirLeftInnerProgress heights left_values i (j + 1 ) )) (PreH12 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (IntArray.full ( &( "dp_left" ) ) numsSize ((@replace_Znth Z) (i) (((Znth j left_values 0) + 1 )) (left_values)) )
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  EX (left_values_2: (@list Z))  (right_values_2: (@list Z)) ,
  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100) ”
  &&  “ (((@Zlength Z) (heights)) = numsSize) ”
  &&  “ (0 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ ((-1) <= (j - 1 )) ”
  &&  “ ((j - 1 ) < i) ”
  &&  “ (ChoirLeftInnerProgress heights left_values_2 i ((j - 1 ) + 1 ) ) ”
  &&  “ ((@Forall Z) ((@eq Z) (1)) right_values_2 ) ”
  &&  (IntArray.full nums numsSize heights )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values_2 )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values_2 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
) \/
(
forall (heights: (@list Z)) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j left_values 0) + 1 ) > (Znth i left_values 0))) (PreH2 : ((Znth j heights 0) < (Znth i heights 0))) (PreH3 : (j >= 0)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Z) (heights)) = numsSize)) (PreH7 : (0 <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((-1) <= j)) (PreH10 : (j < i)) (PreH11 : (ChoirLeftInnerProgress heights left_values i (j + 1 ) )) (PreH12 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  TT && emp 
|--
  “ (ChoirLeftInnerProgress heights ((@replace_Znth Z) (i) (((Znth j left_values 0) + 1 )) (left_values)) i ((j - 1 ) + 1 ) ) ”
  &&  emp
).

Definition choir_singing_entail_wit_5_1_split_goal_1 :=
forall (heights: (@list Z)) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j left_values 0) + 1 ) > (Znth i left_values 0))) (PreH2 : ((Znth j heights 0) < (Znth i heights 0))) (PreH3 : (j >= 0)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Z) (heights)) = numsSize)) (PreH7 : (0 <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((-1) <= j)) (PreH10 : (j < i)) (PreH11 : (ChoirLeftInnerProgress heights left_values i (j + 1 ) )) (PreH12 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (ChoirLeftInnerProgress heights ((@replace_Znth Z) (i) (((Znth j left_values 0) + 1 )) (left_values)) i ((j - 1 ) + 1 ) )
.

Definition choir_singing_entail_wit_5_2 :=
(
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j heights 0) >= (Znth i heights 0))) (PreH2 : (j >= 0)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Z) (heights)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((-1) <= j)) (PreH9 : (j < i)) (PreH10 : (ChoirLeftInnerProgress heights left_values i (j + 1 ) )) (PreH11 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (IntArray.full nums numsSize heights )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  EX (left_values_2: (@list Z))  (right_values_2: (@list Z)) ,
  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100) ”
  &&  “ (((@Zlength Z) (heights)) = numsSize) ”
  &&  “ (0 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ ((-1) <= (j - 1 )) ”
  &&  “ ((j - 1 ) < i) ”
  &&  “ (ChoirLeftInnerProgress heights left_values_2 i ((j - 1 ) + 1 ) ) ”
  &&  “ ((@Forall Z) ((@eq Z) (1)) right_values_2 ) ”
  &&  (IntArray.full nums numsSize heights )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values_2 )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values_2 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
) \/
(
forall (heights: (@list Z)) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j heights 0) >= (Znth i heights 0))) (PreH2 : (j >= 0)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Z) (heights)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((-1) <= j)) (PreH9 : (j < i)) (PreH10 : (ChoirLeftInnerProgress heights left_values i (j + 1 ) )) (PreH11 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  TT && emp 
|--
  “ (ChoirLeftInnerProgress heights left_values i ((j - 1 ) + 1 ) ) ”
  &&  emp
).

Definition choir_singing_entail_wit_5_2_split_goal_1 :=
forall (heights: (@list Z)) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j heights 0) >= (Znth i heights 0))) (PreH2 : (j >= 0)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Z) (heights)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((-1) <= j)) (PreH9 : (j < i)) (PreH10 : (ChoirLeftInnerProgress heights left_values i (j + 1 ) )) (PreH11 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (ChoirLeftInnerProgress heights left_values i ((j - 1 ) + 1 ) )
.

Definition choir_singing_entail_wit_5_3 :=
(
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j left_values 0) + 1 ) <= (Znth i left_values 0))) (PreH2 : ((Znth j heights 0) < (Znth i heights 0))) (PreH3 : (j >= 0)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Z) (heights)) = numsSize)) (PreH7 : (0 <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((-1) <= j)) (PreH10 : (j < i)) (PreH11 : (ChoirLeftInnerProgress heights left_values i (j + 1 ) )) (PreH12 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  EX (left_values_2: (@list Z))  (right_values_2: (@list Z)) ,
  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100) ”
  &&  “ (((@Zlength Z) (heights)) = numsSize) ”
  &&  “ (0 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ ((-1) <= (j - 1 )) ”
  &&  “ ((j - 1 ) < i) ”
  &&  “ (ChoirLeftInnerProgress heights left_values_2 i ((j - 1 ) + 1 ) ) ”
  &&  “ ((@Forall Z) ((@eq Z) (1)) right_values_2 ) ”
  &&  (IntArray.full nums numsSize heights )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values_2 )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values_2 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
) \/
(
forall (heights: (@list Z)) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j left_values 0) + 1 ) <= (Znth i left_values 0))) (PreH2 : ((Znth j heights 0) < (Znth i heights 0))) (PreH3 : (j >= 0)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Z) (heights)) = numsSize)) (PreH7 : (0 <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((-1) <= j)) (PreH10 : (j < i)) (PreH11 : (ChoirLeftInnerProgress heights left_values i (j + 1 ) )) (PreH12 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  TT && emp 
|--
  “ (ChoirLeftInnerProgress heights left_values i ((j - 1 ) + 1 ) ) ”
  &&  emp
).

Definition choir_singing_entail_wit_5_3_split_goal_1 :=
forall (heights: (@list Z)) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j left_values 0) + 1 ) <= (Znth i left_values 0))) (PreH2 : ((Znth j heights 0) < (Znth i heights 0))) (PreH3 : (j >= 0)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Z) (heights)) = numsSize)) (PreH7 : (0 <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((-1) <= j)) (PreH10 : (j < i)) (PreH11 : (ChoirLeftInnerProgress heights left_values i (j + 1 ) )) (PreH12 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (ChoirLeftInnerProgress heights left_values i ((j - 1 ) + 1 ) )
.

Definition choir_singing_entail_wit_6 :=
(
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j < 0)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Z) (heights)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((-1) <= j)) (PreH8 : (j < i)) (PreH9 : (ChoirLeftInnerProgress heights left_values i (j + 1 ) )) (PreH10 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (IntArray.full nums numsSize heights )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  EX (left_values_2: (@list Z))  (right_values_2: (@list Z)) ,
  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100) ”
  &&  “ (((@Zlength Z) (heights)) = numsSize) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= numsSize) ”
  &&  “ (ChoirDPLeftPrefix heights left_values_2 (i + 1 ) ) ”
  &&  “ ((@Forall Z) ((@eq Z) (1)) right_values_2 ) ”
  &&  (IntArray.full nums numsSize heights )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values_2 )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values_2 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
) \/
(
forall (heights: (@list Z)) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j < 0)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Z) (heights)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((-1) <= j)) (PreH8 : (j < i)) (PreH9 : (ChoirLeftInnerProgress heights left_values i (j + 1 ) )) (PreH10 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  TT && emp 
|--
  “ (ChoirDPLeftPrefix heights left_values (i + 1 ) ) ”
  &&  emp
).

Definition choir_singing_entail_wit_6_split_goal_1 :=
forall (heights: (@list Z)) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j < 0)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Z) (heights)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((-1) <= j)) (PreH8 : (j < i)) (PreH9 : (ChoirLeftInnerProgress heights left_values i (j + 1 ) )) (PreH10 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (ChoirDPLeftPrefix heights left_values (i + 1 ) )
.

Definition choir_singing_entail_wit_7 :=
(
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z)  (PreH1 : (i >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Z) (heights)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (ChoirDPLeftPrefix heights left_values i )) (PreH8 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (IntArray.full nums numsSize heights )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  EX (left_values_2: (@list Z))  (right_values_2: (@list Z)) ,
  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100) ”
  &&  “ (((@Zlength Z) (heights)) = numsSize) ”
  &&  “ (0 <= ((numsSize - 1 ) + 1 )) ”
  &&  “ (((numsSize - 1 ) + 1 ) <= numsSize) ”
  &&  “ (ChoirDPLeftPrefix heights left_values_2 numsSize ) ”
  &&  “ (ChoirDPRightSuffix heights right_values_2 ((numsSize - 1 ) + 1 ) ) ”
  &&  (IntArray.full nums numsSize heights )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values_2 )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values_2 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
) \/
(
forall (heights: (@list Z)) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z)  (PreH1 : (i >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Z) (heights)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (ChoirDPLeftPrefix heights left_values i )) (PreH8 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  TT && emp 
|--
  “ (ChoirDPRightSuffix heights right_values ((numsSize - 1 ) + 1 ) ) ”
  &&  “ (ChoirDPLeftPrefix heights left_values numsSize ) ”
  &&  emp
).

Definition choir_singing_entail_wit_7_split_goal_1 :=
forall (heights: (@list Z)) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z)  (PreH1 : (i >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Z) (heights)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (ChoirDPLeftPrefix heights left_values i )) (PreH8 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (ChoirDPRightSuffix heights right_values ((numsSize - 1 ) + 1 ) )
.

Definition choir_singing_entail_wit_7_split_goal_2 :=
forall (heights: (@list Z)) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z)  (PreH1 : (i >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Z) (heights)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (ChoirDPLeftPrefix heights left_values i )) (PreH8 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (ChoirDPLeftPrefix heights left_values numsSize )
.

Definition choir_singing_entail_wit_8 :=
(
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z)  (PreH1 : (i >= 0)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Z) (heights)) = numsSize)) (PreH5 : (0 <= (i + 1 ))) (PreH6 : ((i + 1 ) <= numsSize)) (PreH7 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH8 : (ChoirDPRightSuffix heights right_values (i + 1 ) )),
  (IntArray.full nums numsSize heights )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  EX (left_values_2: (@list Z))  (right_values_2: (@list Z)) ,
  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100) ”
  &&  “ (((@Zlength Z) (heights)) = numsSize) ”
  &&  “ (0 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ ((i + 1 ) <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= numsSize) ”
  &&  “ (ChoirDPLeftPrefix heights left_values_2 numsSize ) ”
  &&  “ (ChoirRightInnerProgress heights right_values_2 i (i + 1 ) ) ”
  &&  (IntArray.full nums numsSize heights )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values_2 )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values_2 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
) \/
(
forall (heights: (@list Z)) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z)  (PreH1 : (i >= 0)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Z) (heights)) = numsSize)) (PreH5 : (0 <= (i + 1 ))) (PreH6 : ((i + 1 ) <= numsSize)) (PreH7 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH8 : (ChoirDPRightSuffix heights right_values (i + 1 ) )),
  TT && emp 
|--
  “ (ChoirRightInnerProgress heights right_values i (i + 1 ) ) ”
  &&  emp
).

Definition choir_singing_entail_wit_8_split_goal_1 :=
forall (heights: (@list Z)) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z)  (PreH1 : (i >= 0)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Z) (heights)) = numsSize)) (PreH5 : (0 <= (i + 1 ))) (PreH6 : ((i + 1 ) <= numsSize)) (PreH7 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH8 : (ChoirDPRightSuffix heights right_values (i + 1 ) )),
  (ChoirRightInnerProgress heights right_values i (i + 1 ) )
.

Definition choir_singing_entail_wit_9_1 :=
(
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j right_values 0) + 1 ) > (Znth i right_values 0))) (PreH2 : ((Znth j heights 0) < (Znth i heights 0))) (PreH3 : (j < numsSize)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Z) (heights)) = numsSize)) (PreH7 : (0 <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((i + 1 ) <= j)) (PreH10 : (j <= numsSize)) (PreH11 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH12 : (ChoirRightInnerProgress heights right_values i j )),
  (IntArray.full ( &( "dp_right" ) ) numsSize ((@replace_Znth Z) (i) (((Znth j right_values 0) + 1 )) (right_values)) )
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  EX (left_values_2: (@list Z))  (right_values_2: (@list Z)) ,
  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100) ”
  &&  “ (((@Zlength Z) (heights)) = numsSize) ”
  &&  “ (0 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ ((i + 1 ) <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= numsSize) ”
  &&  “ (ChoirDPLeftPrefix heights left_values_2 numsSize ) ”
  &&  “ (ChoirRightInnerProgress heights right_values_2 i (j + 1 ) ) ”
  &&  (IntArray.full nums numsSize heights )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values_2 )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values_2 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
) \/
(
forall (heights: (@list Z)) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j right_values 0) + 1 ) > (Znth i right_values 0))) (PreH2 : ((Znth j heights 0) < (Znth i heights 0))) (PreH3 : (j < numsSize)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Z) (heights)) = numsSize)) (PreH7 : (0 <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((i + 1 ) <= j)) (PreH10 : (j <= numsSize)) (PreH11 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH12 : (ChoirRightInnerProgress heights right_values i j )),
  TT && emp 
|--
  “ (ChoirRightInnerProgress heights ((@replace_Znth Z) (i) (((Znth j right_values 0) + 1 )) (right_values)) i (j + 1 ) ) ”
  &&  emp
).

Definition choir_singing_entail_wit_9_1_split_goal_1 :=
forall (heights: (@list Z)) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j right_values 0) + 1 ) > (Znth i right_values 0))) (PreH2 : ((Znth j heights 0) < (Znth i heights 0))) (PreH3 : (j < numsSize)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Z) (heights)) = numsSize)) (PreH7 : (0 <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((i + 1 ) <= j)) (PreH10 : (j <= numsSize)) (PreH11 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH12 : (ChoirRightInnerProgress heights right_values i j )),
  (ChoirRightInnerProgress heights ((@replace_Znth Z) (i) (((Znth j right_values 0) + 1 )) (right_values)) i (j + 1 ) )
.

Definition choir_singing_entail_wit_9_2 :=
(
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j heights 0) >= (Znth i heights 0))) (PreH2 : (j < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Z) (heights)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((i + 1 ) <= j)) (PreH9 : (j <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH11 : (ChoirRightInnerProgress heights right_values i j )),
  (IntArray.full nums numsSize heights )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  EX (left_values_2: (@list Z))  (right_values_2: (@list Z)) ,
  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100) ”
  &&  “ (((@Zlength Z) (heights)) = numsSize) ”
  &&  “ (0 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ ((i + 1 ) <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= numsSize) ”
  &&  “ (ChoirDPLeftPrefix heights left_values_2 numsSize ) ”
  &&  “ (ChoirRightInnerProgress heights right_values_2 i (j + 1 ) ) ”
  &&  (IntArray.full nums numsSize heights )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values_2 )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values_2 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
) \/
(
forall (heights: (@list Z)) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j heights 0) >= (Znth i heights 0))) (PreH2 : (j < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Z) (heights)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((i + 1 ) <= j)) (PreH9 : (j <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH11 : (ChoirRightInnerProgress heights right_values i j )),
  TT && emp 
|--
  “ (ChoirRightInnerProgress heights right_values i (j + 1 ) ) ”
  &&  emp
).

Definition choir_singing_entail_wit_9_2_split_goal_1 :=
forall (heights: (@list Z)) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j heights 0) >= (Znth i heights 0))) (PreH2 : (j < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Z) (heights)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((i + 1 ) <= j)) (PreH9 : (j <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH11 : (ChoirRightInnerProgress heights right_values i j )),
  (ChoirRightInnerProgress heights right_values i (j + 1 ) )
.

Definition choir_singing_entail_wit_9_3 :=
(
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j right_values 0) + 1 ) <= (Znth i right_values 0))) (PreH2 : ((Znth j heights 0) < (Znth i heights 0))) (PreH3 : (j < numsSize)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Z) (heights)) = numsSize)) (PreH7 : (0 <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((i + 1 ) <= j)) (PreH10 : (j <= numsSize)) (PreH11 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH12 : (ChoirRightInnerProgress heights right_values i j )),
  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  EX (left_values_2: (@list Z))  (right_values_2: (@list Z)) ,
  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100) ”
  &&  “ (((@Zlength Z) (heights)) = numsSize) ”
  &&  “ (0 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ ((i + 1 ) <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= numsSize) ”
  &&  “ (ChoirDPLeftPrefix heights left_values_2 numsSize ) ”
  &&  “ (ChoirRightInnerProgress heights right_values_2 i (j + 1 ) ) ”
  &&  (IntArray.full nums numsSize heights )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values_2 )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values_2 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
) \/
(
forall (heights: (@list Z)) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j right_values 0) + 1 ) <= (Znth i right_values 0))) (PreH2 : ((Znth j heights 0) < (Znth i heights 0))) (PreH3 : (j < numsSize)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Z) (heights)) = numsSize)) (PreH7 : (0 <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((i + 1 ) <= j)) (PreH10 : (j <= numsSize)) (PreH11 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH12 : (ChoirRightInnerProgress heights right_values i j )),
  TT && emp 
|--
  “ (ChoirRightInnerProgress heights right_values i (j + 1 ) ) ”
  &&  emp
).

Definition choir_singing_entail_wit_9_3_split_goal_1 :=
forall (heights: (@list Z)) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j right_values 0) + 1 ) <= (Znth i right_values 0))) (PreH2 : ((Znth j heights 0) < (Znth i heights 0))) (PreH3 : (j < numsSize)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Z) (heights)) = numsSize)) (PreH7 : (0 <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((i + 1 ) <= j)) (PreH10 : (j <= numsSize)) (PreH11 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH12 : (ChoirRightInnerProgress heights right_values i j )),
  (ChoirRightInnerProgress heights right_values i (j + 1 ) )
.

Definition choir_singing_entail_wit_10 :=
(
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Z) (heights)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((i + 1 ) <= j)) (PreH8 : (j <= numsSize)) (PreH9 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH10 : (ChoirRightInnerProgress heights right_values i j )),
  (IntArray.full nums numsSize heights )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  EX (left_values_2: (@list Z))  (right_values_2: (@list Z)) ,
  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100) ”
  &&  “ (((@Zlength Z) (heights)) = numsSize) ”
  &&  “ (0 <= ((i - 1 ) + 1 )) ”
  &&  “ (((i - 1 ) + 1 ) <= numsSize) ”
  &&  “ (ChoirDPLeftPrefix heights left_values_2 numsSize ) ”
  &&  “ (ChoirDPRightSuffix heights right_values_2 ((i - 1 ) + 1 ) ) ”
  &&  (IntArray.full nums numsSize heights )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values_2 )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values_2 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
) \/
(
forall (heights: (@list Z)) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Z) (heights)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((i + 1 ) <= j)) (PreH8 : (j <= numsSize)) (PreH9 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH10 : (ChoirRightInnerProgress heights right_values i j )),
  TT && emp 
|--
  “ (ChoirDPRightSuffix heights right_values ((i - 1 ) + 1 ) ) ”
  &&  emp
).

Definition choir_singing_entail_wit_10_split_goal_1 :=
forall (heights: (@list Z)) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Z) (heights)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((i + 1 ) <= j)) (PreH8 : (j <= numsSize)) (PreH9 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH10 : (ChoirRightInnerProgress heights right_values i j )),
  (ChoirDPRightSuffix heights right_values ((i - 1 ) + 1 ) )
.

Definition choir_singing_entail_wit_11 :=
(
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z)  (PreH1 : (i < 0)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Z) (heights)) = numsSize)) (PreH5 : (0 <= (i + 1 ))) (PreH6 : ((i + 1 ) <= numsSize)) (PreH7 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH8 : (ChoirDPRightSuffix heights right_values (i + 1 ) )),
  (IntArray.full nums numsSize heights )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  EX (left_values_2: (@list Z))  (right_values_2: (@list Z)) ,
  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100) ”
  &&  “ (((@Zlength Z) (heights)) = numsSize) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= numsSize) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= numsSize) ”
  &&  “ (ChoirDPLeftPrefix heights left_values_2 numsSize ) ”
  &&  “ (ChoirDPRightSuffix heights right_values_2 0 ) ”
  &&  “ (ChoirBestPrefix heights 0 0 ) ”
  &&  (IntArray.full nums numsSize heights )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values_2 )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values_2 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
) \/
(
forall (heights: (@list Z)) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z)  (PreH1 : (i < 0)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Z) (heights)) = numsSize)) (PreH5 : (0 <= (i + 1 ))) (PreH6 : ((i + 1 ) <= numsSize)) (PreH7 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH8 : (ChoirDPRightSuffix heights right_values (i + 1 ) )),
  TT && emp 
|--
  “ (ChoirBestPrefix heights 0 0 ) ”
  &&  “ (ChoirDPRightSuffix heights right_values 0 ) ”
  &&  emp
).

Definition choir_singing_entail_wit_11_split_goal_1 :=
forall (heights: (@list Z)) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z)  (PreH1 : (i < 0)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Z) (heights)) = numsSize)) (PreH5 : (0 <= (i + 1 ))) (PreH6 : ((i + 1 ) <= numsSize)) (PreH7 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH8 : (ChoirDPRightSuffix heights right_values (i + 1 ) )),
  (ChoirBestPrefix heights 0 0 )
.

Definition choir_singing_entail_wit_11_split_goal_2 :=
forall (heights: (@list Z)) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z)  (PreH1 : (i < 0)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Z) (heights)) = numsSize)) (PreH5 : (0 <= (i + 1 ))) (PreH6 : ((i + 1 ) <= numsSize)) (PreH7 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH8 : (ChoirDPRightSuffix heights right_values (i + 1 ) )),
  (ChoirDPRightSuffix heights right_values 0 )
.

Definition choir_singing_entail_wit_12_1 :=
(
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (k: Z) (max_choir: Z)  (PreH1 : (((Znth k left_values 0) + (Znth k right_values 0) ) > max_choir)) (PreH2 : (k < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Z) (heights)) = numsSize)) (PreH6 : (0 <= k)) (PreH7 : (k <= numsSize)) (PreH8 : (0 <= max_choir)) (PreH9 : (max_choir <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH11 : (ChoirDPRightSuffix heights right_values 0 )) (PreH12 : (ChoirBestPrefix heights k max_choir )),
  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  EX (left_values_2: (@list Z))  (right_values_2: (@list Z)) ,
  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100) ”
  &&  “ (((@Zlength Z) (heights)) = numsSize) ”
  &&  “ (0 <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= numsSize) ”
  &&  “ (0 <= (((Znth k left_values 0) + (Znth k right_values 0) ) - 1 )) ”
  &&  “ ((((Znth k left_values 0) + (Znth k right_values 0) ) - 1 ) <= numsSize) ”
  &&  “ (ChoirDPLeftPrefix heights left_values_2 numsSize ) ”
  &&  “ (ChoirDPRightSuffix heights right_values_2 0 ) ”
  &&  “ (ChoirBestPrefix heights (k + 1 ) (((Znth k left_values 0) + (Znth k right_values 0) ) - 1 ) ) ”
  &&  (IntArray.full nums numsSize heights )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values_2 )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values_2 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
) \/
(
forall (heights: (@list Z)) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (k: Z) (max_choir: Z)  (PreH1 : (((Znth k left_values 0) + (Znth k right_values 0) ) > max_choir)) (PreH2 : (k < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Z) (heights)) = numsSize)) (PreH6 : (0 <= k)) (PreH7 : (k <= numsSize)) (PreH8 : (0 <= max_choir)) (PreH9 : (max_choir <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH11 : (ChoirDPRightSuffix heights right_values 0 )) (PreH12 : (ChoirBestPrefix heights k max_choir )),
  TT && emp 
|--
  “ (ChoirBestPrefix heights (k + 1 ) (((Znth k left_values 0) + (Znth k right_values 0) ) - 1 ) ) ”
  &&  “ ((((Znth k left_values 0) + (Znth k right_values 0) ) - 1 ) <= numsSize) ”
  &&  emp
).

Definition choir_singing_entail_wit_12_1_split_goal_1 :=
forall (heights: (@list Z)) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (k: Z) (max_choir: Z)  (PreH1 : (((Znth k left_values 0) + (Znth k right_values 0) ) > max_choir)) (PreH2 : (k < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Z) (heights)) = numsSize)) (PreH6 : (0 <= k)) (PreH7 : (k <= numsSize)) (PreH8 : (0 <= max_choir)) (PreH9 : (max_choir <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH11 : (ChoirDPRightSuffix heights right_values 0 )) (PreH12 : (ChoirBestPrefix heights k max_choir )),
  (ChoirBestPrefix heights (k + 1 ) (((Znth k left_values 0) + (Znth k right_values 0) ) - 1 ) )
.

Definition choir_singing_entail_wit_12_1_split_goal_2 :=
forall (heights: (@list Z)) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (k: Z) (max_choir: Z)  (PreH1 : (((Znth k left_values 0) + (Znth k right_values 0) ) > max_choir)) (PreH2 : (k < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Z) (heights)) = numsSize)) (PreH6 : (0 <= k)) (PreH7 : (k <= numsSize)) (PreH8 : (0 <= max_choir)) (PreH9 : (max_choir <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH11 : (ChoirDPRightSuffix heights right_values 0 )) (PreH12 : (ChoirBestPrefix heights k max_choir )),
  ((((Znth k left_values 0) + (Znth k right_values 0) ) - 1 ) <= numsSize)
.

Definition choir_singing_entail_wit_12_2 :=
(
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (k: Z) (max_choir: Z)  (PreH1 : (((Znth k left_values 0) + (Znth k right_values 0) ) <= max_choir)) (PreH2 : (k < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Z) (heights)) = numsSize)) (PreH6 : (0 <= k)) (PreH7 : (k <= numsSize)) (PreH8 : (0 <= max_choir)) (PreH9 : (max_choir <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH11 : (ChoirDPRightSuffix heights right_values 0 )) (PreH12 : (ChoirBestPrefix heights k max_choir )),
  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  EX (left_values_2: (@list Z))  (right_values_2: (@list Z)) ,
  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100) ”
  &&  “ (((@Zlength Z) (heights)) = numsSize) ”
  &&  “ (0 <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= numsSize) ”
  &&  “ (0 <= max_choir) ”
  &&  “ (max_choir <= numsSize) ”
  &&  “ (ChoirDPLeftPrefix heights left_values_2 numsSize ) ”
  &&  “ (ChoirDPRightSuffix heights right_values_2 0 ) ”
  &&  “ (ChoirBestPrefix heights (k + 1 ) max_choir ) ”
  &&  (IntArray.full nums numsSize heights )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values_2 )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values_2 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
) \/
(
forall (heights: (@list Z)) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (k: Z) (max_choir: Z)  (PreH1 : (((Znth k left_values 0) + (Znth k right_values 0) ) <= max_choir)) (PreH2 : (k < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Z) (heights)) = numsSize)) (PreH6 : (0 <= k)) (PreH7 : (k <= numsSize)) (PreH8 : (0 <= max_choir)) (PreH9 : (max_choir <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH11 : (ChoirDPRightSuffix heights right_values 0 )) (PreH12 : (ChoirBestPrefix heights k max_choir )),
  TT && emp 
|--
  “ (ChoirBestPrefix heights (k + 1 ) max_choir ) ”
  &&  emp
).

Definition choir_singing_entail_wit_12_2_split_goal_1 :=
forall (heights: (@list Z)) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (k: Z) (max_choir: Z)  (PreH1 : (((Znth k left_values 0) + (Znth k right_values 0) ) <= max_choir)) (PreH2 : (k < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Z) (heights)) = numsSize)) (PreH6 : (0 <= k)) (PreH7 : (k <= numsSize)) (PreH8 : (0 <= max_choir)) (PreH9 : (max_choir <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH11 : (ChoirDPRightSuffix heights right_values 0 )) (PreH12 : (ChoirBestPrefix heights k max_choir )),
  (ChoirBestPrefix heights (k + 1 ) max_choir )
.

Definition choir_singing_entail_wit_13 :=
(
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (k: Z) (max_choir: Z)  (PreH1 : (k >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Z) (heights)) = numsSize)) (PreH5 : (0 <= k)) (PreH6 : (k <= numsSize)) (PreH7 : (0 <= max_choir)) (PreH8 : (max_choir <= numsSize)) (PreH9 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH10 : (ChoirDPRightSuffix heights right_values 0 )) (PreH11 : (ChoirBestPrefix heights k max_choir )),
  (IntArray.full nums numsSize heights )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100) ”
  &&  “ (0 <= max_choir) ”
  &&  “ (max_choir <= numsSize) ”
  &&  “ (ChoirMinimumRemovals heights (numsSize - max_choir ) ) ”
  &&  (IntArray.full nums numsSize heights )
  **  (IntArray.undef_full ( &( "dp_left" ) ) 100 )
  **  (IntArray.undef_full ( &( "dp_right" ) ) 100 )
) \/
(
forall (heights: (@list Z)) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (k: Z) (max_choir: Z)  (PreH1 : (k >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Z) (heights)) = numsSize)) (PreH5 : (0 <= k)) (PreH6 : (k <= numsSize)) (PreH7 : (0 <= max_choir)) (PreH8 : (max_choir <= numsSize)) (PreH9 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH10 : (ChoirDPRightSuffix heights right_values 0 )) (PreH11 : (ChoirBestPrefix heights k max_choir )),
  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ (ChoirMinimumRemovals heights (numsSize - max_choir ) ) ”
  &&  (IntArray.undef_full ( &( "dp_left" ) ) 100 )
  **  (IntArray.undef_full ( &( "dp_right" ) ) 100 )
).

Definition choir_singing_entail_wit_13_split_goal_1 :=
forall (heights: (@list Z)) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (k: Z) (max_choir: Z)  (PreH1 : (k >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Z) (heights)) = numsSize)) (PreH5 : (0 <= k)) (PreH6 : (k <= numsSize)) (PreH7 : (0 <= max_choir)) (PreH8 : (max_choir <= numsSize)) (PreH9 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH10 : (ChoirDPRightSuffix heights right_values 0 )) (PreH11 : (ChoirBestPrefix heights k max_choir )),
  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ (ChoirMinimumRemovals heights (numsSize - max_choir ) ) ”
.

Definition choir_singing_entail_wit_13_split_goal_spatial :=
forall (heights: (@list Z)) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (k: Z) (max_choir: Z)  (PreH1 : (k >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Z) (heights)) = numsSize)) (PreH5 : (0 <= k)) (PreH6 : (k <= numsSize)) (PreH7 : (0 <= max_choir)) (PreH8 : (max_choir <= numsSize)) (PreH9 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH10 : (ChoirDPRightSuffix heights right_values 0 )) (PreH11 : (ChoirBestPrefix heights k max_choir )),
  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  (IntArray.undef_full ( &( "dp_left" ) ) 100 )
  **  (IntArray.undef_full ( &( "dp_right" ) ) 100 )
.

Definition choir_singing_return_wit_1 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (max_choir: Z)  (PreH1 : (1 <= numsSize)) (PreH2 : (numsSize <= 100)) (PreH3 : (0 <= max_choir)) (PreH4 : (max_choir <= numsSize)) (PreH5 : (ChoirMinimumRemovals heights (numsSize - max_choir ) )),
  (IntArray.full nums numsSize heights )
|--
  “ (ChoirMinimumRemovals heights (numsSize - max_choir ) ) ”
  &&  (IntArray.full nums numsSize heights )
.

Definition choir_singing_partial_solve_wit_1 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_written: (@list Z)) (right_written: (@list Z)) (i: Z)  (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Z) (heights)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : ((@Forall Z) ((@eq Z) (1)) left_written )) (PreH8 : ((@Forall Z) ((@eq Z) (1)) right_written )),
  (IntArray.full nums numsSize heights )
  **  (IntArray.seg ( &( "dp_left" ) ) 0 i left_written )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) i numsSize )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.seg ( &( "dp_right" ) ) 0 i right_written )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) i numsSize )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ (i < numsSize) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100) ”
  &&  “ (((@Zlength Z) (heights)) = numsSize) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= numsSize) ”
  &&  “ ((@Forall Z) ((@eq Z) (1)) left_written ) ”
  &&  “ ((@Forall Z) ((@eq Z) (1)) right_written ) ”
  &&  (((( &( "dp_left" ) ) + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ( &( "dp_left" ) ) (i + 1 ) numsSize )
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.seg ( &( "dp_left" ) ) 0 i left_written )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.seg ( &( "dp_right" ) ) 0 i right_written )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) i numsSize )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
.

Definition choir_singing_partial_solve_wit_2 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_written: (@list Z)) (right_written: (@list Z)) (i: Z)  (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Z) (heights)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : ((@Forall Z) ((@eq Z) (1)) left_written )) (PreH8 : ((@Forall Z) ((@eq Z) (1)) right_written )),
  (IntArray.seg ( &( "dp_left" ) ) 0 (i + 1 ) ((@app Z) (left_written) (((@cons Z) (1) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) (i + 1 ) numsSize )
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.seg ( &( "dp_right" ) ) 0 i right_written )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) i numsSize )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ (i < numsSize) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100) ”
  &&  “ (((@Zlength Z) (heights)) = numsSize) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= numsSize) ”
  &&  “ ((@Forall Z) ((@eq Z) (1)) left_written ) ”
  &&  “ ((@Forall Z) ((@eq Z) (1)) right_written ) ”
  &&  (((( &( "dp_right" ) ) + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ( &( "dp_right" ) ) (i + 1 ) numsSize )
  **  (IntArray.seg ( &( "dp_left" ) ) 0 (i + 1 ) ((@app Z) (left_written) (((@cons Z) (1) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) (i + 1 ) numsSize )
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.seg ( &( "dp_right" ) ) 0 i right_written )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
.

Definition choir_singing_partial_solve_wit_3 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j >= 0)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Z) (heights)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((-1) <= j)) (PreH8 : (j < i)) (PreH9 : (ChoirLeftInnerProgress heights left_values i (j + 1 ) )) (PreH10 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (IntArray.full nums numsSize heights )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ (j >= 0) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100) ”
  &&  “ (((@Zlength Z) (heights)) = numsSize) ”
  &&  “ (0 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ ((-1) <= j) ”
  &&  “ (j < i) ”
  &&  “ (ChoirLeftInnerProgress heights left_values i (j + 1 ) ) ”
  &&  “ ((@Forall Z) ((@eq Z) (1)) right_values ) ”
  &&  (((nums + (j * sizeof(INT)))) # Int  |-> (Znth j heights 0))
  **  (IntArray.missing_i nums j 0 numsSize heights )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
.

Definition choir_singing_partial_solve_wit_4 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j >= 0)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Z) (heights)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((-1) <= j)) (PreH8 : (j < i)) (PreH9 : (ChoirLeftInnerProgress heights left_values i (j + 1 ) )) (PreH10 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (IntArray.full nums numsSize heights )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ (j >= 0) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100) ”
  &&  “ (((@Zlength Z) (heights)) = numsSize) ”
  &&  “ (0 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ ((-1) <= j) ”
  &&  “ (j < i) ”
  &&  “ (ChoirLeftInnerProgress heights left_values i (j + 1 ) ) ”
  &&  “ ((@Forall Z) ((@eq Z) (1)) right_values ) ”
  &&  (((nums + (i * sizeof(INT)))) # Int  |-> (Znth i heights 0))
  **  (IntArray.missing_i nums i 0 numsSize heights )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
.

Definition choir_singing_partial_solve_wit_5 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j heights 0) < (Znth i heights 0))) (PreH2 : (j >= 0)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Z) (heights)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((-1) <= j)) (PreH9 : (j < i)) (PreH10 : (ChoirLeftInnerProgress heights left_values i (j + 1 ) )) (PreH11 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (IntArray.full nums numsSize heights )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ ((Znth j heights 0) < (Znth i heights 0)) ”
  &&  “ (j >= 0) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100) ”
  &&  “ (((@Zlength Z) (heights)) = numsSize) ”
  &&  “ (0 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ ((-1) <= j) ”
  &&  “ (j < i) ”
  &&  “ (ChoirLeftInnerProgress heights left_values i (j + 1 ) ) ”
  &&  “ ((@Forall Z) ((@eq Z) (1)) right_values ) ”
  &&  (((( &( "dp_left" ) ) + (j * sizeof(INT)))) # Int  |-> (Znth j left_values 0))
  **  (IntArray.missing_i ( &( "dp_left" ) ) j 0 numsSize left_values )
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
.

Definition choir_singing_partial_solve_wit_6 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j heights 0) < (Znth i heights 0))) (PreH2 : (j >= 0)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Z) (heights)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((-1) <= j)) (PreH9 : (j < i)) (PreH10 : (ChoirLeftInnerProgress heights left_values i (j + 1 ) )) (PreH11 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ ((Znth j heights 0) < (Znth i heights 0)) ”
  &&  “ (j >= 0) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100) ”
  &&  “ (((@Zlength Z) (heights)) = numsSize) ”
  &&  “ (0 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ ((-1) <= j) ”
  &&  “ (j < i) ”
  &&  “ (ChoirLeftInnerProgress heights left_values i (j + 1 ) ) ”
  &&  “ ((@Forall Z) ((@eq Z) (1)) right_values ) ”
  &&  (((( &( "dp_left" ) ) + (i * sizeof(INT)))) # Int  |-> (Znth i left_values 0))
  **  (IntArray.missing_i ( &( "dp_left" ) ) i 0 numsSize left_values )
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
.

Definition choir_singing_partial_solve_wit_7 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j left_values 0) + 1 ) > (Znth i left_values 0))) (PreH2 : ((Znth j heights 0) < (Znth i heights 0))) (PreH3 : (j >= 0)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Z) (heights)) = numsSize)) (PreH7 : (0 <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((-1) <= j)) (PreH10 : (j < i)) (PreH11 : (ChoirLeftInnerProgress heights left_values i (j + 1 ) )) (PreH12 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ (((Znth j left_values 0) + 1 ) > (Znth i left_values 0)) ”
  &&  “ ((Znth j heights 0) < (Znth i heights 0)) ”
  &&  “ (j >= 0) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100) ”
  &&  “ (((@Zlength Z) (heights)) = numsSize) ”
  &&  “ (0 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ ((-1) <= j) ”
  &&  “ (j < i) ”
  &&  “ (ChoirLeftInnerProgress heights left_values i (j + 1 ) ) ”
  &&  “ ((@Forall Z) ((@eq Z) (1)) right_values ) ”
  &&  (((( &( "dp_left" ) ) + (j * sizeof(INT)))) # Int  |-> (Znth j left_values 0))
  **  (IntArray.missing_i ( &( "dp_left" ) ) j 0 numsSize left_values )
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
.

Definition choir_singing_partial_solve_wit_8 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j left_values 0) + 1 ) > (Znth i left_values 0))) (PreH2 : ((Znth j heights 0) < (Znth i heights 0))) (PreH3 : (j >= 0)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Z) (heights)) = numsSize)) (PreH7 : (0 <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((-1) <= j)) (PreH10 : (j < i)) (PreH11 : (ChoirLeftInnerProgress heights left_values i (j + 1 ) )) (PreH12 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ (((Znth j left_values 0) + 1 ) > (Znth i left_values 0)) ”
  &&  “ ((Znth j heights 0) < (Znth i heights 0)) ”
  &&  “ (j >= 0) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100) ”
  &&  “ (((@Zlength Z) (heights)) = numsSize) ”
  &&  “ (0 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ ((-1) <= j) ”
  &&  “ (j < i) ”
  &&  “ (ChoirLeftInnerProgress heights left_values i (j + 1 ) ) ”
  &&  “ ((@Forall Z) ((@eq Z) (1)) right_values ) ”
  &&  (((( &( "dp_left" ) ) + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "dp_left" ) ) i 0 numsSize left_values )
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
.

Definition choir_singing_partial_solve_wit_9 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Z) (heights)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((i + 1 ) <= j)) (PreH8 : (j <= numsSize)) (PreH9 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH10 : (ChoirRightInnerProgress heights right_values i j )),
  (IntArray.full nums numsSize heights )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ (j < numsSize) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100) ”
  &&  “ (((@Zlength Z) (heights)) = numsSize) ”
  &&  “ (0 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= numsSize) ”
  &&  “ (ChoirDPLeftPrefix heights left_values numsSize ) ”
  &&  “ (ChoirRightInnerProgress heights right_values i j ) ”
  &&  (((nums + (j * sizeof(INT)))) # Int  |-> (Znth j heights 0))
  **  (IntArray.missing_i nums j 0 numsSize heights )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
.

Definition choir_singing_partial_solve_wit_10 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Z) (heights)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((i + 1 ) <= j)) (PreH8 : (j <= numsSize)) (PreH9 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH10 : (ChoirRightInnerProgress heights right_values i j )),
  (IntArray.full nums numsSize heights )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ (j < numsSize) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100) ”
  &&  “ (((@Zlength Z) (heights)) = numsSize) ”
  &&  “ (0 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= numsSize) ”
  &&  “ (ChoirDPLeftPrefix heights left_values numsSize ) ”
  &&  “ (ChoirRightInnerProgress heights right_values i j ) ”
  &&  (((nums + (i * sizeof(INT)))) # Int  |-> (Znth i heights 0))
  **  (IntArray.missing_i nums i 0 numsSize heights )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
.

Definition choir_singing_partial_solve_wit_11 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j heights 0) < (Znth i heights 0))) (PreH2 : (j < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Z) (heights)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((i + 1 ) <= j)) (PreH9 : (j <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH11 : (ChoirRightInnerProgress heights right_values i j )),
  (IntArray.full nums numsSize heights )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ ((Znth j heights 0) < (Znth i heights 0)) ”
  &&  “ (j < numsSize) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100) ”
  &&  “ (((@Zlength Z) (heights)) = numsSize) ”
  &&  “ (0 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= numsSize) ”
  &&  “ (ChoirDPLeftPrefix heights left_values numsSize ) ”
  &&  “ (ChoirRightInnerProgress heights right_values i j ) ”
  &&  (((( &( "dp_right" ) ) + (j * sizeof(INT)))) # Int  |-> (Znth j right_values 0))
  **  (IntArray.missing_i ( &( "dp_right" ) ) j 0 numsSize right_values )
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
.

Definition choir_singing_partial_solve_wit_12 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j heights 0) < (Znth i heights 0))) (PreH2 : (j < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Z) (heights)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((i + 1 ) <= j)) (PreH9 : (j <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH11 : (ChoirRightInnerProgress heights right_values i j )),
  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ ((Znth j heights 0) < (Znth i heights 0)) ”
  &&  “ (j < numsSize) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100) ”
  &&  “ (((@Zlength Z) (heights)) = numsSize) ”
  &&  “ (0 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= numsSize) ”
  &&  “ (ChoirDPLeftPrefix heights left_values numsSize ) ”
  &&  “ (ChoirRightInnerProgress heights right_values i j ) ”
  &&  (((( &( "dp_right" ) ) + (i * sizeof(INT)))) # Int  |-> (Znth i right_values 0))
  **  (IntArray.missing_i ( &( "dp_right" ) ) i 0 numsSize right_values )
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
.

Definition choir_singing_partial_solve_wit_13 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j right_values 0) + 1 ) > (Znth i right_values 0))) (PreH2 : ((Znth j heights 0) < (Znth i heights 0))) (PreH3 : (j < numsSize)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Z) (heights)) = numsSize)) (PreH7 : (0 <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((i + 1 ) <= j)) (PreH10 : (j <= numsSize)) (PreH11 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH12 : (ChoirRightInnerProgress heights right_values i j )),
  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ (((Znth j right_values 0) + 1 ) > (Znth i right_values 0)) ”
  &&  “ ((Znth j heights 0) < (Znth i heights 0)) ”
  &&  “ (j < numsSize) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100) ”
  &&  “ (((@Zlength Z) (heights)) = numsSize) ”
  &&  “ (0 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= numsSize) ”
  &&  “ (ChoirDPLeftPrefix heights left_values numsSize ) ”
  &&  “ (ChoirRightInnerProgress heights right_values i j ) ”
  &&  (((( &( "dp_right" ) ) + (j * sizeof(INT)))) # Int  |-> (Znth j right_values 0))
  **  (IntArray.missing_i ( &( "dp_right" ) ) j 0 numsSize right_values )
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
.

Definition choir_singing_partial_solve_wit_14 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j right_values 0) + 1 ) > (Znth i right_values 0))) (PreH2 : ((Znth j heights 0) < (Znth i heights 0))) (PreH3 : (j < numsSize)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Z) (heights)) = numsSize)) (PreH7 : (0 <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((i + 1 ) <= j)) (PreH10 : (j <= numsSize)) (PreH11 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH12 : (ChoirRightInnerProgress heights right_values i j )),
  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ (((Znth j right_values 0) + 1 ) > (Znth i right_values 0)) ”
  &&  “ ((Znth j heights 0) < (Znth i heights 0)) ”
  &&  “ (j < numsSize) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100) ”
  &&  “ (((@Zlength Z) (heights)) = numsSize) ”
  &&  “ (0 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= numsSize) ”
  &&  “ (ChoirDPLeftPrefix heights left_values numsSize ) ”
  &&  “ (ChoirRightInnerProgress heights right_values i j ) ”
  &&  (((( &( "dp_right" ) ) + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "dp_right" ) ) i 0 numsSize right_values )
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
.

Definition choir_singing_partial_solve_wit_15 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (k: Z) (max_choir: Z)  (PreH1 : (k < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Z) (heights)) = numsSize)) (PreH5 : (0 <= k)) (PreH6 : (k <= numsSize)) (PreH7 : (0 <= max_choir)) (PreH8 : (max_choir <= numsSize)) (PreH9 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH10 : (ChoirDPRightSuffix heights right_values 0 )) (PreH11 : (ChoirBestPrefix heights k max_choir )),
  (IntArray.full nums numsSize heights )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ (k < numsSize) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100) ”
  &&  “ (((@Zlength Z) (heights)) = numsSize) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= numsSize) ”
  &&  “ (0 <= max_choir) ”
  &&  “ (max_choir <= numsSize) ”
  &&  “ (ChoirDPLeftPrefix heights left_values numsSize ) ”
  &&  “ (ChoirDPRightSuffix heights right_values 0 ) ”
  &&  “ (ChoirBestPrefix heights k max_choir ) ”
  &&  (((( &( "dp_left" ) ) + (k * sizeof(INT)))) # Int  |-> (Znth k left_values 0))
  **  (IntArray.missing_i ( &( "dp_left" ) ) k 0 numsSize left_values )
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
.

Definition choir_singing_partial_solve_wit_16 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (k: Z) (max_choir: Z)  (PreH1 : (k < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Z) (heights)) = numsSize)) (PreH5 : (0 <= k)) (PreH6 : (k <= numsSize)) (PreH7 : (0 <= max_choir)) (PreH8 : (max_choir <= numsSize)) (PreH9 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH10 : (ChoirDPRightSuffix heights right_values 0 )) (PreH11 : (ChoirBestPrefix heights k max_choir )),
  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ (k < numsSize) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100) ”
  &&  “ (((@Zlength Z) (heights)) = numsSize) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= numsSize) ”
  &&  “ (0 <= max_choir) ”
  &&  “ (max_choir <= numsSize) ”
  &&  “ (ChoirDPLeftPrefix heights left_values numsSize ) ”
  &&  “ (ChoirDPRightSuffix heights right_values 0 ) ”
  &&  “ (ChoirBestPrefix heights k max_choir ) ”
  &&  (((( &( "dp_right" ) ) + (k * sizeof(INT)))) # Int  |-> (Znth k right_values 0))
  **  (IntArray.missing_i ( &( "dp_right" ) ) k 0 numsSize right_values )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
.

Definition choir_singing_partial_solve_wit_17 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (k: Z) (max_choir: Z)  (PreH1 : (((Znth k left_values 0) + (Znth k right_values 0) ) > max_choir)) (PreH2 : (k < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Z) (heights)) = numsSize)) (PreH6 : (0 <= k)) (PreH7 : (k <= numsSize)) (PreH8 : (0 <= max_choir)) (PreH9 : (max_choir <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH11 : (ChoirDPRightSuffix heights right_values 0 )) (PreH12 : (ChoirBestPrefix heights k max_choir )),
  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ (((Znth k left_values 0) + (Znth k right_values 0) ) > max_choir) ”
  &&  “ (k < numsSize) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100) ”
  &&  “ (((@Zlength Z) (heights)) = numsSize) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= numsSize) ”
  &&  “ (0 <= max_choir) ”
  &&  “ (max_choir <= numsSize) ”
  &&  “ (ChoirDPLeftPrefix heights left_values numsSize ) ”
  &&  “ (ChoirDPRightSuffix heights right_values 0 ) ”
  &&  “ (ChoirBestPrefix heights k max_choir ) ”
  &&  (((( &( "dp_left" ) ) + (k * sizeof(INT)))) # Int  |-> (Znth k left_values 0))
  **  (IntArray.missing_i ( &( "dp_left" ) ) k 0 numsSize left_values )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
.

Definition choir_singing_partial_solve_wit_18 :=
forall (heights: (@list Z)) (nums: Z) (numsSize: Z) (left_values: (@list Z)) (right_values: (@list Z)) (k: Z) (max_choir: Z)  (PreH1 : (((Znth k left_values 0) + (Znth k right_values 0) ) > max_choir)) (PreH2 : (k < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Z) (heights)) = numsSize)) (PreH6 : (0 <= k)) (PreH7 : (k <= numsSize)) (PreH8 : (0 <= max_choir)) (PreH9 : (max_choir <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize )) (PreH11 : (ChoirDPRightSuffix heights right_values 0 )) (PreH12 : (ChoirBestPrefix heights k max_choir )),
  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.full ( &( "dp_right" ) ) numsSize right_values )
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
|--
  “ (((Znth k left_values 0) + (Znth k right_values 0) ) > max_choir) ”
  &&  “ (k < numsSize) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100) ”
  &&  “ (((@Zlength Z) (heights)) = numsSize) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= numsSize) ”
  &&  “ (0 <= max_choir) ”
  &&  “ (max_choir <= numsSize) ”
  &&  “ (ChoirDPLeftPrefix heights left_values numsSize ) ”
  &&  “ (ChoirDPRightSuffix heights right_values 0 ) ”
  &&  “ (ChoirBestPrefix heights k max_choir ) ”
  &&  (((( &( "dp_right" ) ) + (k * sizeof(INT)))) # Int  |-> (Znth k right_values 0))
  **  (IntArray.missing_i ( &( "dp_right" ) ) k 0 numsSize right_values )
  **  (IntArray.full ( &( "dp_left" ) ) numsSize left_values )
  **  (IntArray.full nums numsSize heights )
  **  (IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100 )
  **  (IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100 )
.

Module Type VC_Correct.


Axiom proof_of_choir_singing_safety_wit_1 : choir_singing_safety_wit_1.
Axiom proof_of_choir_singing_safety_wit_2 : choir_singing_safety_wit_2.
Axiom proof_of_choir_singing_safety_wit_3 : choir_singing_safety_wit_3.
Axiom proof_of_choir_singing_safety_wit_4 : choir_singing_safety_wit_4.
Axiom proof_of_choir_singing_safety_wit_5 : choir_singing_safety_wit_5.
Axiom proof_of_choir_singing_safety_wit_6 : choir_singing_safety_wit_6.
Axiom proof_of_choir_singing_safety_wit_7 : choir_singing_safety_wit_7.
Axiom proof_of_choir_singing_safety_wit_8 : choir_singing_safety_wit_8.
Axiom proof_of_choir_singing_safety_wit_9 : choir_singing_safety_wit_9.
Axiom proof_of_choir_singing_safety_wit_10 : choir_singing_safety_wit_10.
Axiom proof_of_choir_singing_safety_wit_11 : choir_singing_safety_wit_11.
Axiom proof_of_choir_singing_safety_wit_12 : choir_singing_safety_wit_12.
Axiom proof_of_choir_singing_safety_wit_13 : choir_singing_safety_wit_13.
Axiom proof_of_choir_singing_safety_wit_14 : choir_singing_safety_wit_14.
Axiom proof_of_choir_singing_safety_wit_15 : choir_singing_safety_wit_15.
Axiom proof_of_choir_singing_safety_wit_16 : choir_singing_safety_wit_16.
Axiom proof_of_choir_singing_safety_wit_17 : choir_singing_safety_wit_17.
Axiom proof_of_choir_singing_safety_wit_18 : choir_singing_safety_wit_18.
Axiom proof_of_choir_singing_safety_wit_19 : choir_singing_safety_wit_19.
Axiom proof_of_choir_singing_safety_wit_20 : choir_singing_safety_wit_20.
Axiom proof_of_choir_singing_safety_wit_21 : choir_singing_safety_wit_21.
Axiom proof_of_choir_singing_safety_wit_22 : choir_singing_safety_wit_22.
Axiom proof_of_choir_singing_safety_wit_23 : choir_singing_safety_wit_23.
Axiom proof_of_choir_singing_safety_wit_24 : choir_singing_safety_wit_24.
Axiom proof_of_choir_singing_safety_wit_25 : choir_singing_safety_wit_25.
Axiom proof_of_choir_singing_safety_wit_26 : choir_singing_safety_wit_26.
Axiom proof_of_choir_singing_safety_wit_27 : choir_singing_safety_wit_27.
Axiom proof_of_choir_singing_safety_wit_28 : choir_singing_safety_wit_28.
Axiom proof_of_choir_singing_safety_wit_29 : choir_singing_safety_wit_29.
Axiom proof_of_choir_singing_safety_wit_30 : choir_singing_safety_wit_30.
Axiom proof_of_choir_singing_safety_wit_31 : choir_singing_safety_wit_31.
Axiom proof_of_choir_singing_safety_wit_32 : choir_singing_safety_wit_32.
Axiom proof_of_choir_singing_safety_wit_33 : choir_singing_safety_wit_33.
Axiom proof_of_choir_singing_safety_wit_34 : choir_singing_safety_wit_34.
Axiom proof_of_choir_singing_safety_wit_35 : choir_singing_safety_wit_35.
Axiom proof_of_choir_singing_safety_wit_36 : choir_singing_safety_wit_36.
Axiom proof_of_choir_singing_safety_wit_37 : choir_singing_safety_wit_37.
Axiom proof_of_choir_singing_safety_wit_38 : choir_singing_safety_wit_38.
Axiom proof_of_choir_singing_safety_wit_39 : choir_singing_safety_wit_39.
Axiom proof_of_choir_singing_safety_wit_40 : choir_singing_safety_wit_40.
Axiom proof_of_choir_singing_safety_wit_41 : choir_singing_safety_wit_41.
Axiom proof_of_choir_singing_safety_wit_42 : choir_singing_safety_wit_42.
Axiom proof_of_choir_singing_safety_wit_43 : choir_singing_safety_wit_43.
Axiom proof_of_choir_singing_safety_wit_44 : choir_singing_safety_wit_44.
Axiom proof_of_choir_singing_safety_wit_45 : choir_singing_safety_wit_45.
Axiom proof_of_choir_singing_safety_wit_46 : choir_singing_safety_wit_46.
Axiom proof_of_choir_singing_safety_wit_47 : choir_singing_safety_wit_47.
Axiom proof_of_choir_singing_safety_wit_48 : choir_singing_safety_wit_48.
Axiom proof_of_choir_singing_safety_wit_49 : choir_singing_safety_wit_49.
Axiom proof_of_choir_singing_entail_wit_1 : choir_singing_entail_wit_1.
Axiom proof_of_choir_singing_entail_wit_2 : choir_singing_entail_wit_2.
Axiom proof_of_choir_singing_entail_wit_3 : choir_singing_entail_wit_3.
Axiom proof_of_choir_singing_entail_wit_4 : choir_singing_entail_wit_4.
Axiom proof_of_choir_singing_entail_wit_5_1 : choir_singing_entail_wit_5_1.
Axiom proof_of_choir_singing_entail_wit_5_2 : choir_singing_entail_wit_5_2.
Axiom proof_of_choir_singing_entail_wit_5_3 : choir_singing_entail_wit_5_3.
Axiom proof_of_choir_singing_entail_wit_6 : choir_singing_entail_wit_6.
Axiom proof_of_choir_singing_entail_wit_7 : choir_singing_entail_wit_7.
Axiom proof_of_choir_singing_entail_wit_8 : choir_singing_entail_wit_8.
Axiom proof_of_choir_singing_entail_wit_9_1 : choir_singing_entail_wit_9_1.
Axiom proof_of_choir_singing_entail_wit_9_2 : choir_singing_entail_wit_9_2.
Axiom proof_of_choir_singing_entail_wit_9_3 : choir_singing_entail_wit_9_3.
Axiom proof_of_choir_singing_entail_wit_10 : choir_singing_entail_wit_10.
Axiom proof_of_choir_singing_entail_wit_11 : choir_singing_entail_wit_11.
Axiom proof_of_choir_singing_entail_wit_12_1 : choir_singing_entail_wit_12_1.
Axiom proof_of_choir_singing_entail_wit_12_2 : choir_singing_entail_wit_12_2.
Axiom proof_of_choir_singing_entail_wit_13 : choir_singing_entail_wit_13.
Axiom proof_of_choir_singing_return_wit_1 : choir_singing_return_wit_1.
Axiom proof_of_choir_singing_partial_solve_wit_1 : choir_singing_partial_solve_wit_1.
Axiom proof_of_choir_singing_partial_solve_wit_2 : choir_singing_partial_solve_wit_2.
Axiom proof_of_choir_singing_partial_solve_wit_3 : choir_singing_partial_solve_wit_3.
Axiom proof_of_choir_singing_partial_solve_wit_4 : choir_singing_partial_solve_wit_4.
Axiom proof_of_choir_singing_partial_solve_wit_5 : choir_singing_partial_solve_wit_5.
Axiom proof_of_choir_singing_partial_solve_wit_6 : choir_singing_partial_solve_wit_6.
Axiom proof_of_choir_singing_partial_solve_wit_7 : choir_singing_partial_solve_wit_7.
Axiom proof_of_choir_singing_partial_solve_wit_8 : choir_singing_partial_solve_wit_8.
Axiom proof_of_choir_singing_partial_solve_wit_9 : choir_singing_partial_solve_wit_9.
Axiom proof_of_choir_singing_partial_solve_wit_10 : choir_singing_partial_solve_wit_10.
Axiom proof_of_choir_singing_partial_solve_wit_11 : choir_singing_partial_solve_wit_11.
Axiom proof_of_choir_singing_partial_solve_wit_12 : choir_singing_partial_solve_wit_12.
Axiom proof_of_choir_singing_partial_solve_wit_13 : choir_singing_partial_solve_wit_13.
Axiom proof_of_choir_singing_partial_solve_wit_14 : choir_singing_partial_solve_wit_14.
Axiom proof_of_choir_singing_partial_solve_wit_15 : choir_singing_partial_solve_wit_15.
Axiom proof_of_choir_singing_partial_solve_wit_16 : choir_singing_partial_solve_wit_16.
Axiom proof_of_choir_singing_partial_solve_wit_17 : choir_singing_partial_solve_wit_17.
Axiom proof_of_choir_singing_partial_solve_wit_18 : choir_singing_partial_solve_wit_18.

End VC_Correct.
