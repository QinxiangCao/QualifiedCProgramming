From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.container_with_most_water_linear.container_with_most_water_linear_lib.
Local Open Scope sac.

Module Specs.
Module maxAreaLinear.
Definition default : naive_C_Rules.Spec ([ * i32; i32], i32)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * i32; i32], i32)%ctype
  (fun '((_ as height), (_ as heightSize)) =>
  (“ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (height <> 0) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full height heightSize l )))
  (fun '((_ as height), (_ as heightSize)) retval =>
  (“ (MaximumContainerArea l retval ) ”
  &&  (IntArray.full height heightSize l )))
  F.
End maxAreaLinear.
End Specs.

Module FnPtrSpec.
Module maxAreaLinear.
Definition default : Assertion :=
  func_ptr_spec ( &( "maxAreaLinear" ) ) Specs.maxAreaLinear.default.
End maxAreaLinear.
End FnPtrSpec.

(*----- Function maxAreaLinear -----*)

Definition maxAreaLinear_safety_wit_1 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z)  (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (height <> 0)) (PreH4 : (((@Zlength Z) (l)) = heightSize)) (PreH5 : ((@Forall Z) (Z.le (0)) l )) (PreH6 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "maximumArea" ) )) # Int  |->_)
  **  ((( &( "right" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |->_)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  (IntArray.full height heightSize l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maxAreaLinear_safety_wit_2 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z)  (PreH1 : (height = 0)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (height <> 0)) (PreH5 : (((@Zlength Z) (l)) = heightSize)) (PreH6 : ((@Forall Z) (Z.le (0)) l )) (PreH7 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "maximumArea" ) )) # Int  |->_)
  **  ((( &( "right" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |->_)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  (IntArray.full height heightSize l )
|--
  “ False ”
.

Definition maxAreaLinear_safety_wit_3 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z)  (PreH1 : (height <> 0)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (height <> 0)) (PreH5 : (((@Zlength Z) (l)) = heightSize)) (PreH6 : ((@Forall Z) (Z.le (0)) l )) (PreH7 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "maximumArea" ) )) # Int  |->_)
  **  ((( &( "right" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |->_)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  (IntArray.full height heightSize l )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition maxAreaLinear_safety_wit_4 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z)  (PreH1 : (heightSize < 2)) (PreH2 : (height <> 0)) (PreH3 : (2 <= heightSize)) (PreH4 : (heightSize <= 100000)) (PreH5 : (height <> 0)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : ((@Forall Z) (Z.le (0)) l )) (PreH8 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "maximumArea" ) )) # Int  |->_)
  **  ((( &( "right" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |->_)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  (IntArray.full height heightSize l )
|--
  “ False ”
.

Definition maxAreaLinear_safety_wit_5 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z)  (PreH1 : (heightSize >= 2)) (PreH2 : (height <> 0)) (PreH3 : (2 <= heightSize)) (PreH4 : (heightSize <= 100000)) (PreH5 : (height <> 0)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : ((@Forall Z) (Z.le (0)) l )) (PreH8 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "maximumArea" ) )) # Int  |->_)
  **  ((( &( "right" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |->_)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  (IntArray.full height heightSize l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maxAreaLinear_safety_wit_6 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z)  (PreH1 : (heightSize >= 2)) (PreH2 : (height <> 0)) (PreH3 : (2 <= heightSize)) (PreH4 : (heightSize <= 100000)) (PreH5 : (height <> 0)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : ((@Forall Z) (Z.le (0)) l )) (PreH8 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "maximumArea" ) )) # Int  |->_)
  **  ((( &( "right" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |-> 0)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  (IntArray.full height heightSize l )
|--
  “ ((heightSize - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (heightSize - 1 )) ”
.

Definition maxAreaLinear_safety_wit_7 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z)  (PreH1 : (heightSize >= 2)) (PreH2 : (height <> 0)) (PreH3 : (2 <= heightSize)) (PreH4 : (heightSize <= 100000)) (PreH5 : (height <> 0)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : ((@Forall Z) (Z.le (0)) l )) (PreH8 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "maximumArea" ) )) # Int  |->_)
  **  ((( &( "right" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |-> 0)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  (IntArray.full height heightSize l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maxAreaLinear_safety_wit_8 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z)  (PreH1 : (heightSize >= 2)) (PreH2 : (height <> 0)) (PreH3 : (2 <= heightSize)) (PreH4 : (heightSize <= 100000)) (PreH5 : (height <> 0)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : ((@Forall Z) (Z.le (0)) l )) (PreH8 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "maximumArea" ) )) # Int  |->_)
  **  ((( &( "right" ) )) # Int  |-> (heightSize - 1 ))
  **  ((( &( "left" ) )) # Int  |-> 0)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  (IntArray.full height heightSize l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maxAreaLinear_safety_wit_9 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (left: Z) (right: Z) (maximumArea: Z)  (PreH1 : (left < right)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = heightSize)) (PreH5 : (0 <= left)) (PreH6 : (left <= right)) (PreH7 : (right < heightSize)) (PreH8 : (0 <= maximumArea)) (PreH9 : (maximumArea <= 999990000)) (PreH10 : (LinearContainerTwoPointerInvariant l left right maximumArea )) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "width" ) )) # Int  |->_)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
  **  (IntArray.full height heightSize l )
|--
  “ ((right - left ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (right - left )) ”
.

Definition maxAreaLinear_safety_wit_10 :=
(
forall (l: (@list Z)) (height: Z) (heightSize: Z) (left: Z) (right: Z) (maximumArea: Z)  (PreH1 : ((Znth left l 0) < (Znth right l 0))) (PreH2 : (left < right)) (PreH3 : (2 <= heightSize)) (PreH4 : (heightSize <= 100000)) (PreH5 : (((@Zlength Z) (l)) = heightSize)) (PreH6 : (0 <= left)) (PreH7 : (left <= right)) (PreH8 : (right < heightSize)) (PreH9 : (0 <= maximumArea)) (PreH10 : (maximumArea <= 999990000)) (PreH11 : (LinearContainerTwoPointerInvariant l left right maximumArea )) (PreH12 : ((@Forall Z) (Z.le (0)) l )) (PreH13 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full height heightSize l )
  **  ((( &( "area" ) )) # Int  |->_)
  **  ((( &( "shorterHeight" ) )) # Int  |-> (Znth left l 0))
  **  ((( &( "width" ) )) # Int  |-> (right - left ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
|--
  “ (((right - left ) * (Znth left l 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((right - left ) * (Znth left l 0) )) ”
) \/
(
forall (l: (@list Z)) (height: Z) (heightSize: Z) (left: Z) (right: Z) (maximumArea: Z)  (PreH1 : ((Znth left l 0) < (Znth right l 0))) (PreH2 : (left < right)) (PreH3 : (2 <= heightSize)) (PreH4 : (heightSize <= 100000)) (PreH5 : (((@Zlength Z) (l)) = heightSize)) (PreH6 : (0 <= left)) (PreH7 : (left <= right)) (PreH8 : (right < heightSize)) (PreH9 : (0 <= maximumArea)) (PreH10 : (maximumArea <= 999990000)) (PreH11 : (LinearContainerTwoPointerInvariant l left right maximumArea )) (PreH12 : ((@Forall Z) (Z.le (0)) l )) (PreH13 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full height heightSize l )
  **  ((( &( "area" ) )) # Int  |->_)
  **  ((( &( "shorterHeight" ) )) # Int  |-> (Znth left l 0))
  **  ((( &( "width" ) )) # Int  |-> (right - left ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
|--
  “ (((right - left ) * (Znth left l 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((right - left ) * (Znth left l 0) )) ”
).

Definition maxAreaLinear_safety_wit_10_split_goal_1 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (left: Z) (right: Z) (maximumArea: Z)  (PreH1 : ((Znth left l 0) < (Znth right l 0))) (PreH2 : (left < right)) (PreH3 : (2 <= heightSize)) (PreH4 : (heightSize <= 100000)) (PreH5 : (((@Zlength Z) (l)) = heightSize)) (PreH6 : (0 <= left)) (PreH7 : (left <= right)) (PreH8 : (right < heightSize)) (PreH9 : (0 <= maximumArea)) (PreH10 : (maximumArea <= 999990000)) (PreH11 : (LinearContainerTwoPointerInvariant l left right maximumArea )) (PreH12 : ((@Forall Z) (Z.le (0)) l )) (PreH13 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full height heightSize l )
  **  ((( &( "area" ) )) # Int  |->_)
  **  ((( &( "shorterHeight" ) )) # Int  |-> (Znth left l 0))
  **  ((( &( "width" ) )) # Int  |-> (right - left ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
|--
  “ (((right - left ) * (Znth left l 0) ) <= INT_MAX) ”
.

Definition maxAreaLinear_safety_wit_10_split_goal_2 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (left: Z) (right: Z) (maximumArea: Z)  (PreH1 : ((Znth left l 0) < (Znth right l 0))) (PreH2 : (left < right)) (PreH3 : (2 <= heightSize)) (PreH4 : (heightSize <= 100000)) (PreH5 : (((@Zlength Z) (l)) = heightSize)) (PreH6 : (0 <= left)) (PreH7 : (left <= right)) (PreH8 : (right < heightSize)) (PreH9 : (0 <= maximumArea)) (PreH10 : (maximumArea <= 999990000)) (PreH11 : (LinearContainerTwoPointerInvariant l left right maximumArea )) (PreH12 : ((@Forall Z) (Z.le (0)) l )) (PreH13 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full height heightSize l )
  **  ((( &( "area" ) )) # Int  |->_)
  **  ((( &( "shorterHeight" ) )) # Int  |-> (Znth left l 0))
  **  ((( &( "width" ) )) # Int  |-> (right - left ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
|--
  “ ((INT_MIN) <= ((right - left ) * (Znth left l 0) )) ”
.

Definition maxAreaLinear_safety_wit_11 :=
(
forall (l: (@list Z)) (height: Z) (heightSize: Z) (left: Z) (right: Z) (maximumArea: Z)  (PreH1 : ((Znth left l 0) >= (Znth right l 0))) (PreH2 : (left < right)) (PreH3 : (2 <= heightSize)) (PreH4 : (heightSize <= 100000)) (PreH5 : (((@Zlength Z) (l)) = heightSize)) (PreH6 : (0 <= left)) (PreH7 : (left <= right)) (PreH8 : (right < heightSize)) (PreH9 : (0 <= maximumArea)) (PreH10 : (maximumArea <= 999990000)) (PreH11 : (LinearContainerTwoPointerInvariant l left right maximumArea )) (PreH12 : ((@Forall Z) (Z.le (0)) l )) (PreH13 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full height heightSize l )
  **  ((( &( "area" ) )) # Int  |->_)
  **  ((( &( "shorterHeight" ) )) # Int  |-> (Znth right l 0))
  **  ((( &( "width" ) )) # Int  |-> (right - left ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
|--
  “ (((right - left ) * (Znth right l 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((right - left ) * (Znth right l 0) )) ”
) \/
(
forall (l: (@list Z)) (height: Z) (heightSize: Z) (left: Z) (right: Z) (maximumArea: Z)  (PreH1 : ((Znth left l 0) >= (Znth right l 0))) (PreH2 : (left < right)) (PreH3 : (2 <= heightSize)) (PreH4 : (heightSize <= 100000)) (PreH5 : (((@Zlength Z) (l)) = heightSize)) (PreH6 : (0 <= left)) (PreH7 : (left <= right)) (PreH8 : (right < heightSize)) (PreH9 : (0 <= maximumArea)) (PreH10 : (maximumArea <= 999990000)) (PreH11 : (LinearContainerTwoPointerInvariant l left right maximumArea )) (PreH12 : ((@Forall Z) (Z.le (0)) l )) (PreH13 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full height heightSize l )
  **  ((( &( "area" ) )) # Int  |->_)
  **  ((( &( "shorterHeight" ) )) # Int  |-> (Znth right l 0))
  **  ((( &( "width" ) )) # Int  |-> (right - left ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
|--
  “ (((right - left ) * (Znth right l 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((right - left ) * (Znth right l 0) )) ”
).

Definition maxAreaLinear_safety_wit_11_split_goal_1 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (left: Z) (right: Z) (maximumArea: Z)  (PreH1 : ((Znth left l 0) >= (Znth right l 0))) (PreH2 : (left < right)) (PreH3 : (2 <= heightSize)) (PreH4 : (heightSize <= 100000)) (PreH5 : (((@Zlength Z) (l)) = heightSize)) (PreH6 : (0 <= left)) (PreH7 : (left <= right)) (PreH8 : (right < heightSize)) (PreH9 : (0 <= maximumArea)) (PreH10 : (maximumArea <= 999990000)) (PreH11 : (LinearContainerTwoPointerInvariant l left right maximumArea )) (PreH12 : ((@Forall Z) (Z.le (0)) l )) (PreH13 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full height heightSize l )
  **  ((( &( "area" ) )) # Int  |->_)
  **  ((( &( "shorterHeight" ) )) # Int  |-> (Znth right l 0))
  **  ((( &( "width" ) )) # Int  |-> (right - left ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
|--
  “ (((right - left ) * (Znth right l 0) ) <= INT_MAX) ”
.

Definition maxAreaLinear_safety_wit_11_split_goal_2 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (left: Z) (right: Z) (maximumArea: Z)  (PreH1 : ((Znth left l 0) >= (Znth right l 0))) (PreH2 : (left < right)) (PreH3 : (2 <= heightSize)) (PreH4 : (heightSize <= 100000)) (PreH5 : (((@Zlength Z) (l)) = heightSize)) (PreH6 : (0 <= left)) (PreH7 : (left <= right)) (PreH8 : (right < heightSize)) (PreH9 : (0 <= maximumArea)) (PreH10 : (maximumArea <= 999990000)) (PreH11 : (LinearContainerTwoPointerInvariant l left right maximumArea )) (PreH12 : ((@Forall Z) (Z.le (0)) l )) (PreH13 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full height heightSize l )
  **  ((( &( "area" ) )) # Int  |->_)
  **  ((( &( "shorterHeight" ) )) # Int  |-> (Znth right l 0))
  **  ((( &( "width" ) )) # Int  |-> (right - left ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
|--
  “ ((INT_MIN) <= ((right - left ) * (Znth right l 0) )) ”
.

Definition maxAreaLinear_safety_wit_12 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (left: Z) (right: Z) (width: Z) (shorterHeight: Z) (area: Z) (maximumArea: Z)  (PreH1 : ((Znth left l 0) < (Znth right l 0))) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = heightSize)) (PreH5 : (0 <= left)) (PreH6 : (left < right)) (PreH7 : (right < heightSize)) (PreH8 : (width = (right - left ))) (PreH9 : (1 <= width)) (PreH10 : (width <= 99999)) (PreH11 : (shorterHeight = (LinearContainerHeight (l) (left) (right)))) (PreH12 : (0 <= shorterHeight)) (PreH13 : (shorterHeight <= 10000)) (PreH14 : (area = (LinearContainerArea (l) (left) (right)))) (PreH15 : (0 <= area)) (PreH16 : (area <= maximumArea)) (PreH17 : (0 <= maximumArea)) (PreH18 : (maximumArea <= 999990000)) (PreH19 : (LinearContainerTwoPointerInvariant l left right maximumArea )) (PreH20 : ((@Forall Z) (Z.le (0)) l )) (PreH21 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full height heightSize l )
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "shorterHeight" ) )) # Int  |-> shorterHeight)
  **  ((( &( "area" ) )) # Int  |-> area)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
|--
  “ ((left + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (left + 1 )) ”
.

Definition maxAreaLinear_safety_wit_13 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (left: Z) (right: Z) (width: Z) (shorterHeight: Z) (area: Z) (maximumArea: Z)  (PreH1 : ((Znth left l 0) < (Znth right l 0))) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = heightSize)) (PreH5 : (0 <= left)) (PreH6 : (left < right)) (PreH7 : (right < heightSize)) (PreH8 : (width = (right - left ))) (PreH9 : (1 <= width)) (PreH10 : (width <= 99999)) (PreH11 : (shorterHeight = (LinearContainerHeight (l) (left) (right)))) (PreH12 : (0 <= shorterHeight)) (PreH13 : (shorterHeight <= 10000)) (PreH14 : (area = (LinearContainerArea (l) (left) (right)))) (PreH15 : (0 <= area)) (PreH16 : (area <= maximumArea)) (PreH17 : (0 <= maximumArea)) (PreH18 : (maximumArea <= 999990000)) (PreH19 : (LinearContainerTwoPointerInvariant l left right maximumArea )) (PreH20 : ((@Forall Z) (Z.le (0)) l )) (PreH21 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full height heightSize l )
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "shorterHeight" ) )) # Int  |-> shorterHeight)
  **  ((( &( "area" ) )) # Int  |-> area)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maxAreaLinear_safety_wit_14 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (left: Z) (right: Z) (width: Z) (shorterHeight: Z) (area: Z) (maximumArea: Z)  (PreH1 : ((Znth left l 0) >= (Znth right l 0))) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = heightSize)) (PreH5 : (0 <= left)) (PreH6 : (left < right)) (PreH7 : (right < heightSize)) (PreH8 : (width = (right - left ))) (PreH9 : (1 <= width)) (PreH10 : (width <= 99999)) (PreH11 : (shorterHeight = (LinearContainerHeight (l) (left) (right)))) (PreH12 : (0 <= shorterHeight)) (PreH13 : (shorterHeight <= 10000)) (PreH14 : (area = (LinearContainerArea (l) (left) (right)))) (PreH15 : (0 <= area)) (PreH16 : (area <= maximumArea)) (PreH17 : (0 <= maximumArea)) (PreH18 : (maximumArea <= 999990000)) (PreH19 : (LinearContainerTwoPointerInvariant l left right maximumArea )) (PreH20 : ((@Forall Z) (Z.le (0)) l )) (PreH21 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full height heightSize l )
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "shorterHeight" ) )) # Int  |-> shorterHeight)
  **  ((( &( "area" ) )) # Int  |-> area)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
|--
  “ ((right - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (right - 1 )) ”
.

Definition maxAreaLinear_safety_wit_15 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (left: Z) (right: Z) (width: Z) (shorterHeight: Z) (area: Z) (maximumArea: Z)  (PreH1 : ((Znth left l 0) >= (Znth right l 0))) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = heightSize)) (PreH5 : (0 <= left)) (PreH6 : (left < right)) (PreH7 : (right < heightSize)) (PreH8 : (width = (right - left ))) (PreH9 : (1 <= width)) (PreH10 : (width <= 99999)) (PreH11 : (shorterHeight = (LinearContainerHeight (l) (left) (right)))) (PreH12 : (0 <= shorterHeight)) (PreH13 : (shorterHeight <= 10000)) (PreH14 : (area = (LinearContainerArea (l) (left) (right)))) (PreH15 : (0 <= area)) (PreH16 : (area <= maximumArea)) (PreH17 : (0 <= maximumArea)) (PreH18 : (maximumArea <= 999990000)) (PreH19 : (LinearContainerTwoPointerInvariant l left right maximumArea )) (PreH20 : ((@Forall Z) (Z.le (0)) l )) (PreH21 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full height heightSize l )
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "shorterHeight" ) )) # Int  |-> shorterHeight)
  **  ((( &( "area" ) )) # Int  |-> area)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maxAreaLinear_entail_wit_1 :=
(
forall (l: (@list Z)) (height: Z) (heightSize: Z)  (PreH1 : (heightSize >= 2)) (PreH2 : (height <> 0)) (PreH3 : (2 <= heightSize)) (PreH4 : (heightSize <= 100000)) (PreH5 : (height <> 0)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : ((@Forall Z) (Z.le (0)) l )) (PreH8 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full height heightSize l )
|--
  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (heightSize - 1 )) ”
  &&  “ ((heightSize - 1 ) < heightSize) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 999990000) ”
  &&  “ (LinearContainerTwoPointerInvariant l 0 (heightSize - 1 ) 0 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full height heightSize l )
) \/
(
forall (l: (@list Z)) (height: Z) (heightSize: Z)  (PreH1 : (heightSize >= 2)) (PreH2 : (height <> 0)) (PreH3 : (2 <= heightSize)) (PreH4 : (heightSize <= 100000)) (PreH5 : (height <> 0)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : ((@Forall Z) (Z.le (0)) l )) (PreH8 : ((@Forall Z) (Z.ge (10000)) l )),
  TT && emp 
|--
  “ (LinearContainerTwoPointerInvariant l 0 (heightSize - 1 ) 0 ) ”
  &&  emp
).

Definition maxAreaLinear_entail_wit_1_split_goal_1 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z)  (PreH1 : (heightSize >= 2)) (PreH2 : (height <> 0)) (PreH3 : (2 <= heightSize)) (PreH4 : (heightSize <= 100000)) (PreH5 : (height <> 0)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : ((@Forall Z) (Z.le (0)) l )) (PreH8 : ((@Forall Z) (Z.ge (10000)) l )),
  (LinearContainerTwoPointerInvariant l 0 (heightSize - 1 ) 0 )
.

Definition maxAreaLinear_entail_wit_2_1 :=
(
forall (l: (@list Z)) (height: Z) (heightSize: Z) (left: Z) (right: Z) (maximumArea: Z)  (PreH1 : (((right - left ) * (Znth left l 0) ) > maximumArea)) (PreH2 : ((Znth left l 0) < (Znth right l 0))) (PreH3 : (left < right)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (0 <= left)) (PreH8 : (left <= right)) (PreH9 : (right < heightSize)) (PreH10 : (0 <= maximumArea)) (PreH11 : (maximumArea <= 999990000)) (PreH12 : (LinearContainerTwoPointerInvariant l left right maximumArea )) (PreH13 : ((@Forall Z) (Z.le (0)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full height heightSize l )
|--
  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (0 <= left) ”
  &&  “ (left < right) ”
  &&  “ (right < heightSize) ”
  &&  “ ((right - left ) = (right - left )) ”
  &&  “ (1 <= (right - left )) ”
  &&  “ ((right - left ) <= 99999) ”
  &&  “ ((Znth left l 0) = (LinearContainerHeight (l) (left) (right))) ”
  &&  “ (0 <= (Znth left l 0)) ”
  &&  “ ((Znth left l 0) <= 10000) ”
  &&  “ (((right - left ) * (Znth left l 0) ) = (LinearContainerArea (l) (left) (right))) ”
  &&  “ (0 <= ((right - left ) * (Znth left l 0) )) ”
  &&  “ (((right - left ) * (Znth left l 0) ) <= ((right - left ) * (Znth left l 0) )) ”
  &&  “ (0 <= ((right - left ) * (Znth left l 0) )) ”
  &&  “ (((right - left ) * (Znth left l 0) ) <= 999990000) ”
  &&  “ (LinearContainerTwoPointerInvariant l left right ((right - left ) * (Znth left l 0) ) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full height heightSize l )
) \/
(
forall (l: (@list Z)) (heightSize: Z) (left: Z) (right: Z) (maximumArea: Z)  (PreH1 : (((right - left ) * (Znth left l 0) ) > maximumArea)) (PreH2 : ((Znth left l 0) < (Znth right l 0))) (PreH3 : (left < right)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (0 <= left)) (PreH8 : (left <= right)) (PreH9 : (right < heightSize)) (PreH10 : (0 <= maximumArea)) (PreH11 : (maximumArea <= 999990000)) (PreH12 : (LinearContainerTwoPointerInvariant l left right maximumArea )) (PreH13 : ((@Forall Z) (Z.le (0)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  TT && emp 
|--
  “ (LinearContainerTwoPointerInvariant l left right ((right - left ) * (Znth left l 0) ) ) ”
  &&  “ (((right - left ) * (Znth left l 0) ) <= 999990000) ”
  &&  “ (((right - left ) * (Znth left l 0) ) = (LinearContainerArea (l) (left) (right))) ”
  &&  “ ((Znth left l 0) <= 10000) ”
  &&  “ (0 <= (Znth left l 0)) ”
  &&  “ ((Znth left l 0) = (LinearContainerHeight (l) (left) (right))) ”
  &&  emp
).

Definition maxAreaLinear_entail_wit_2_1_split_goal_1 :=
forall (l: (@list Z)) (heightSize: Z) (left: Z) (right: Z) (maximumArea: Z)  (PreH1 : (((right - left ) * (Znth left l 0) ) > maximumArea)) (PreH2 : ((Znth left l 0) < (Znth right l 0))) (PreH3 : (left < right)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (0 <= left)) (PreH8 : (left <= right)) (PreH9 : (right < heightSize)) (PreH10 : (0 <= maximumArea)) (PreH11 : (maximumArea <= 999990000)) (PreH12 : (LinearContainerTwoPointerInvariant l left right maximumArea )) (PreH13 : ((@Forall Z) (Z.le (0)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  (LinearContainerTwoPointerInvariant l left right ((right - left ) * (Znth left l 0) ) )
.

Definition maxAreaLinear_entail_wit_2_1_split_goal_2 :=
forall (l: (@list Z)) (heightSize: Z) (left: Z) (right: Z) (maximumArea: Z)  (PreH1 : (((right - left ) * (Znth left l 0) ) > maximumArea)) (PreH2 : ((Znth left l 0) < (Znth right l 0))) (PreH3 : (left < right)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (0 <= left)) (PreH8 : (left <= right)) (PreH9 : (right < heightSize)) (PreH10 : (0 <= maximumArea)) (PreH11 : (maximumArea <= 999990000)) (PreH12 : (LinearContainerTwoPointerInvariant l left right maximumArea )) (PreH13 : ((@Forall Z) (Z.le (0)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  (((right - left ) * (Znth left l 0) ) <= 999990000)
.

Definition maxAreaLinear_entail_wit_2_1_split_goal_3 :=
forall (l: (@list Z)) (heightSize: Z) (left: Z) (right: Z) (maximumArea: Z)  (PreH1 : (((right - left ) * (Znth left l 0) ) > maximumArea)) (PreH2 : ((Znth left l 0) < (Znth right l 0))) (PreH3 : (left < right)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (0 <= left)) (PreH8 : (left <= right)) (PreH9 : (right < heightSize)) (PreH10 : (0 <= maximumArea)) (PreH11 : (maximumArea <= 999990000)) (PreH12 : (LinearContainerTwoPointerInvariant l left right maximumArea )) (PreH13 : ((@Forall Z) (Z.le (0)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  (((right - left ) * (Znth left l 0) ) = (LinearContainerArea (l) (left) (right)))
.

Definition maxAreaLinear_entail_wit_2_1_split_goal_4 :=
forall (l: (@list Z)) (heightSize: Z) (left: Z) (right: Z) (maximumArea: Z)  (PreH1 : (((right - left ) * (Znth left l 0) ) > maximumArea)) (PreH2 : ((Znth left l 0) < (Znth right l 0))) (PreH3 : (left < right)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (0 <= left)) (PreH8 : (left <= right)) (PreH9 : (right < heightSize)) (PreH10 : (0 <= maximumArea)) (PreH11 : (maximumArea <= 999990000)) (PreH12 : (LinearContainerTwoPointerInvariant l left right maximumArea )) (PreH13 : ((@Forall Z) (Z.le (0)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  ((Znth left l 0) <= 10000)
.

Definition maxAreaLinear_entail_wit_2_1_split_goal_5 :=
forall (l: (@list Z)) (heightSize: Z) (left: Z) (right: Z) (maximumArea: Z)  (PreH1 : (((right - left ) * (Znth left l 0) ) > maximumArea)) (PreH2 : ((Znth left l 0) < (Znth right l 0))) (PreH3 : (left < right)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (0 <= left)) (PreH8 : (left <= right)) (PreH9 : (right < heightSize)) (PreH10 : (0 <= maximumArea)) (PreH11 : (maximumArea <= 999990000)) (PreH12 : (LinearContainerTwoPointerInvariant l left right maximumArea )) (PreH13 : ((@Forall Z) (Z.le (0)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  (0 <= (Znth left l 0))
.

Definition maxAreaLinear_entail_wit_2_1_split_goal_6 :=
forall (l: (@list Z)) (heightSize: Z) (left: Z) (right: Z) (maximumArea: Z)  (PreH1 : (((right - left ) * (Znth left l 0) ) > maximumArea)) (PreH2 : ((Znth left l 0) < (Znth right l 0))) (PreH3 : (left < right)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (0 <= left)) (PreH8 : (left <= right)) (PreH9 : (right < heightSize)) (PreH10 : (0 <= maximumArea)) (PreH11 : (maximumArea <= 999990000)) (PreH12 : (LinearContainerTwoPointerInvariant l left right maximumArea )) (PreH13 : ((@Forall Z) (Z.le (0)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  ((Znth left l 0) = (LinearContainerHeight (l) (left) (right)))
.

Definition maxAreaLinear_entail_wit_2_2 :=
(
forall (l: (@list Z)) (height: Z) (heightSize: Z) (left: Z) (right: Z) (maximumArea: Z)  (PreH1 : (((right - left ) * (Znth right l 0) ) > maximumArea)) (PreH2 : ((Znth left l 0) >= (Znth right l 0))) (PreH3 : (left < right)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (0 <= left)) (PreH8 : (left <= right)) (PreH9 : (right < heightSize)) (PreH10 : (0 <= maximumArea)) (PreH11 : (maximumArea <= 999990000)) (PreH12 : (LinearContainerTwoPointerInvariant l left right maximumArea )) (PreH13 : ((@Forall Z) (Z.le (0)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full height heightSize l )
|--
  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (0 <= left) ”
  &&  “ (left < right) ”
  &&  “ (right < heightSize) ”
  &&  “ ((right - left ) = (right - left )) ”
  &&  “ (1 <= (right - left )) ”
  &&  “ ((right - left ) <= 99999) ”
  &&  “ ((Znth right l 0) = (LinearContainerHeight (l) (left) (right))) ”
  &&  “ (0 <= (Znth right l 0)) ”
  &&  “ ((Znth right l 0) <= 10000) ”
  &&  “ (((right - left ) * (Znth right l 0) ) = (LinearContainerArea (l) (left) (right))) ”
  &&  “ (0 <= ((right - left ) * (Znth right l 0) )) ”
  &&  “ (((right - left ) * (Znth right l 0) ) <= ((right - left ) * (Znth right l 0) )) ”
  &&  “ (0 <= ((right - left ) * (Znth right l 0) )) ”
  &&  “ (((right - left ) * (Znth right l 0) ) <= 999990000) ”
  &&  “ (LinearContainerTwoPointerInvariant l left right ((right - left ) * (Znth right l 0) ) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full height heightSize l )
) \/
(
forall (l: (@list Z)) (heightSize: Z) (left: Z) (right: Z) (maximumArea: Z)  (PreH1 : (((right - left ) * (Znth right l 0) ) > maximumArea)) (PreH2 : ((Znth left l 0) >= (Znth right l 0))) (PreH3 : (left < right)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (0 <= left)) (PreH8 : (left <= right)) (PreH9 : (right < heightSize)) (PreH10 : (0 <= maximumArea)) (PreH11 : (maximumArea <= 999990000)) (PreH12 : (LinearContainerTwoPointerInvariant l left right maximumArea )) (PreH13 : ((@Forall Z) (Z.le (0)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  TT && emp 
|--
  “ (LinearContainerTwoPointerInvariant l left right ((right - left ) * (Znth right l 0) ) ) ”
  &&  “ (((right - left ) * (Znth right l 0) ) <= 999990000) ”
  &&  “ (((right - left ) * (Znth right l 0) ) = (LinearContainerArea (l) (left) (right))) ”
  &&  “ ((Znth right l 0) <= 10000) ”
  &&  “ (0 <= (Znth right l 0)) ”
  &&  “ ((Znth right l 0) = (LinearContainerHeight (l) (left) (right))) ”
  &&  emp
).

Definition maxAreaLinear_entail_wit_2_2_split_goal_1 :=
forall (l: (@list Z)) (heightSize: Z) (left: Z) (right: Z) (maximumArea: Z)  (PreH1 : (((right - left ) * (Znth right l 0) ) > maximumArea)) (PreH2 : ((Znth left l 0) >= (Znth right l 0))) (PreH3 : (left < right)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (0 <= left)) (PreH8 : (left <= right)) (PreH9 : (right < heightSize)) (PreH10 : (0 <= maximumArea)) (PreH11 : (maximumArea <= 999990000)) (PreH12 : (LinearContainerTwoPointerInvariant l left right maximumArea )) (PreH13 : ((@Forall Z) (Z.le (0)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  (LinearContainerTwoPointerInvariant l left right ((right - left ) * (Znth right l 0) ) )
.

Definition maxAreaLinear_entail_wit_2_2_split_goal_2 :=
forall (l: (@list Z)) (heightSize: Z) (left: Z) (right: Z) (maximumArea: Z)  (PreH1 : (((right - left ) * (Znth right l 0) ) > maximumArea)) (PreH2 : ((Znth left l 0) >= (Znth right l 0))) (PreH3 : (left < right)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (0 <= left)) (PreH8 : (left <= right)) (PreH9 : (right < heightSize)) (PreH10 : (0 <= maximumArea)) (PreH11 : (maximumArea <= 999990000)) (PreH12 : (LinearContainerTwoPointerInvariant l left right maximumArea )) (PreH13 : ((@Forall Z) (Z.le (0)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  (((right - left ) * (Znth right l 0) ) <= 999990000)
.

Definition maxAreaLinear_entail_wit_2_2_split_goal_3 :=
forall (l: (@list Z)) (heightSize: Z) (left: Z) (right: Z) (maximumArea: Z)  (PreH1 : (((right - left ) * (Znth right l 0) ) > maximumArea)) (PreH2 : ((Znth left l 0) >= (Znth right l 0))) (PreH3 : (left < right)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (0 <= left)) (PreH8 : (left <= right)) (PreH9 : (right < heightSize)) (PreH10 : (0 <= maximumArea)) (PreH11 : (maximumArea <= 999990000)) (PreH12 : (LinearContainerTwoPointerInvariant l left right maximumArea )) (PreH13 : ((@Forall Z) (Z.le (0)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  (((right - left ) * (Znth right l 0) ) = (LinearContainerArea (l) (left) (right)))
.

Definition maxAreaLinear_entail_wit_2_2_split_goal_4 :=
forall (l: (@list Z)) (heightSize: Z) (left: Z) (right: Z) (maximumArea: Z)  (PreH1 : (((right - left ) * (Znth right l 0) ) > maximumArea)) (PreH2 : ((Znth left l 0) >= (Znth right l 0))) (PreH3 : (left < right)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (0 <= left)) (PreH8 : (left <= right)) (PreH9 : (right < heightSize)) (PreH10 : (0 <= maximumArea)) (PreH11 : (maximumArea <= 999990000)) (PreH12 : (LinearContainerTwoPointerInvariant l left right maximumArea )) (PreH13 : ((@Forall Z) (Z.le (0)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  ((Znth right l 0) <= 10000)
.

Definition maxAreaLinear_entail_wit_2_2_split_goal_5 :=
forall (l: (@list Z)) (heightSize: Z) (left: Z) (right: Z) (maximumArea: Z)  (PreH1 : (((right - left ) * (Znth right l 0) ) > maximumArea)) (PreH2 : ((Znth left l 0) >= (Znth right l 0))) (PreH3 : (left < right)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (0 <= left)) (PreH8 : (left <= right)) (PreH9 : (right < heightSize)) (PreH10 : (0 <= maximumArea)) (PreH11 : (maximumArea <= 999990000)) (PreH12 : (LinearContainerTwoPointerInvariant l left right maximumArea )) (PreH13 : ((@Forall Z) (Z.le (0)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  (0 <= (Znth right l 0))
.

Definition maxAreaLinear_entail_wit_2_2_split_goal_6 :=
forall (l: (@list Z)) (heightSize: Z) (left: Z) (right: Z) (maximumArea: Z)  (PreH1 : (((right - left ) * (Znth right l 0) ) > maximumArea)) (PreH2 : ((Znth left l 0) >= (Znth right l 0))) (PreH3 : (left < right)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (0 <= left)) (PreH8 : (left <= right)) (PreH9 : (right < heightSize)) (PreH10 : (0 <= maximumArea)) (PreH11 : (maximumArea <= 999990000)) (PreH12 : (LinearContainerTwoPointerInvariant l left right maximumArea )) (PreH13 : ((@Forall Z) (Z.le (0)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  ((Znth right l 0) = (LinearContainerHeight (l) (left) (right)))
.

Definition maxAreaLinear_entail_wit_2_3 :=
(
forall (l: (@list Z)) (height: Z) (heightSize: Z) (left: Z) (right: Z) (maximumArea: Z)  (PreH1 : (((right - left ) * (Znth left l 0) ) <= maximumArea)) (PreH2 : ((Znth left l 0) < (Znth right l 0))) (PreH3 : (left < right)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (0 <= left)) (PreH8 : (left <= right)) (PreH9 : (right < heightSize)) (PreH10 : (0 <= maximumArea)) (PreH11 : (maximumArea <= 999990000)) (PreH12 : (LinearContainerTwoPointerInvariant l left right maximumArea )) (PreH13 : ((@Forall Z) (Z.le (0)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full height heightSize l )
|--
  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (0 <= left) ”
  &&  “ (left < right) ”
  &&  “ (right < heightSize) ”
  &&  “ ((right - left ) = (right - left )) ”
  &&  “ (1 <= (right - left )) ”
  &&  “ ((right - left ) <= 99999) ”
  &&  “ ((Znth left l 0) = (LinearContainerHeight (l) (left) (right))) ”
  &&  “ (0 <= (Znth left l 0)) ”
  &&  “ ((Znth left l 0) <= 10000) ”
  &&  “ (((right - left ) * (Znth left l 0) ) = (LinearContainerArea (l) (left) (right))) ”
  &&  “ (0 <= ((right - left ) * (Znth left l 0) )) ”
  &&  “ (((right - left ) * (Znth left l 0) ) <= maximumArea) ”
  &&  “ (0 <= maximumArea) ”
  &&  “ (maximumArea <= 999990000) ”
  &&  “ (LinearContainerTwoPointerInvariant l left right maximumArea ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full height heightSize l )
) \/
(
forall (l: (@list Z)) (heightSize: Z) (left: Z) (right: Z) (maximumArea: Z)  (PreH1 : (((right - left ) * (Znth left l 0) ) <= maximumArea)) (PreH2 : ((Znth left l 0) < (Znth right l 0))) (PreH3 : (left < right)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (0 <= left)) (PreH8 : (left <= right)) (PreH9 : (right < heightSize)) (PreH10 : (0 <= maximumArea)) (PreH11 : (maximumArea <= 999990000)) (PreH12 : (LinearContainerTwoPointerInvariant l left right maximumArea )) (PreH13 : ((@Forall Z) (Z.le (0)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  TT && emp 
|--
  “ (0 <= ((right - left ) * (Znth left l 0) )) ”
  &&  “ (((right - left ) * (Znth left l 0) ) = (LinearContainerArea (l) (left) (right))) ”
  &&  “ ((Znth left l 0) <= 10000) ”
  &&  “ (0 <= (Znth left l 0)) ”
  &&  “ ((Znth left l 0) = (LinearContainerHeight (l) (left) (right))) ”
  &&  emp
).

Definition maxAreaLinear_entail_wit_2_3_split_goal_1 :=
forall (l: (@list Z)) (heightSize: Z) (left: Z) (right: Z) (maximumArea: Z)  (PreH1 : (((right - left ) * (Znth left l 0) ) <= maximumArea)) (PreH2 : ((Znth left l 0) < (Znth right l 0))) (PreH3 : (left < right)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (0 <= left)) (PreH8 : (left <= right)) (PreH9 : (right < heightSize)) (PreH10 : (0 <= maximumArea)) (PreH11 : (maximumArea <= 999990000)) (PreH12 : (LinearContainerTwoPointerInvariant l left right maximumArea )) (PreH13 : ((@Forall Z) (Z.le (0)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  (0 <= ((right - left ) * (Znth left l 0) ))
.

Definition maxAreaLinear_entail_wit_2_3_split_goal_2 :=
forall (l: (@list Z)) (heightSize: Z) (left: Z) (right: Z) (maximumArea: Z)  (PreH1 : (((right - left ) * (Znth left l 0) ) <= maximumArea)) (PreH2 : ((Znth left l 0) < (Znth right l 0))) (PreH3 : (left < right)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (0 <= left)) (PreH8 : (left <= right)) (PreH9 : (right < heightSize)) (PreH10 : (0 <= maximumArea)) (PreH11 : (maximumArea <= 999990000)) (PreH12 : (LinearContainerTwoPointerInvariant l left right maximumArea )) (PreH13 : ((@Forall Z) (Z.le (0)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  (((right - left ) * (Znth left l 0) ) = (LinearContainerArea (l) (left) (right)))
.

Definition maxAreaLinear_entail_wit_2_3_split_goal_3 :=
forall (l: (@list Z)) (heightSize: Z) (left: Z) (right: Z) (maximumArea: Z)  (PreH1 : (((right - left ) * (Znth left l 0) ) <= maximumArea)) (PreH2 : ((Znth left l 0) < (Znth right l 0))) (PreH3 : (left < right)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (0 <= left)) (PreH8 : (left <= right)) (PreH9 : (right < heightSize)) (PreH10 : (0 <= maximumArea)) (PreH11 : (maximumArea <= 999990000)) (PreH12 : (LinearContainerTwoPointerInvariant l left right maximumArea )) (PreH13 : ((@Forall Z) (Z.le (0)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  ((Znth left l 0) <= 10000)
.

Definition maxAreaLinear_entail_wit_2_3_split_goal_4 :=
forall (l: (@list Z)) (heightSize: Z) (left: Z) (right: Z) (maximumArea: Z)  (PreH1 : (((right - left ) * (Znth left l 0) ) <= maximumArea)) (PreH2 : ((Znth left l 0) < (Znth right l 0))) (PreH3 : (left < right)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (0 <= left)) (PreH8 : (left <= right)) (PreH9 : (right < heightSize)) (PreH10 : (0 <= maximumArea)) (PreH11 : (maximumArea <= 999990000)) (PreH12 : (LinearContainerTwoPointerInvariant l left right maximumArea )) (PreH13 : ((@Forall Z) (Z.le (0)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  (0 <= (Znth left l 0))
.

Definition maxAreaLinear_entail_wit_2_3_split_goal_5 :=
forall (l: (@list Z)) (heightSize: Z) (left: Z) (right: Z) (maximumArea: Z)  (PreH1 : (((right - left ) * (Znth left l 0) ) <= maximumArea)) (PreH2 : ((Znth left l 0) < (Znth right l 0))) (PreH3 : (left < right)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (0 <= left)) (PreH8 : (left <= right)) (PreH9 : (right < heightSize)) (PreH10 : (0 <= maximumArea)) (PreH11 : (maximumArea <= 999990000)) (PreH12 : (LinearContainerTwoPointerInvariant l left right maximumArea )) (PreH13 : ((@Forall Z) (Z.le (0)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  ((Znth left l 0) = (LinearContainerHeight (l) (left) (right)))
.

Definition maxAreaLinear_entail_wit_2_4 :=
(
forall (l: (@list Z)) (height: Z) (heightSize: Z) (left: Z) (right: Z) (maximumArea: Z)  (PreH1 : (((right - left ) * (Znth right l 0) ) <= maximumArea)) (PreH2 : ((Znth left l 0) >= (Znth right l 0))) (PreH3 : (left < right)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (0 <= left)) (PreH8 : (left <= right)) (PreH9 : (right < heightSize)) (PreH10 : (0 <= maximumArea)) (PreH11 : (maximumArea <= 999990000)) (PreH12 : (LinearContainerTwoPointerInvariant l left right maximumArea )) (PreH13 : ((@Forall Z) (Z.le (0)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full height heightSize l )
|--
  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (0 <= left) ”
  &&  “ (left < right) ”
  &&  “ (right < heightSize) ”
  &&  “ ((right - left ) = (right - left )) ”
  &&  “ (1 <= (right - left )) ”
  &&  “ ((right - left ) <= 99999) ”
  &&  “ ((Znth right l 0) = (LinearContainerHeight (l) (left) (right))) ”
  &&  “ (0 <= (Znth right l 0)) ”
  &&  “ ((Znth right l 0) <= 10000) ”
  &&  “ (((right - left ) * (Znth right l 0) ) = (LinearContainerArea (l) (left) (right))) ”
  &&  “ (0 <= ((right - left ) * (Znth right l 0) )) ”
  &&  “ (((right - left ) * (Znth right l 0) ) <= maximumArea) ”
  &&  “ (0 <= maximumArea) ”
  &&  “ (maximumArea <= 999990000) ”
  &&  “ (LinearContainerTwoPointerInvariant l left right maximumArea ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full height heightSize l )
) \/
(
forall (l: (@list Z)) (heightSize: Z) (left: Z) (right: Z) (maximumArea: Z)  (PreH1 : (((right - left ) * (Znth right l 0) ) <= maximumArea)) (PreH2 : ((Znth left l 0) >= (Znth right l 0))) (PreH3 : (left < right)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (0 <= left)) (PreH8 : (left <= right)) (PreH9 : (right < heightSize)) (PreH10 : (0 <= maximumArea)) (PreH11 : (maximumArea <= 999990000)) (PreH12 : (LinearContainerTwoPointerInvariant l left right maximumArea )) (PreH13 : ((@Forall Z) (Z.le (0)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  TT && emp 
|--
  “ (0 <= ((right - left ) * (Znth right l 0) )) ”
  &&  “ (((right - left ) * (Znth right l 0) ) = (LinearContainerArea (l) (left) (right))) ”
  &&  “ ((Znth right l 0) <= 10000) ”
  &&  “ (0 <= (Znth right l 0)) ”
  &&  “ ((Znth right l 0) = (LinearContainerHeight (l) (left) (right))) ”
  &&  emp
).

Definition maxAreaLinear_entail_wit_2_4_split_goal_1 :=
forall (l: (@list Z)) (heightSize: Z) (left: Z) (right: Z) (maximumArea: Z)  (PreH1 : (((right - left ) * (Znth right l 0) ) <= maximumArea)) (PreH2 : ((Znth left l 0) >= (Znth right l 0))) (PreH3 : (left < right)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (0 <= left)) (PreH8 : (left <= right)) (PreH9 : (right < heightSize)) (PreH10 : (0 <= maximumArea)) (PreH11 : (maximumArea <= 999990000)) (PreH12 : (LinearContainerTwoPointerInvariant l left right maximumArea )) (PreH13 : ((@Forall Z) (Z.le (0)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  (0 <= ((right - left ) * (Znth right l 0) ))
.

Definition maxAreaLinear_entail_wit_2_4_split_goal_2 :=
forall (l: (@list Z)) (heightSize: Z) (left: Z) (right: Z) (maximumArea: Z)  (PreH1 : (((right - left ) * (Znth right l 0) ) <= maximumArea)) (PreH2 : ((Znth left l 0) >= (Znth right l 0))) (PreH3 : (left < right)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (0 <= left)) (PreH8 : (left <= right)) (PreH9 : (right < heightSize)) (PreH10 : (0 <= maximumArea)) (PreH11 : (maximumArea <= 999990000)) (PreH12 : (LinearContainerTwoPointerInvariant l left right maximumArea )) (PreH13 : ((@Forall Z) (Z.le (0)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  (((right - left ) * (Znth right l 0) ) = (LinearContainerArea (l) (left) (right)))
.

Definition maxAreaLinear_entail_wit_2_4_split_goal_3 :=
forall (l: (@list Z)) (heightSize: Z) (left: Z) (right: Z) (maximumArea: Z)  (PreH1 : (((right - left ) * (Znth right l 0) ) <= maximumArea)) (PreH2 : ((Znth left l 0) >= (Znth right l 0))) (PreH3 : (left < right)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (0 <= left)) (PreH8 : (left <= right)) (PreH9 : (right < heightSize)) (PreH10 : (0 <= maximumArea)) (PreH11 : (maximumArea <= 999990000)) (PreH12 : (LinearContainerTwoPointerInvariant l left right maximumArea )) (PreH13 : ((@Forall Z) (Z.le (0)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  ((Znth right l 0) <= 10000)
.

Definition maxAreaLinear_entail_wit_2_4_split_goal_4 :=
forall (l: (@list Z)) (heightSize: Z) (left: Z) (right: Z) (maximumArea: Z)  (PreH1 : (((right - left ) * (Znth right l 0) ) <= maximumArea)) (PreH2 : ((Znth left l 0) >= (Znth right l 0))) (PreH3 : (left < right)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (0 <= left)) (PreH8 : (left <= right)) (PreH9 : (right < heightSize)) (PreH10 : (0 <= maximumArea)) (PreH11 : (maximumArea <= 999990000)) (PreH12 : (LinearContainerTwoPointerInvariant l left right maximumArea )) (PreH13 : ((@Forall Z) (Z.le (0)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  (0 <= (Znth right l 0))
.

Definition maxAreaLinear_entail_wit_2_4_split_goal_5 :=
forall (l: (@list Z)) (heightSize: Z) (left: Z) (right: Z) (maximumArea: Z)  (PreH1 : (((right - left ) * (Znth right l 0) ) <= maximumArea)) (PreH2 : ((Znth left l 0) >= (Znth right l 0))) (PreH3 : (left < right)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (0 <= left)) (PreH8 : (left <= right)) (PreH9 : (right < heightSize)) (PreH10 : (0 <= maximumArea)) (PreH11 : (maximumArea <= 999990000)) (PreH12 : (LinearContainerTwoPointerInvariant l left right maximumArea )) (PreH13 : ((@Forall Z) (Z.le (0)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  ((Znth right l 0) = (LinearContainerHeight (l) (left) (right)))
.

Definition maxAreaLinear_entail_wit_3_1 :=
(
forall (l: (@list Z)) (height: Z) (heightSize: Z) (left: Z) (right: Z) (width: Z) (shorterHeight: Z) (area: Z) (maximumArea: Z)  (PreH1 : ((Znth left l 0) < (Znth right l 0))) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = heightSize)) (PreH5 : (0 <= left)) (PreH6 : (left < right)) (PreH7 : (right < heightSize)) (PreH8 : (width = (right - left ))) (PreH9 : (1 <= width)) (PreH10 : (width <= 99999)) (PreH11 : (shorterHeight = (LinearContainerHeight (l) (left) (right)))) (PreH12 : (0 <= shorterHeight)) (PreH13 : (shorterHeight <= 10000)) (PreH14 : (area = (LinearContainerArea (l) (left) (right)))) (PreH15 : (0 <= area)) (PreH16 : (area <= maximumArea)) (PreH17 : (0 <= maximumArea)) (PreH18 : (maximumArea <= 999990000)) (PreH19 : (LinearContainerTwoPointerInvariant l left right maximumArea )) (PreH20 : ((@Forall Z) (Z.le (0)) l )) (PreH21 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full height heightSize l )
|--
  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (0 <= (left + 1 )) ”
  &&  “ ((left + 1 ) <= right) ”
  &&  “ (right < heightSize) ”
  &&  “ (0 <= maximumArea) ”
  &&  “ (maximumArea <= 999990000) ”
  &&  “ (LinearContainerTwoPointerInvariant l (left + 1 ) right maximumArea ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full height heightSize l )
) \/
(
forall (l: (@list Z)) (heightSize: Z) (left: Z) (right: Z) (width: Z) (shorterHeight: Z) (area: Z) (maximumArea: Z)  (PreH1 : ((Znth left l 0) < (Znth right l 0))) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = heightSize)) (PreH5 : (0 <= left)) (PreH6 : (left < right)) (PreH7 : (right < heightSize)) (PreH8 : (width = (right - left ))) (PreH9 : (1 <= width)) (PreH10 : (width <= 99999)) (PreH11 : (shorterHeight = (LinearContainerHeight (l) (left) (right)))) (PreH12 : (0 <= shorterHeight)) (PreH13 : (shorterHeight <= 10000)) (PreH14 : (area = (LinearContainerArea (l) (left) (right)))) (PreH15 : (0 <= area)) (PreH16 : (area <= maximumArea)) (PreH17 : (0 <= maximumArea)) (PreH18 : (maximumArea <= 999990000)) (PreH19 : (LinearContainerTwoPointerInvariant l left right maximumArea )) (PreH20 : ((@Forall Z) (Z.le (0)) l )) (PreH21 : ((@Forall Z) (Z.ge (10000)) l )),
  TT && emp 
|--
  “ (LinearContainerTwoPointerInvariant l (left + 1 ) right maximumArea ) ”
  &&  emp
).

Definition maxAreaLinear_entail_wit_3_1_split_goal_1 :=
forall (l: (@list Z)) (heightSize: Z) (left: Z) (right: Z) (width: Z) (shorterHeight: Z) (area: Z) (maximumArea: Z)  (PreH1 : ((Znth left l 0) < (Znth right l 0))) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = heightSize)) (PreH5 : (0 <= left)) (PreH6 : (left < right)) (PreH7 : (right < heightSize)) (PreH8 : (width = (right - left ))) (PreH9 : (1 <= width)) (PreH10 : (width <= 99999)) (PreH11 : (shorterHeight = (LinearContainerHeight (l) (left) (right)))) (PreH12 : (0 <= shorterHeight)) (PreH13 : (shorterHeight <= 10000)) (PreH14 : (area = (LinearContainerArea (l) (left) (right)))) (PreH15 : (0 <= area)) (PreH16 : (area <= maximumArea)) (PreH17 : (0 <= maximumArea)) (PreH18 : (maximumArea <= 999990000)) (PreH19 : (LinearContainerTwoPointerInvariant l left right maximumArea )) (PreH20 : ((@Forall Z) (Z.le (0)) l )) (PreH21 : ((@Forall Z) (Z.ge (10000)) l )),
  (LinearContainerTwoPointerInvariant l (left + 1 ) right maximumArea )
.

Definition maxAreaLinear_entail_wit_3_2 :=
(
forall (l: (@list Z)) (height: Z) (heightSize: Z) (left: Z) (right: Z) (width: Z) (shorterHeight: Z) (area: Z) (maximumArea: Z)  (PreH1 : ((Znth left l 0) >= (Znth right l 0))) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = heightSize)) (PreH5 : (0 <= left)) (PreH6 : (left < right)) (PreH7 : (right < heightSize)) (PreH8 : (width = (right - left ))) (PreH9 : (1 <= width)) (PreH10 : (width <= 99999)) (PreH11 : (shorterHeight = (LinearContainerHeight (l) (left) (right)))) (PreH12 : (0 <= shorterHeight)) (PreH13 : (shorterHeight <= 10000)) (PreH14 : (area = (LinearContainerArea (l) (left) (right)))) (PreH15 : (0 <= area)) (PreH16 : (area <= maximumArea)) (PreH17 : (0 <= maximumArea)) (PreH18 : (maximumArea <= 999990000)) (PreH19 : (LinearContainerTwoPointerInvariant l left right maximumArea )) (PreH20 : ((@Forall Z) (Z.le (0)) l )) (PreH21 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full height heightSize l )
|--
  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= (right - 1 )) ”
  &&  “ ((right - 1 ) < heightSize) ”
  &&  “ (0 <= maximumArea) ”
  &&  “ (maximumArea <= 999990000) ”
  &&  “ (LinearContainerTwoPointerInvariant l left (right - 1 ) maximumArea ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full height heightSize l )
) \/
(
forall (l: (@list Z)) (heightSize: Z) (left: Z) (right: Z) (width: Z) (shorterHeight: Z) (area: Z) (maximumArea: Z)  (PreH1 : ((Znth left l 0) >= (Znth right l 0))) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = heightSize)) (PreH5 : (0 <= left)) (PreH6 : (left < right)) (PreH7 : (right < heightSize)) (PreH8 : (width = (right - left ))) (PreH9 : (1 <= width)) (PreH10 : (width <= 99999)) (PreH11 : (shorterHeight = (LinearContainerHeight (l) (left) (right)))) (PreH12 : (0 <= shorterHeight)) (PreH13 : (shorterHeight <= 10000)) (PreH14 : (area = (LinearContainerArea (l) (left) (right)))) (PreH15 : (0 <= area)) (PreH16 : (area <= maximumArea)) (PreH17 : (0 <= maximumArea)) (PreH18 : (maximumArea <= 999990000)) (PreH19 : (LinearContainerTwoPointerInvariant l left right maximumArea )) (PreH20 : ((@Forall Z) (Z.le (0)) l )) (PreH21 : ((@Forall Z) (Z.ge (10000)) l )),
  TT && emp 
|--
  “ (LinearContainerTwoPointerInvariant l left (right - 1 ) maximumArea ) ”
  &&  emp
).

Definition maxAreaLinear_entail_wit_3_2_split_goal_1 :=
forall (l: (@list Z)) (heightSize: Z) (left: Z) (right: Z) (width: Z) (shorterHeight: Z) (area: Z) (maximumArea: Z)  (PreH1 : ((Znth left l 0) >= (Znth right l 0))) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = heightSize)) (PreH5 : (0 <= left)) (PreH6 : (left < right)) (PreH7 : (right < heightSize)) (PreH8 : (width = (right - left ))) (PreH9 : (1 <= width)) (PreH10 : (width <= 99999)) (PreH11 : (shorterHeight = (LinearContainerHeight (l) (left) (right)))) (PreH12 : (0 <= shorterHeight)) (PreH13 : (shorterHeight <= 10000)) (PreH14 : (area = (LinearContainerArea (l) (left) (right)))) (PreH15 : (0 <= area)) (PreH16 : (area <= maximumArea)) (PreH17 : (0 <= maximumArea)) (PreH18 : (maximumArea <= 999990000)) (PreH19 : (LinearContainerTwoPointerInvariant l left right maximumArea )) (PreH20 : ((@Forall Z) (Z.le (0)) l )) (PreH21 : ((@Forall Z) (Z.ge (10000)) l )),
  (LinearContainerTwoPointerInvariant l left (right - 1 ) maximumArea )
.

Definition maxAreaLinear_return_wit_1 :=
(
forall (l: (@list Z)) (height: Z) (heightSize: Z) (left: Z) (right: Z) (maximumArea: Z)  (PreH1 : (left >= right)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = heightSize)) (PreH5 : (0 <= left)) (PreH6 : (left <= right)) (PreH7 : (right < heightSize)) (PreH8 : (0 <= maximumArea)) (PreH9 : (maximumArea <= 999990000)) (PreH10 : (LinearContainerTwoPointerInvariant l left right maximumArea )) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full height heightSize l )
|--
  “ (MaximumContainerArea l maximumArea ) ”
  &&  (IntArray.full height heightSize l )
) \/
(
forall (l: (@list Z)) (heightSize: Z) (left: Z) (right: Z) (maximumArea: Z)  (PreH1 : (left >= right)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = heightSize)) (PreH5 : (0 <= left)) (PreH6 : (left <= right)) (PreH7 : (right < heightSize)) (PreH8 : (0 <= maximumArea)) (PreH9 : (maximumArea <= 999990000)) (PreH10 : (LinearContainerTwoPointerInvariant l left right maximumArea )) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.ge (10000)) l )),
  TT && emp 
|--
  “ (MaximumContainerArea l maximumArea ) ”
  &&  emp
).

Definition maxAreaLinear_return_wit_1_split_goal_1 :=
forall (l: (@list Z)) (heightSize: Z) (left: Z) (right: Z) (maximumArea: Z)  (PreH1 : (left >= right)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = heightSize)) (PreH5 : (0 <= left)) (PreH6 : (left <= right)) (PreH7 : (right < heightSize)) (PreH8 : (0 <= maximumArea)) (PreH9 : (maximumArea <= 999990000)) (PreH10 : (LinearContainerTwoPointerInvariant l left right maximumArea )) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.ge (10000)) l )),
  (MaximumContainerArea l maximumArea )
.

Definition maxAreaLinear_partial_solve_wit_1 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (left: Z) (right: Z) (maximumArea: Z)  (PreH1 : (left < right)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = heightSize)) (PreH5 : (0 <= left)) (PreH6 : (left <= right)) (PreH7 : (right < heightSize)) (PreH8 : (0 <= maximumArea)) (PreH9 : (maximumArea <= 999990000)) (PreH10 : (LinearContainerTwoPointerInvariant l left right maximumArea )) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full height heightSize l )
|--
  “ (left < right) ”
  &&  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= right) ”
  &&  “ (right < heightSize) ”
  &&  “ (0 <= maximumArea) ”
  &&  “ (maximumArea <= 999990000) ”
  &&  “ (LinearContainerTwoPointerInvariant l left right maximumArea ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (((height + (left * sizeof(INT)))) # Int  |-> (Znth left l 0))
  **  (IntArray.missing_i height left 0 heightSize l )
.

Definition maxAreaLinear_partial_solve_wit_2 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (left: Z) (right: Z) (maximumArea: Z)  (PreH1 : (left < right)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = heightSize)) (PreH5 : (0 <= left)) (PreH6 : (left <= right)) (PreH7 : (right < heightSize)) (PreH8 : (0 <= maximumArea)) (PreH9 : (maximumArea <= 999990000)) (PreH10 : (LinearContainerTwoPointerInvariant l left right maximumArea )) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full height heightSize l )
|--
  “ (left < right) ”
  &&  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= right) ”
  &&  “ (right < heightSize) ”
  &&  “ (0 <= maximumArea) ”
  &&  “ (maximumArea <= 999990000) ”
  &&  “ (LinearContainerTwoPointerInvariant l left right maximumArea ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (((height + (right * sizeof(INT)))) # Int  |-> (Znth right l 0))
  **  (IntArray.missing_i height right 0 heightSize l )
.

Definition maxAreaLinear_partial_solve_wit_3 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (left: Z) (right: Z) (maximumArea: Z)  (PreH1 : ((Znth left l 0) < (Znth right l 0))) (PreH2 : (left < right)) (PreH3 : (2 <= heightSize)) (PreH4 : (heightSize <= 100000)) (PreH5 : (((@Zlength Z) (l)) = heightSize)) (PreH6 : (0 <= left)) (PreH7 : (left <= right)) (PreH8 : (right < heightSize)) (PreH9 : (0 <= maximumArea)) (PreH10 : (maximumArea <= 999990000)) (PreH11 : (LinearContainerTwoPointerInvariant l left right maximumArea )) (PreH12 : ((@Forall Z) (Z.le (0)) l )) (PreH13 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full height heightSize l )
|--
  “ ((Znth left l 0) < (Znth right l 0)) ”
  &&  “ (left < right) ”
  &&  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= right) ”
  &&  “ (right < heightSize) ”
  &&  “ (0 <= maximumArea) ”
  &&  “ (maximumArea <= 999990000) ”
  &&  “ (LinearContainerTwoPointerInvariant l left right maximumArea ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (((height + (left * sizeof(INT)))) # Int  |-> (Znth left l 0))
  **  (IntArray.missing_i height left 0 heightSize l )
.

Definition maxAreaLinear_partial_solve_wit_4 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (left: Z) (right: Z) (maximumArea: Z)  (PreH1 : ((Znth left l 0) >= (Znth right l 0))) (PreH2 : (left < right)) (PreH3 : (2 <= heightSize)) (PreH4 : (heightSize <= 100000)) (PreH5 : (((@Zlength Z) (l)) = heightSize)) (PreH6 : (0 <= left)) (PreH7 : (left <= right)) (PreH8 : (right < heightSize)) (PreH9 : (0 <= maximumArea)) (PreH10 : (maximumArea <= 999990000)) (PreH11 : (LinearContainerTwoPointerInvariant l left right maximumArea )) (PreH12 : ((@Forall Z) (Z.le (0)) l )) (PreH13 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full height heightSize l )
|--
  “ ((Znth left l 0) >= (Znth right l 0)) ”
  &&  “ (left < right) ”
  &&  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= right) ”
  &&  “ (right < heightSize) ”
  &&  “ (0 <= maximumArea) ”
  &&  “ (maximumArea <= 999990000) ”
  &&  “ (LinearContainerTwoPointerInvariant l left right maximumArea ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (((height + (right * sizeof(INT)))) # Int  |-> (Znth right l 0))
  **  (IntArray.missing_i height right 0 heightSize l )
.

Definition maxAreaLinear_partial_solve_wit_5 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (left: Z) (right: Z) (width: Z) (shorterHeight: Z) (area: Z) (maximumArea: Z)  (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Z) (l)) = heightSize)) (PreH4 : (0 <= left)) (PreH5 : (left < right)) (PreH6 : (right < heightSize)) (PreH7 : (width = (right - left ))) (PreH8 : (1 <= width)) (PreH9 : (width <= 99999)) (PreH10 : (shorterHeight = (LinearContainerHeight (l) (left) (right)))) (PreH11 : (0 <= shorterHeight)) (PreH12 : (shorterHeight <= 10000)) (PreH13 : (area = (LinearContainerArea (l) (left) (right)))) (PreH14 : (0 <= area)) (PreH15 : (area <= maximumArea)) (PreH16 : (0 <= maximumArea)) (PreH17 : (maximumArea <= 999990000)) (PreH18 : (LinearContainerTwoPointerInvariant l left right maximumArea )) (PreH19 : ((@Forall Z) (Z.le (0)) l )) (PreH20 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full height heightSize l )
|--
  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (0 <= left) ”
  &&  “ (left < right) ”
  &&  “ (right < heightSize) ”
  &&  “ (width = (right - left )) ”
  &&  “ (1 <= width) ”
  &&  “ (width <= 99999) ”
  &&  “ (shorterHeight = (LinearContainerHeight (l) (left) (right))) ”
  &&  “ (0 <= shorterHeight) ”
  &&  “ (shorterHeight <= 10000) ”
  &&  “ (area = (LinearContainerArea (l) (left) (right))) ”
  &&  “ (0 <= area) ”
  &&  “ (area <= maximumArea) ”
  &&  “ (0 <= maximumArea) ”
  &&  “ (maximumArea <= 999990000) ”
  &&  “ (LinearContainerTwoPointerInvariant l left right maximumArea ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (((height + (left * sizeof(INT)))) # Int  |-> (Znth left l 0))
  **  (IntArray.missing_i height left 0 heightSize l )
.

Definition maxAreaLinear_partial_solve_wit_6 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (left: Z) (right: Z) (width: Z) (shorterHeight: Z) (area: Z) (maximumArea: Z)  (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Z) (l)) = heightSize)) (PreH4 : (0 <= left)) (PreH5 : (left < right)) (PreH6 : (right < heightSize)) (PreH7 : (width = (right - left ))) (PreH8 : (1 <= width)) (PreH9 : (width <= 99999)) (PreH10 : (shorterHeight = (LinearContainerHeight (l) (left) (right)))) (PreH11 : (0 <= shorterHeight)) (PreH12 : (shorterHeight <= 10000)) (PreH13 : (area = (LinearContainerArea (l) (left) (right)))) (PreH14 : (0 <= area)) (PreH15 : (area <= maximumArea)) (PreH16 : (0 <= maximumArea)) (PreH17 : (maximumArea <= 999990000)) (PreH18 : (LinearContainerTwoPointerInvariant l left right maximumArea )) (PreH19 : ((@Forall Z) (Z.le (0)) l )) (PreH20 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full height heightSize l )
|--
  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (0 <= left) ”
  &&  “ (left < right) ”
  &&  “ (right < heightSize) ”
  &&  “ (width = (right - left )) ”
  &&  “ (1 <= width) ”
  &&  “ (width <= 99999) ”
  &&  “ (shorterHeight = (LinearContainerHeight (l) (left) (right))) ”
  &&  “ (0 <= shorterHeight) ”
  &&  “ (shorterHeight <= 10000) ”
  &&  “ (area = (LinearContainerArea (l) (left) (right))) ”
  &&  “ (0 <= area) ”
  &&  “ (area <= maximumArea) ”
  &&  “ (0 <= maximumArea) ”
  &&  “ (maximumArea <= 999990000) ”
  &&  “ (LinearContainerTwoPointerInvariant l left right maximumArea ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (((height + (right * sizeof(INT)))) # Int  |-> (Znth right l 0))
  **  (IntArray.missing_i height right 0 heightSize l )
.

Module Type VC_Correct.


Axiom proof_of_maxAreaLinear_safety_wit_1 : maxAreaLinear_safety_wit_1.
Axiom proof_of_maxAreaLinear_safety_wit_2 : maxAreaLinear_safety_wit_2.
Axiom proof_of_maxAreaLinear_safety_wit_3 : maxAreaLinear_safety_wit_3.
Axiom proof_of_maxAreaLinear_safety_wit_4 : maxAreaLinear_safety_wit_4.
Axiom proof_of_maxAreaLinear_safety_wit_5 : maxAreaLinear_safety_wit_5.
Axiom proof_of_maxAreaLinear_safety_wit_6 : maxAreaLinear_safety_wit_6.
Axiom proof_of_maxAreaLinear_safety_wit_7 : maxAreaLinear_safety_wit_7.
Axiom proof_of_maxAreaLinear_safety_wit_8 : maxAreaLinear_safety_wit_8.
Axiom proof_of_maxAreaLinear_safety_wit_9 : maxAreaLinear_safety_wit_9.
Axiom proof_of_maxAreaLinear_safety_wit_10 : maxAreaLinear_safety_wit_10.
Axiom proof_of_maxAreaLinear_safety_wit_11 : maxAreaLinear_safety_wit_11.
Axiom proof_of_maxAreaLinear_safety_wit_12 : maxAreaLinear_safety_wit_12.
Axiom proof_of_maxAreaLinear_safety_wit_13 : maxAreaLinear_safety_wit_13.
Axiom proof_of_maxAreaLinear_safety_wit_14 : maxAreaLinear_safety_wit_14.
Axiom proof_of_maxAreaLinear_safety_wit_15 : maxAreaLinear_safety_wit_15.
Axiom proof_of_maxAreaLinear_entail_wit_1 : maxAreaLinear_entail_wit_1.
Axiom proof_of_maxAreaLinear_entail_wit_2_1 : maxAreaLinear_entail_wit_2_1.
Axiom proof_of_maxAreaLinear_entail_wit_2_2 : maxAreaLinear_entail_wit_2_2.
Axiom proof_of_maxAreaLinear_entail_wit_2_3 : maxAreaLinear_entail_wit_2_3.
Axiom proof_of_maxAreaLinear_entail_wit_2_4 : maxAreaLinear_entail_wit_2_4.
Axiom proof_of_maxAreaLinear_entail_wit_3_1 : maxAreaLinear_entail_wit_3_1.
Axiom proof_of_maxAreaLinear_entail_wit_3_2 : maxAreaLinear_entail_wit_3_2.
Axiom proof_of_maxAreaLinear_return_wit_1 : maxAreaLinear_return_wit_1.
Axiom proof_of_maxAreaLinear_partial_solve_wit_1 : maxAreaLinear_partial_solve_wit_1.
Axiom proof_of_maxAreaLinear_partial_solve_wit_2 : maxAreaLinear_partial_solve_wit_2.
Axiom proof_of_maxAreaLinear_partial_solve_wit_3 : maxAreaLinear_partial_solve_wit_3.
Axiom proof_of_maxAreaLinear_partial_solve_wit_4 : maxAreaLinear_partial_solve_wit_4.
Axiom proof_of_maxAreaLinear_partial_solve_wit_5 : maxAreaLinear_partial_solve_wit_5.
Axiom proof_of_maxAreaLinear_partial_solve_wit_6 : maxAreaLinear_partial_solve_wit_6.

End VC_Correct.
