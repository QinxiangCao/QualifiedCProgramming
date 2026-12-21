From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2004.P1090 Require Import P1090_c_program.
From SimpleC.EE.LLM_bench.NOIP.y2004.P1090 Require Import P1090_c_program_spec.
Import P1090_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2004.P1090.P1090_lib.
Local Open Scope sac_scope.

(*----- Function heap_push -----*)

Definition heap_push_safety_wit_1 :=
forall (before: (@list Z)) (end_: Z) (heap: Z) (size: Z) (weight: Z)  (PreH1 : (0 <= size)) (PreH2 : (size < 10000)) (PreH3 : (end_ = (size + 1 ))) (PreH4 : (FruitHeap before )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "weight" ) )) # Int  |-> weight)
  **  (IntArray.seg heap 1 end_ before )
  **  (IntArray.undef_seg heap end_ 10001 )
|--
  “ ((size + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (size + 1 )) ”
.

Definition heap_push_safety_wit_2 :=
forall (before: (@list Z)) (end_: Z) (heap: Z) (size: Z) (weight: Z)  (PreH1 : (0 <= size)) (PreH2 : (size < 10000)) (PreH3 : (end_ = (size + 1 ))) (PreH4 : (FruitHeap before )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "weight" ) )) # Int  |-> weight)
  **  (IntArray.seg heap 1 end_ before )
  **  (IntArray.undef_seg heap end_ 10001 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition heap_push_safety_wit_3 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (weight: Z) (i: Z)  (PreH1 : (0 <= size)) (PreH2 : (size < 10000)) (PreH3 : (i = (size + 1 ))) (PreH4 : (1 <= (i ÷ 2 ))) (PreH5 : ((i ÷ 2 ) <= size)) (PreH6 : (FruitHeap before )),
  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "weight" ) )) # Int  |-> weight)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg heap 1 (size + 1 ) before )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition heap_push_safety_wit_4 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (weight: Z) (i: Z)  (PreH1 : (0 <= size)) (PreH2 : (size < 10000)) (PreH3 : (i = (size + 1 ))) (PreH4 : (i = 1)) (PreH5 : (FruitHeap before )),
  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "weight" ) )) # Int  |-> weight)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg heap 1 (size + 1 ) before )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition heap_push_safety_wit_5 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (weight: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z)  (PreH1 : (0 <= size)) (PreH2 : (size < 10000)) (PreH3 : (1 <= i)) (PreH4 : (i <= size)) (PreH5 : (1 <= (i ÷ 2 ))) (PreH6 : ((i ÷ 2 ) <= size)) (PreH7 : (candidate = ((@replace_Znth Z) ((i - 1 )) (weight) (stored)))) (PreH8 : (FruitHeapUp candidate i )) (PreH9 : ((@Permutation Z) ((@cons Z) (weight) (before)) candidate )),
  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "weight" ) )) # Int  |-> weight)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg heap 1 (size + 2 ) stored )
  **  (IntArray.undef_seg heap (size + 2 ) 10001 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition heap_push_safety_wit_6 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (weight: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z)  (PreH1 : (0 <= size)) (PreH2 : (size < 10000)) (PreH3 : (1 <= i)) (PreH4 : (i <= size)) (PreH5 : (i = 1)) (PreH6 : (candidate = ((@replace_Znth Z) ((i - 1 )) (weight) (stored)))) (PreH7 : (FruitHeapUp candidate i )) (PreH8 : ((@Permutation Z) ((@cons Z) (weight) (before)) candidate )),
  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "weight" ) )) # Int  |-> weight)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg heap 1 (size + 2 ) stored )
  **  (IntArray.undef_seg heap (size + 2 ) 10001 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition heap_push_safety_wit_7 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (weight: Z) (i: Z)  (PreH1 : (i <= 1)) (PreH2 : (0 <= size)) (PreH3 : (size < 10000)) (PreH4 : (i = (size + 1 ))) (PreH5 : (1 <= (i ÷ 2 ))) (PreH6 : ((i ÷ 2 ) <= size)) (PreH7 : (FruitHeap before )),
  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "weight" ) )) # Int  |-> weight)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg heap 1 (size + 1 ) before )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  “ False ”
.

Definition heap_push_safety_wit_8 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (weight: Z) (i: Z)  (PreH1 : (i > 1)) (PreH2 : (0 <= size)) (PreH3 : (size < 10000)) (PreH4 : (i = (size + 1 ))) (PreH5 : (i = 1)) (PreH6 : (FruitHeap before )),
  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "weight" ) )) # Int  |-> weight)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg heap 1 (size + 1 ) before )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  “ False ”
.

Definition heap_push_safety_wit_9 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (weight: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z)  (PreH1 : (i > 1)) (PreH2 : (0 <= size)) (PreH3 : (size < 10000)) (PreH4 : (1 <= i)) (PreH5 : (i <= size)) (PreH6 : (i = 1)) (PreH7 : (candidate = ((@replace_Znth Z) ((i - 1 )) (weight) (stored)))) (PreH8 : (FruitHeapUp candidate i )) (PreH9 : ((@Permutation Z) ((@cons Z) (weight) (before)) candidate )),
  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "weight" ) )) # Int  |-> weight)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg heap 1 (size + 2 ) stored )
  **  (IntArray.undef_seg heap (size + 2 ) 10001 )
|--
  “ False ”
.

Definition heap_push_safety_wit_10 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (weight: Z) (i: Z)  (PreH1 : (i > 1)) (PreH2 : (0 <= size)) (PreH3 : (size < 10000)) (PreH4 : (i = (size + 1 ))) (PreH5 : (1 <= (i ÷ 2 ))) (PreH6 : ((i ÷ 2 ) <= size)) (PreH7 : (FruitHeap before )),
  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "weight" ) )) # Int  |-> weight)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg heap 1 (size + 1 ) before )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  “ ((i <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition heap_push_safety_wit_11 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (weight: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z)  (PreH1 : (i > 1)) (PreH2 : (0 <= size)) (PreH3 : (size < 10000)) (PreH4 : (1 <= i)) (PreH5 : (i <= size)) (PreH6 : (1 <= (i ÷ 2 ))) (PreH7 : ((i ÷ 2 ) <= size)) (PreH8 : (candidate = ((@replace_Znth Z) ((i - 1 )) (weight) (stored)))) (PreH9 : (FruitHeapUp candidate i )) (PreH10 : ((@Permutation Z) ((@cons Z) (weight) (before)) candidate )),
  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "weight" ) )) # Int  |-> weight)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg heap 1 (size + 2 ) stored )
  **  (IntArray.undef_seg heap (size + 2 ) 10001 )
|--
  “ ((i <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition heap_push_safety_wit_12 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (weight: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z)  (PreH1 : (i > 1)) (PreH2 : (0 <= size)) (PreH3 : (size < 10000)) (PreH4 : (1 <= i)) (PreH5 : (i <= size)) (PreH6 : (1 <= (i ÷ 2 ))) (PreH7 : ((i ÷ 2 ) <= size)) (PreH8 : (candidate = ((@replace_Znth Z) ((i - 1 )) (weight) (stored)))) (PreH9 : (FruitHeapUp candidate i )) (PreH10 : ((@Permutation Z) ((@cons Z) (weight) (before)) candidate )),
  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "weight" ) )) # Int  |-> weight)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg heap 1 (size + 2 ) stored )
  **  (IntArray.undef_seg heap (size + 2 ) 10001 )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition heap_push_safety_wit_13 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (weight: Z) (i: Z)  (PreH1 : (i > 1)) (PreH2 : (0 <= size)) (PreH3 : (size < 10000)) (PreH4 : (i = (size + 1 ))) (PreH5 : (1 <= (i ÷ 2 ))) (PreH6 : ((i ÷ 2 ) <= size)) (PreH7 : (FruitHeap before )),
  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "weight" ) )) # Int  |-> weight)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg heap 1 (size + 1 ) before )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition heap_push_safety_wit_14 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (weight: Z) (i: Z)  (PreH1 : ((Znth ((i ÷ 2 ) - 1 ) before 0) > weight)) (PreH2 : (i > 1)) (PreH3 : (0 <= size)) (PreH4 : (size < 10000)) (PreH5 : (i = (size + 1 ))) (PreH6 : (1 <= (i ÷ 2 ))) (PreH7 : ((i ÷ 2 ) <= size)) (PreH8 : (FruitHeap before )),
  (IntArray.seg heap 1 (size + 1 ) before )
  **  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "weight" ) )) # Int  |-> weight)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  “ ((i <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition heap_push_safety_wit_15 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (weight: Z) (i: Z)  (PreH1 : ((Znth ((i ÷ 2 ) - 1 ) before 0) > weight)) (PreH2 : (i > 1)) (PreH3 : (0 <= size)) (PreH4 : (size < 10000)) (PreH5 : (i = (size + 1 ))) (PreH6 : (1 <= (i ÷ 2 ))) (PreH7 : ((i ÷ 2 ) <= size)) (PreH8 : (FruitHeap before )),
  (IntArray.seg heap 1 (size + 1 ) before )
  **  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "weight" ) )) # Int  |-> weight)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition heap_push_safety_wit_16 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (weight: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z)  (PreH1 : ((Znth ((i ÷ 2 ) - 1 ) stored 0) > weight)) (PreH2 : (i > 1)) (PreH3 : (0 <= size)) (PreH4 : (size < 10000)) (PreH5 : (1 <= i)) (PreH6 : (i <= size)) (PreH7 : (1 <= (i ÷ 2 ))) (PreH8 : ((i ÷ 2 ) <= size)) (PreH9 : (candidate = ((@replace_Znth Z) ((i - 1 )) (weight) (stored)))) (PreH10 : (FruitHeapUp candidate i )) (PreH11 : ((@Permutation Z) ((@cons Z) (weight) (before)) candidate )),
  (IntArray.seg heap 1 (size + 2 ) stored )
  **  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "weight" ) )) # Int  |-> weight)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_seg heap (size + 2 ) 10001 )
|--
  “ ((i <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition heap_push_safety_wit_17 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (weight: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z)  (PreH1 : ((Znth ((i ÷ 2 ) - 1 ) stored 0) > weight)) (PreH2 : (i > 1)) (PreH3 : (0 <= size)) (PreH4 : (size < 10000)) (PreH5 : (1 <= i)) (PreH6 : (i <= size)) (PreH7 : (1 <= (i ÷ 2 ))) (PreH8 : ((i ÷ 2 ) <= size)) (PreH9 : (candidate = ((@replace_Znth Z) ((i - 1 )) (weight) (stored)))) (PreH10 : (FruitHeapUp candidate i )) (PreH11 : ((@Permutation Z) ((@cons Z) (weight) (before)) candidate )),
  (IntArray.seg heap 1 (size + 2 ) stored )
  **  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "weight" ) )) # Int  |-> weight)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_seg heap (size + 2 ) 10001 )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition heap_push_safety_wit_18 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (weight: Z) (i: Z)  (PreH1 : ((Znth ((i ÷ 2 ) - 1 ) before 0) > weight)) (PreH2 : (i > 1)) (PreH3 : (0 <= size)) (PreH4 : (size < 10000)) (PreH5 : (i = (size + 1 ))) (PreH6 : (1 <= (i ÷ 2 ))) (PreH7 : ((i ÷ 2 ) <= size)) (PreH8 : (FruitHeap before )),
  (IntArray.seg heap 1 ((size + 1 ) + 1 ) ((@app Z) (before) (((@cons Z) ((Znth ((i ÷ 2 ) - 1 ) before 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg heap ((size + 1 ) + 1 ) 10001 )
  **  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "weight" ) )) # Int  |-> weight)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition heap_push_safety_wit_19 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (weight: Z) (i: Z)  (PreH1 : ((Znth ((i ÷ 2 ) - 1 ) before 0) > weight)) (PreH2 : (i > 1)) (PreH3 : (0 <= size)) (PreH4 : (size < 10000)) (PreH5 : (i = (size + 1 ))) (PreH6 : (1 <= (i ÷ 2 ))) (PreH7 : ((i ÷ 2 ) <= size)) (PreH8 : (FruitHeap before )),
  (IntArray.seg heap 1 ((size + 1 ) + 1 ) ((@app Z) (before) (((@cons Z) ((Znth ((i ÷ 2 ) - 1 ) before 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg heap ((size + 1 ) + 1 ) 10001 )
  **  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "weight" ) )) # Int  |-> weight)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition heap_push_safety_wit_20 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (weight: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z)  (PreH1 : ((Znth ((i ÷ 2 ) - 1 ) stored 0) > weight)) (PreH2 : (i > 1)) (PreH3 : (0 <= size)) (PreH4 : (size < 10000)) (PreH5 : (1 <= i)) (PreH6 : (i <= size)) (PreH7 : (1 <= (i ÷ 2 ))) (PreH8 : ((i ÷ 2 ) <= size)) (PreH9 : (candidate = ((@replace_Znth Z) ((i - 1 )) (weight) (stored)))) (PreH10 : (FruitHeapUp candidate i )) (PreH11 : ((@Permutation Z) ((@cons Z) (weight) (before)) candidate )),
  (IntArray.seg heap 1 (size + 2 ) ((@replace_Znth Z) ((i - 1 )) ((Znth ((i ÷ 2 ) - 1 ) stored 0)) (stored)) )
  **  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "weight" ) )) # Int  |-> weight)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_seg heap (size + 2 ) 10001 )
|--
  “ ((i <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition heap_push_safety_wit_21 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (weight: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z)  (PreH1 : ((Znth ((i ÷ 2 ) - 1 ) stored 0) > weight)) (PreH2 : (i > 1)) (PreH3 : (0 <= size)) (PreH4 : (size < 10000)) (PreH5 : (1 <= i)) (PreH6 : (i <= size)) (PreH7 : (1 <= (i ÷ 2 ))) (PreH8 : ((i ÷ 2 ) <= size)) (PreH9 : (candidate = ((@replace_Znth Z) ((i - 1 )) (weight) (stored)))) (PreH10 : (FruitHeapUp candidate i )) (PreH11 : ((@Permutation Z) ((@cons Z) (weight) (before)) candidate )),
  (IntArray.seg heap 1 (size + 2 ) ((@replace_Znth Z) ((i - 1 )) ((Znth ((i ÷ 2 ) - 1 ) stored 0)) (stored)) )
  **  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "weight" ) )) # Int  |-> weight)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_seg heap (size + 2 ) 10001 )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition heap_push_entail_wit_1 :=
forall (before: (@list Z)) (end_: Z) (heap: Z) (size: Z)  (PreH1 : (0 <= size)) (PreH2 : (size < 10000)) (PreH3 : (end_ = (size + 1 ))) (PreH4 : (FruitHeap before )),
  (IntArray.seg heap 1 end_ before )
  **  (IntArray.undef_seg heap end_ 10001 )
|--
  (“ (0 <= size) ”
  &&  “ (size < 10000) ”
  &&  “ ((size + 1 ) = (size + 1 )) ”
  &&  “ (1 <= ((size + 1 ) ÷ 2 )) ”
  &&  “ (((size + 1 ) ÷ 2 ) <= size) ”
  &&  “ (FruitHeap before ) ”
  &&  (IntArray.seg heap 1 (size + 1 ) before )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 ))
  ||
  (“ (0 <= size) ”
  &&  “ (size < 10000) ”
  &&  “ ((size + 1 ) = (size + 1 )) ”
  &&  “ ((size + 1 ) = 1) ”
  &&  “ (FruitHeap before ) ”
  &&  (IntArray.seg heap 1 (size + 1 ) before )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 ))
.

Definition heap_push_entail_wit_2_1 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (weight: Z) (i: Z)  (PreH1 : ((Znth ((i ÷ 2 ) - 1 ) before 0) > weight)) (PreH2 : (i > 1)) (PreH3 : (0 <= size)) (PreH4 : (size < 10000)) (PreH5 : (i = (size + 1 ))) (PreH6 : (1 <= (i ÷ 2 ))) (PreH7 : ((i ÷ 2 ) <= size)) (PreH8 : (FruitHeap before )),
  (IntArray.seg heap 1 ((size + 1 ) + 1 ) ((@app Z) (before) (((@cons Z) ((Znth ((i ÷ 2 ) - 1 ) before 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg heap ((size + 1 ) + 1 ) 10001 )
|--
  (EX (stored: (@list Z))  (candidate: (@list Z)) ,
  “ (0 <= size) ”
  &&  “ (size < 10000) ”
  &&  “ (1 <= (i ÷ 2 )) ”
  &&  “ ((i ÷ 2 ) <= size) ”
  &&  “ (1 <= ((i ÷ 2 ) ÷ 2 )) ”
  &&  “ (((i ÷ 2 ) ÷ 2 ) <= size) ”
  &&  “ (candidate = ((@replace_Znth Z) (((i ÷ 2 ) - 1 )) (weight) (stored))) ”
  &&  “ (FruitHeapUp candidate (i ÷ 2 ) ) ”
  &&  “ ((@Permutation Z) ((@cons Z) (weight) (before)) candidate ) ”
  &&  (IntArray.seg heap 1 (size + 2 ) stored )
  **  (IntArray.undef_seg heap (size + 2 ) 10001 ))
  ||
  (EX (stored: (@list Z))  (candidate: (@list Z)) ,
  “ (0 <= size) ”
  &&  “ (size < 10000) ”
  &&  “ (1 <= (i ÷ 2 )) ”
  &&  “ ((i ÷ 2 ) <= size) ”
  &&  “ ((i ÷ 2 ) = 1) ”
  &&  “ (candidate = ((@replace_Znth Z) (((i ÷ 2 ) - 1 )) (weight) (stored))) ”
  &&  “ (FruitHeapUp candidate (i ÷ 2 ) ) ”
  &&  “ ((@Permutation Z) ((@cons Z) (weight) (before)) candidate ) ”
  &&  (IntArray.seg heap 1 (size + 2 ) stored )
  **  (IntArray.undef_seg heap (size + 2 ) 10001 ))
.

Definition heap_push_entail_wit_2_2 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (weight: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z)  (PreH1 : ((Znth ((i ÷ 2 ) - 1 ) stored 0) > weight)) (PreH2 : (i > 1)) (PreH3 : (0 <= size)) (PreH4 : (size < 10000)) (PreH5 : (1 <= i)) (PreH6 : (i <= size)) (PreH7 : (1 <= (i ÷ 2 ))) (PreH8 : ((i ÷ 2 ) <= size)) (PreH9 : (candidate = ((@replace_Znth Z) ((i - 1 )) (weight) (stored)))) (PreH10 : (FruitHeapUp candidate i )) (PreH11 : ((@Permutation Z) ((@cons Z) (weight) (before)) candidate )),
  (IntArray.seg heap 1 (size + 2 ) ((@replace_Znth Z) ((i - 1 )) ((Znth ((i ÷ 2 ) - 1 ) stored 0)) (stored)) )
  **  (IntArray.undef_seg heap (size + 2 ) 10001 )
|--
  (EX (stored_2: (@list Z))  (candidate_2: (@list Z)) ,
  “ (0 <= size) ”
  &&  “ (size < 10000) ”
  &&  “ (1 <= (i ÷ 2 )) ”
  &&  “ ((i ÷ 2 ) <= size) ”
  &&  “ (1 <= ((i ÷ 2 ) ÷ 2 )) ”
  &&  “ (((i ÷ 2 ) ÷ 2 ) <= size) ”
  &&  “ (candidate_2 = ((@replace_Znth Z) (((i ÷ 2 ) - 1 )) (weight) (stored_2))) ”
  &&  “ (FruitHeapUp candidate_2 (i ÷ 2 ) ) ”
  &&  “ ((@Permutation Z) ((@cons Z) (weight) (before)) candidate_2 ) ”
  &&  (IntArray.seg heap 1 (size + 2 ) stored_2 )
  **  (IntArray.undef_seg heap (size + 2 ) 10001 ))
  ||
  (EX (stored_2: (@list Z))  (candidate_2: (@list Z)) ,
  “ (0 <= size) ”
  &&  “ (size < 10000) ”
  &&  “ (1 <= (i ÷ 2 )) ”
  &&  “ ((i ÷ 2 ) <= size) ”
  &&  “ ((i ÷ 2 ) = 1) ”
  &&  “ (candidate_2 = ((@replace_Znth Z) (((i ÷ 2 ) - 1 )) (weight) (stored_2))) ”
  &&  “ (FruitHeapUp candidate_2 (i ÷ 2 ) ) ”
  &&  “ ((@Permutation Z) ((@cons Z) (weight) (before)) candidate_2 ) ”
  &&  (IntArray.seg heap 1 (size + 2 ) stored_2 )
  **  (IntArray.undef_seg heap (size + 2 ) 10001 ))
.

Definition heap_push_return_wit_1 :=
(
forall (before: (@list Z)) (heap: Z) (size: Z) (weight: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z)  (PreH1 : (i <= 1)) (PreH2 : (0 <= size)) (PreH3 : (size < 10000)) (PreH4 : (1 <= i)) (PreH5 : (i <= size)) (PreH6 : (i = 1)) (PreH7 : (candidate = ((@replace_Znth Z) ((i - 1 )) (weight) (stored)))) (PreH8 : (FruitHeapUp candidate i )) (PreH9 : ((@Permutation Z) ((@cons Z) (weight) (before)) candidate )),
  (IntArray.seg heap 1 (size + 2 ) ((@replace_Znth Z) ((i - 1 )) (weight) (stored)) )
  **  (IntArray.undef_seg heap (size + 2 ) 10001 )
|--
  EX (after: (@list Z)) ,
  “ (FruitHeap after ) ”
  &&  “ ((@Permutation Z) ((@cons Z) (weight) (before)) after ) ”
  &&  (IntArray.seg heap 1 (size + 2 ) after )
  **  (IntArray.undef_seg heap (size + 2 ) 10001 )
) \/
(
forall (before: (@list Z)) (size: Z) (weight: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z)  (PreH1 : (i <= 1)) (PreH2 : (0 <= size)) (PreH3 : (size < 10000)) (PreH4 : (1 <= i)) (PreH5 : (i <= size)) (PreH6 : (i = 1)) (PreH7 : (candidate = ((@replace_Znth Z) ((i - 1 )) (weight) (stored)))) (PreH8 : (FruitHeapUp candidate i )) (PreH9 : ((@Permutation Z) ((@cons Z) (weight) (before)) candidate )),
  TT && emp 
|--
  “ (FruitHeap ((@replace_Znth Z) ((1 - 1 )) (weight) (stored)) ) ”
  &&  emp
).

Definition heap_push_return_wit_1_split_goal_1 :=
forall (before: (@list Z)) (size: Z) (weight: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z)  (PreH1 : (i <= 1)) (PreH2 : (0 <= size)) (PreH3 : (size < 10000)) (PreH4 : (1 <= i)) (PreH5 : (i <= size)) (PreH6 : (i = 1)) (PreH7 : (candidate = ((@replace_Znth Z) ((i - 1 )) (weight) (stored)))) (PreH8 : (FruitHeapUp candidate i )) (PreH9 : ((@Permutation Z) ((@cons Z) (weight) (before)) candidate )),
  (FruitHeap ((@replace_Znth Z) ((1 - 1 )) (weight) (stored)) )
.

Definition heap_push_return_wit_2 :=
(
forall (before: (@list Z)) (heap: Z) (size: Z) (weight: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z)  (PreH1 : (i <= 1)) (PreH2 : (0 <= size)) (PreH3 : (size < 10000)) (PreH4 : (1 <= i)) (PreH5 : (i <= size)) (PreH6 : (1 <= (i ÷ 2 ))) (PreH7 : ((i ÷ 2 ) <= size)) (PreH8 : (candidate = ((@replace_Znth Z) ((i - 1 )) (weight) (stored)))) (PreH9 : (FruitHeapUp candidate i )) (PreH10 : ((@Permutation Z) ((@cons Z) (weight) (before)) candidate )),
  (IntArray.seg heap 1 (size + 2 ) ((@replace_Znth Z) ((i - 1 )) (weight) (stored)) )
  **  (IntArray.undef_seg heap (size + 2 ) 10001 )
|--
  EX (after: (@list Z)) ,
  “ (FruitHeap after ) ”
  &&  “ ((@Permutation Z) ((@cons Z) (weight) (before)) after ) ”
  &&  (IntArray.seg heap 1 (size + 2 ) after )
  **  (IntArray.undef_seg heap (size + 2 ) 10001 )
) \/
(
forall (before: (@list Z)) (size: Z) (weight: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z)  (PreH1 : (i <= 1)) (PreH2 : (0 <= size)) (PreH3 : (size < 10000)) (PreH4 : (1 <= i)) (PreH5 : (i <= size)) (PreH6 : (1 <= (i ÷ 2 ))) (PreH7 : ((i ÷ 2 ) <= size)) (PreH8 : (candidate = ((@replace_Znth Z) ((i - 1 )) (weight) (stored)))) (PreH9 : (FruitHeapUp candidate i )) (PreH10 : ((@Permutation Z) ((@cons Z) (weight) (before)) candidate )),
  TT && emp 
|--
  “ (FruitHeap candidate ) ”
  &&  emp
).

Definition heap_push_return_wit_2_split_goal_1 :=
forall (before: (@list Z)) (size: Z) (weight: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z)  (PreH1 : (i <= 1)) (PreH2 : (0 <= size)) (PreH3 : (size < 10000)) (PreH4 : (1 <= i)) (PreH5 : (i <= size)) (PreH6 : (1 <= (i ÷ 2 ))) (PreH7 : ((i ÷ 2 ) <= size)) (PreH8 : (candidate = ((@replace_Znth Z) ((i - 1 )) (weight) (stored)))) (PreH9 : (FruitHeapUp candidate i )) (PreH10 : ((@Permutation Z) ((@cons Z) (weight) (before)) candidate )),
  (FruitHeap candidate )
.

Definition heap_push_return_wit_3 :=
(
forall (before: (@list Z)) (heap: Z) (size: Z) (weight: Z) (i: Z)  (PreH1 : (i <= 1)) (PreH2 : (0 <= size)) (PreH3 : (size < 10000)) (PreH4 : (i = (size + 1 ))) (PreH5 : (i = 1)) (PreH6 : (FruitHeap before )),
  (IntArray.seg heap 1 ((size + 1 ) + 1 ) ((@app Z) (before) (((@cons Z) (weight) ((@nil Z))))) )
  **  (IntArray.undef_seg heap ((size + 1 ) + 1 ) 10001 )
|--
  EX (after: (@list Z)) ,
  “ (FruitHeap after ) ”
  &&  “ ((@Permutation Z) ((@cons Z) (weight) (before)) after ) ”
  &&  (IntArray.seg heap 1 (size + 2 ) after )
  **  (IntArray.undef_seg heap (size + 2 ) 10001 )
) \/
(
forall (before: (@list Z)) (heap: Z) (size: Z) (weight: Z) (i: Z)  (PreH1 : (i <= 1)) (PreH2 : (0 <= size)) (PreH3 : (size < 10000)) (PreH4 : (i = (size + 1 ))) (PreH5 : (i = 1)) (PreH6 : (FruitHeap before )),
  (IntArray.seg heap 1 ((size + 1 ) + 1 ) ((@app Z) (before) (((@cons Z) (weight) ((@nil Z))))) )
|--
  EX (after: (@list Z)) ,
  “ (FruitHeap after ) ”
  &&  “ ((@Permutation Z) ((@cons Z) (weight) (before)) after ) ”
  &&  (IntArray.seg heap 1 (size + 2 ) after )
).

Definition heap_push_return_wit_4 :=
(
forall (before: (@list Z)) (heap: Z) (size: Z) (weight: Z) (i: Z)  (PreH1 : ((Znth ((i ÷ 2 ) - 1 ) before 0) <= weight)) (PreH2 : (i > 1)) (PreH3 : (0 <= size)) (PreH4 : (size < 10000)) (PreH5 : (i = (size + 1 ))) (PreH6 : (1 <= (i ÷ 2 ))) (PreH7 : ((i ÷ 2 ) <= size)) (PreH8 : (FruitHeap before )),
  (IntArray.seg heap 1 ((size + 1 ) + 1 ) ((@app Z) (before) (((@cons Z) (weight) ((@nil Z))))) )
  **  (IntArray.undef_seg heap ((size + 1 ) + 1 ) 10001 )
|--
  EX (after: (@list Z)) ,
  “ (FruitHeap after ) ”
  &&  “ ((@Permutation Z) ((@cons Z) (weight) (before)) after ) ”
  &&  (IntArray.seg heap 1 (size + 2 ) after )
  **  (IntArray.undef_seg heap (size + 2 ) 10001 )
) \/
(
forall (before: (@list Z)) (heap: Z) (size: Z) (weight: Z) (i: Z)  (PreH1 : ((Znth ((i ÷ 2 ) - 1 ) before 0) <= weight)) (PreH2 : (i > 1)) (PreH3 : (0 <= size)) (PreH4 : (size < 10000)) (PreH5 : (i = (size + 1 ))) (PreH6 : (1 <= (i ÷ 2 ))) (PreH7 : ((i ÷ 2 ) <= size)) (PreH8 : (FruitHeap before )),
  (IntArray.seg heap 1 ((size + 1 ) + 1 ) ((@app Z) (before) (((@cons Z) (weight) ((@nil Z))))) )
|--
  EX (after: (@list Z)) ,
  “ (FruitHeap after ) ”
  &&  “ ((@Permutation Z) ((@cons Z) (weight) (before)) after ) ”
  &&  (IntArray.seg heap 1 (size + 2 ) after )
).

Definition heap_push_return_wit_5 :=
(
forall (before: (@list Z)) (heap: Z) (size: Z) (weight: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z)  (PreH1 : ((Znth ((i ÷ 2 ) - 1 ) stored 0) <= weight)) (PreH2 : (i > 1)) (PreH3 : (0 <= size)) (PreH4 : (size < 10000)) (PreH5 : (1 <= i)) (PreH6 : (i <= size)) (PreH7 : (1 <= (i ÷ 2 ))) (PreH8 : ((i ÷ 2 ) <= size)) (PreH9 : (candidate = ((@replace_Znth Z) ((i - 1 )) (weight) (stored)))) (PreH10 : (FruitHeapUp candidate i )) (PreH11 : ((@Permutation Z) ((@cons Z) (weight) (before)) candidate )),
  (IntArray.seg heap 1 (size + 2 ) ((@replace_Znth Z) ((i - 1 )) (weight) (stored)) )
  **  (IntArray.undef_seg heap (size + 2 ) 10001 )
|--
  EX (after: (@list Z)) ,
  “ (FruitHeap after ) ”
  &&  “ ((@Permutation Z) ((@cons Z) (weight) (before)) after ) ”
  &&  (IntArray.seg heap 1 (size + 2 ) after )
  **  (IntArray.undef_seg heap (size + 2 ) 10001 )
) \/
(
forall (before: (@list Z)) (size: Z) (weight: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z)  (PreH1 : ((Znth ((i ÷ 2 ) - 1 ) stored 0) <= weight)) (PreH2 : (i > 1)) (PreH3 : (0 <= size)) (PreH4 : (size < 10000)) (PreH5 : (1 <= i)) (PreH6 : (i <= size)) (PreH7 : (1 <= (i ÷ 2 ))) (PreH8 : ((i ÷ 2 ) <= size)) (PreH9 : (candidate = ((@replace_Znth Z) ((i - 1 )) (weight) (stored)))) (PreH10 : (FruitHeapUp candidate i )) (PreH11 : ((@Permutation Z) ((@cons Z) (weight) (before)) candidate )),
  TT && emp 
|--
  “ (FruitHeap candidate ) ”
  &&  emp
).

Definition heap_push_return_wit_5_split_goal_1 :=
forall (before: (@list Z)) (size: Z) (weight: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z)  (PreH1 : ((Znth ((i ÷ 2 ) - 1 ) stored 0) <= weight)) (PreH2 : (i > 1)) (PreH3 : (0 <= size)) (PreH4 : (size < 10000)) (PreH5 : (1 <= i)) (PreH6 : (i <= size)) (PreH7 : (1 <= (i ÷ 2 ))) (PreH8 : ((i ÷ 2 ) <= size)) (PreH9 : (candidate = ((@replace_Znth Z) ((i - 1 )) (weight) (stored)))) (PreH10 : (FruitHeapUp candidate i )) (PreH11 : ((@Permutation Z) ((@cons Z) (weight) (before)) candidate )),
  (FruitHeap candidate )
.

Definition heap_push_partial_solve_wit_1 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (weight: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z)  (PreH1 : (i > 1)) (PreH2 : (0 <= size)) (PreH3 : (size < 10000)) (PreH4 : (1 <= i)) (PreH5 : (i <= size)) (PreH6 : (1 <= (i ÷ 2 ))) (PreH7 : ((i ÷ 2 ) <= size)) (PreH8 : (candidate = ((@replace_Znth Z) ((i - 1 )) (weight) (stored)))) (PreH9 : (FruitHeapUp candidate i )) (PreH10 : ((@Permutation Z) ((@cons Z) (weight) (before)) candidate )),
  (IntArray.seg heap 1 (size + 2 ) stored )
  **  (IntArray.undef_seg heap (size + 2 ) 10001 )
|--
  “ (i > 1) ”
  &&  “ (0 <= size) ”
  &&  “ (size < 10000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= size) ”
  &&  “ (1 <= (i ÷ 2 )) ”
  &&  “ ((i ÷ 2 ) <= size) ”
  &&  “ (candidate = ((@replace_Znth Z) ((i - 1 )) (weight) (stored))) ”
  &&  “ (FruitHeapUp candidate i ) ”
  &&  “ ((@Permutation Z) ((@cons Z) (weight) (before)) candidate ) ”
  &&  (((heap + ((i ÷ 2 ) * sizeof(INT)))) # Int  |-> (Znth ((i ÷ 2 ) - 1 ) stored 0))
  **  (IntArray.missing_i heap (i ÷ 2 ) 1 (size + 2 ) stored )
  **  (IntArray.undef_seg heap (size + 2 ) 10001 )
.

Definition heap_push_partial_solve_wit_2 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (i: Z)  (PreH1 : (i > 1)) (PreH2 : (0 <= size)) (PreH3 : (size < 10000)) (PreH4 : (i = (size + 1 ))) (PreH5 : (1 <= (i ÷ 2 ))) (PreH6 : ((i ÷ 2 ) <= size)) (PreH7 : (FruitHeap before )),
  (IntArray.seg heap 1 (size + 1 ) before )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  “ (i > 1) ”
  &&  “ (0 <= size) ”
  &&  “ (size < 10000) ”
  &&  “ (i = (size + 1 )) ”
  &&  “ (1 <= (i ÷ 2 )) ”
  &&  “ ((i ÷ 2 ) <= size) ”
  &&  “ (FruitHeap before ) ”
  &&  (((heap + ((i ÷ 2 ) * sizeof(INT)))) # Int  |-> (Znth ((i ÷ 2 ) - 1 ) before 0))
  **  (IntArray.missing_i heap (i ÷ 2 ) 1 (size + 1 ) before )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
.

Definition heap_push_partial_solve_wit_3 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (weight: Z) (i: Z)  (PreH1 : ((Znth ((i ÷ 2 ) - 1 ) before 0) > weight)) (PreH2 : (i > 1)) (PreH3 : (0 <= size)) (PreH4 : (size < 10000)) (PreH5 : (i = (size + 1 ))) (PreH6 : (1 <= (i ÷ 2 ))) (PreH7 : ((i ÷ 2 ) <= size)) (PreH8 : (FruitHeap before )),
  (IntArray.seg heap 1 (size + 1 ) before )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  “ ((Znth ((i ÷ 2 ) - 1 ) before 0) > weight) ”
  &&  “ (i > 1) ”
  &&  “ (0 <= size) ”
  &&  “ (size < 10000) ”
  &&  “ (i = (size + 1 )) ”
  &&  “ (1 <= (i ÷ 2 )) ”
  &&  “ ((i ÷ 2 ) <= size) ”
  &&  “ (FruitHeap before ) ”
  &&  (((heap + ((i ÷ 2 ) * sizeof(INT)))) # Int  |-> (Znth ((i ÷ 2 ) - 1 ) before 0))
  **  (IntArray.missing_i heap (i ÷ 2 ) 1 (size + 1 ) before )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
.

Definition heap_push_partial_solve_wit_4 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (weight: Z) (i: Z)  (PreH1 : ((Znth ((i ÷ 2 ) - 1 ) before 0) > weight)) (PreH2 : (i > 1)) (PreH3 : (0 <= size)) (PreH4 : (size < 10000)) (PreH5 : (i = (size + 1 ))) (PreH6 : (1 <= (i ÷ 2 ))) (PreH7 : ((i ÷ 2 ) <= size)) (PreH8 : (FruitHeap before )),
  (IntArray.seg heap 1 (size + 1 ) before )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  “ ((Znth ((i ÷ 2 ) - 1 ) before 0) > weight) ”
  &&  “ (i > 1) ”
  &&  “ (0 <= size) ”
  &&  “ (size < 10000) ”
  &&  “ (i = (size + 1 )) ”
  &&  “ (1 <= (i ÷ 2 )) ”
  &&  “ ((i ÷ 2 ) <= size) ”
  &&  “ (FruitHeap before ) ”
  &&  (((heap + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_missing_i heap i (size + 1 ) 10001 )
  **  (IntArray.seg heap 1 (size + 1 ) before )
.

Definition heap_push_partial_solve_wit_5 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (weight: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z)  (PreH1 : ((Znth ((i ÷ 2 ) - 1 ) stored 0) > weight)) (PreH2 : (i > 1)) (PreH3 : (0 <= size)) (PreH4 : (size < 10000)) (PreH5 : (1 <= i)) (PreH6 : (i <= size)) (PreH7 : (1 <= (i ÷ 2 ))) (PreH8 : ((i ÷ 2 ) <= size)) (PreH9 : (candidate = ((@replace_Znth Z) ((i - 1 )) (weight) (stored)))) (PreH10 : (FruitHeapUp candidate i )) (PreH11 : ((@Permutation Z) ((@cons Z) (weight) (before)) candidate )),
  (IntArray.seg heap 1 (size + 2 ) stored )
  **  (IntArray.undef_seg heap (size + 2 ) 10001 )
|--
  “ ((Znth ((i ÷ 2 ) - 1 ) stored 0) > weight) ”
  &&  “ (i > 1) ”
  &&  “ (0 <= size) ”
  &&  “ (size < 10000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= size) ”
  &&  “ (1 <= (i ÷ 2 )) ”
  &&  “ ((i ÷ 2 ) <= size) ”
  &&  “ (candidate = ((@replace_Znth Z) ((i - 1 )) (weight) (stored))) ”
  &&  “ (FruitHeapUp candidate i ) ”
  &&  “ ((@Permutation Z) ((@cons Z) (weight) (before)) candidate ) ”
  &&  (((heap + ((i ÷ 2 ) * sizeof(INT)))) # Int  |-> (Znth ((i ÷ 2 ) - 1 ) stored 0))
  **  (IntArray.missing_i heap (i ÷ 2 ) 1 (size + 2 ) stored )
  **  (IntArray.undef_seg heap (size + 2 ) 10001 )
.

Definition heap_push_partial_solve_wit_6 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (weight: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z)  (PreH1 : ((Znth ((i ÷ 2 ) - 1 ) stored 0) > weight)) (PreH2 : (i > 1)) (PreH3 : (0 <= size)) (PreH4 : (size < 10000)) (PreH5 : (1 <= i)) (PreH6 : (i <= size)) (PreH7 : (1 <= (i ÷ 2 ))) (PreH8 : ((i ÷ 2 ) <= size)) (PreH9 : (candidate = ((@replace_Znth Z) ((i - 1 )) (weight) (stored)))) (PreH10 : (FruitHeapUp candidate i )) (PreH11 : ((@Permutation Z) ((@cons Z) (weight) (before)) candidate )),
  (IntArray.seg heap 1 (size + 2 ) stored )
  **  (IntArray.undef_seg heap (size + 2 ) 10001 )
|--
  “ ((Znth ((i ÷ 2 ) - 1 ) stored 0) > weight) ”
  &&  “ (i > 1) ”
  &&  “ (0 <= size) ”
  &&  “ (size < 10000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= size) ”
  &&  “ (1 <= (i ÷ 2 )) ”
  &&  “ ((i ÷ 2 ) <= size) ”
  &&  “ (candidate = ((@replace_Znth Z) ((i - 1 )) (weight) (stored))) ”
  &&  “ (FruitHeapUp candidate i ) ”
  &&  “ ((@Permutation Z) ((@cons Z) (weight) (before)) candidate ) ”
  &&  (((heap + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i heap i 1 (size + 2 ) stored )
  **  (IntArray.undef_seg heap (size + 2 ) 10001 )
.

Definition heap_push_partial_solve_wit_7 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (weight: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z)  (PreH1 : (i <= 1)) (PreH2 : (0 <= size)) (PreH3 : (size < 10000)) (PreH4 : (1 <= i)) (PreH5 : (i <= size)) (PreH6 : (i = 1)) (PreH7 : (candidate = ((@replace_Znth Z) ((i - 1 )) (weight) (stored)))) (PreH8 : (FruitHeapUp candidate i )) (PreH9 : ((@Permutation Z) ((@cons Z) (weight) (before)) candidate )),
  (IntArray.seg heap 1 (size + 2 ) stored )
  **  (IntArray.undef_seg heap (size + 2 ) 10001 )
|--
  “ (i <= 1) ”
  &&  “ (0 <= size) ”
  &&  “ (size < 10000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= size) ”
  &&  “ (i = 1) ”
  &&  “ (candidate = ((@replace_Znth Z) ((i - 1 )) (weight) (stored))) ”
  &&  “ (FruitHeapUp candidate i ) ”
  &&  “ ((@Permutation Z) ((@cons Z) (weight) (before)) candidate ) ”
  &&  (((heap + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i heap i 1 (size + 2 ) stored )
  **  (IntArray.undef_seg heap (size + 2 ) 10001 )
.

Definition heap_push_partial_solve_wit_8 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (weight: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z)  (PreH1 : (i <= 1)) (PreH2 : (0 <= size)) (PreH3 : (size < 10000)) (PreH4 : (1 <= i)) (PreH5 : (i <= size)) (PreH6 : (1 <= (i ÷ 2 ))) (PreH7 : ((i ÷ 2 ) <= size)) (PreH8 : (candidate = ((@replace_Znth Z) ((i - 1 )) (weight) (stored)))) (PreH9 : (FruitHeapUp candidate i )) (PreH10 : ((@Permutation Z) ((@cons Z) (weight) (before)) candidate )),
  (IntArray.seg heap 1 (size + 2 ) stored )
  **  (IntArray.undef_seg heap (size + 2 ) 10001 )
|--
  “ (i <= 1) ”
  &&  “ (0 <= size) ”
  &&  “ (size < 10000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= size) ”
  &&  “ (1 <= (i ÷ 2 )) ”
  &&  “ ((i ÷ 2 ) <= size) ”
  &&  “ (candidate = ((@replace_Znth Z) ((i - 1 )) (weight) (stored))) ”
  &&  “ (FruitHeapUp candidate i ) ”
  &&  “ ((@Permutation Z) ((@cons Z) (weight) (before)) candidate ) ”
  &&  (((heap + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i heap i 1 (size + 2 ) stored )
  **  (IntArray.undef_seg heap (size + 2 ) 10001 )
.

Definition heap_push_partial_solve_wit_9 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (i: Z)  (PreH1 : (i <= 1)) (PreH2 : (0 <= size)) (PreH3 : (size < 10000)) (PreH4 : (i = (size + 1 ))) (PreH5 : (i = 1)) (PreH6 : (FruitHeap before )),
  (IntArray.seg heap 1 (size + 1 ) before )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  “ (i <= 1) ”
  &&  “ (0 <= size) ”
  &&  “ (size < 10000) ”
  &&  “ (i = (size + 1 )) ”
  &&  “ (i = 1) ”
  &&  “ (FruitHeap before ) ”
  &&  (((heap + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_missing_i heap i (size + 1 ) 10001 )
  **  (IntArray.seg heap 1 (size + 1 ) before )
.

Definition heap_push_partial_solve_wit_10 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (weight: Z) (i: Z)  (PreH1 : ((Znth ((i ÷ 2 ) - 1 ) before 0) <= weight)) (PreH2 : (i > 1)) (PreH3 : (0 <= size)) (PreH4 : (size < 10000)) (PreH5 : (i = (size + 1 ))) (PreH6 : (1 <= (i ÷ 2 ))) (PreH7 : ((i ÷ 2 ) <= size)) (PreH8 : (FruitHeap before )),
  (IntArray.seg heap 1 (size + 1 ) before )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  “ ((Znth ((i ÷ 2 ) - 1 ) before 0) <= weight) ”
  &&  “ (i > 1) ”
  &&  “ (0 <= size) ”
  &&  “ (size < 10000) ”
  &&  “ (i = (size + 1 )) ”
  &&  “ (1 <= (i ÷ 2 )) ”
  &&  “ ((i ÷ 2 ) <= size) ”
  &&  “ (FruitHeap before ) ”
  &&  (((heap + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_missing_i heap i (size + 1 ) 10001 )
  **  (IntArray.seg heap 1 (size + 1 ) before )
.

Definition heap_push_partial_solve_wit_11 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (weight: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z)  (PreH1 : ((Znth ((i ÷ 2 ) - 1 ) stored 0) <= weight)) (PreH2 : (i > 1)) (PreH3 : (0 <= size)) (PreH4 : (size < 10000)) (PreH5 : (1 <= i)) (PreH6 : (i <= size)) (PreH7 : (1 <= (i ÷ 2 ))) (PreH8 : ((i ÷ 2 ) <= size)) (PreH9 : (candidate = ((@replace_Znth Z) ((i - 1 )) (weight) (stored)))) (PreH10 : (FruitHeapUp candidate i )) (PreH11 : ((@Permutation Z) ((@cons Z) (weight) (before)) candidate )),
  (IntArray.seg heap 1 (size + 2 ) stored )
  **  (IntArray.undef_seg heap (size + 2 ) 10001 )
|--
  “ ((Znth ((i ÷ 2 ) - 1 ) stored 0) <= weight) ”
  &&  “ (i > 1) ”
  &&  “ (0 <= size) ”
  &&  “ (size < 10000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= size) ”
  &&  “ (1 <= (i ÷ 2 )) ”
  &&  “ ((i ÷ 2 ) <= size) ”
  &&  “ (candidate = ((@replace_Znth Z) ((i - 1 )) (weight) (stored))) ”
  &&  “ (FruitHeapUp candidate i ) ”
  &&  “ ((@Permutation Z) ((@cons Z) (weight) (before)) candidate ) ”
  &&  (((heap + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i heap i 1 (size + 2 ) stored )
  **  (IntArray.undef_seg heap (size + 2 ) 10001 )
.

(*----- Function heap_pop -----*)

Definition heap_pop_safety_wit_1 :=
forall (before: (@list Z)) (end_: Z) (heap: Z) (size: Z)  (PreH1 : (1 <= size)) (PreH2 : (size <= 10000)) (PreH3 : (end_ = (size + 1 ))) (PreH4 : (FruitHeap before )),
  ((( &( "minimum" ) )) # Int  |->_)
  **  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  (IntArray.seg heap 1 end_ before )
  **  (IntArray.undef_seg heap end_ 10001 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition heap_pop_safety_wit_2 :=
forall (before: (@list Z)) (end_: Z) (heap: Z) (size: Z)  (PreH1 : (1 <= size)) (PreH2 : (size <= 10000)) (PreH3 : (end_ = (size + 1 ))) (PreH4 : (FruitHeap before )),
  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.seg heap 1 end_ before )
  **  ((( &( "weight" ) )) # Int  |-> (Znth (size - 1 ) before 0))
  **  ((( &( "minimum" ) )) # Int  |-> (Znth (1 - 1 ) before 0))
  **  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  (IntArray.undef_seg heap end_ 10001 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition heap_pop_safety_wit_3 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : (1 <= size)) (PreH2 : (size <= 10000)) (PreH3 : (1 <= i)) (PreH4 : (i <= size)) (PreH5 : (i = 1)) (PreH6 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH7 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH8 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH9 : (FruitHeapDown candidate i )) (PreH10 : (FruitHeapRemove before candidate minimum )),
  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "minimum" ) )) # Int  |-> minimum)
  **  ((( &( "weight" ) )) # Int  |-> weight)
  **  (IntArray.seg heap 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  “ ((i * 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i * 2 )) ”
.

Definition heap_pop_safety_wit_4 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : (1 <= size)) (PreH2 : (size <= 10000)) (PreH3 : (1 <= i)) (PreH4 : (i <= size)) (PreH5 : (i < size)) (PreH6 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH7 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH8 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH9 : (FruitHeapDown candidate i )) (PreH10 : (FruitHeapRemove before candidate minimum )),
  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "minimum" ) )) # Int  |-> minimum)
  **  ((( &( "weight" ) )) # Int  |-> weight)
  **  (IntArray.seg heap 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  “ ((i * 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i * 2 )) ”
.

Definition heap_pop_safety_wit_5 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : (1 <= size)) (PreH2 : (size <= 10000)) (PreH3 : (1 <= i)) (PreH4 : (i <= size)) (PreH5 : (i < size)) (PreH6 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH7 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH8 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH9 : (FruitHeapDown candidate i )) (PreH10 : (FruitHeapRemove before candidate minimum )),
  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "minimum" ) )) # Int  |-> minimum)
  **  ((( &( "weight" ) )) # Int  |-> weight)
  **  (IntArray.seg heap 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition heap_pop_safety_wit_6 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : (1 <= size)) (PreH2 : (size <= 10000)) (PreH3 : (1 <= i)) (PreH4 : (i <= size)) (PreH5 : (i = 1)) (PreH6 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH7 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH8 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH9 : (FruitHeapDown candidate i )) (PreH10 : (FruitHeapRemove before candidate minimum )),
  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "minimum" ) )) # Int  |-> minimum)
  **  ((( &( "weight" ) )) # Int  |-> weight)
  **  (IntArray.seg heap 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition heap_pop_safety_wit_7 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((i * 2 ) < size)) (PreH2 : (1 <= size)) (PreH3 : (size <= 10000)) (PreH4 : (1 <= i)) (PreH5 : (i <= size)) (PreH6 : (i < size)) (PreH7 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH8 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH9 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH10 : (FruitHeapDown candidate i )) (PreH11 : (FruitHeapRemove before candidate minimum )),
  ((( &( "child" ) )) # Int  |->_)
  **  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "minimum" ) )) # Int  |-> minimum)
  **  ((( &( "weight" ) )) # Int  |-> weight)
  **  (IntArray.seg heap 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  “ ((i * 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i * 2 )) ”
.

Definition heap_pop_safety_wit_8 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((i * 2 ) < size)) (PreH2 : (1 <= size)) (PreH3 : (size <= 10000)) (PreH4 : (1 <= i)) (PreH5 : (i <= size)) (PreH6 : (i < size)) (PreH7 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH8 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH9 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH10 : (FruitHeapDown candidate i )) (PreH11 : (FruitHeapRemove before candidate minimum )),
  ((( &( "child" ) )) # Int  |->_)
  **  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "minimum" ) )) # Int  |-> minimum)
  **  ((( &( "weight" ) )) # Int  |-> weight)
  **  (IntArray.seg heap 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition heap_pop_safety_wit_9 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((i * 2 ) < size)) (PreH2 : (1 <= size)) (PreH3 : (size <= 10000)) (PreH4 : (1 <= i)) (PreH5 : (i <= size)) (PreH6 : (i = 1)) (PreH7 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH8 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH9 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH10 : (FruitHeapDown candidate i )) (PreH11 : (FruitHeapRemove before candidate minimum )),
  ((( &( "child" ) )) # Int  |->_)
  **  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "minimum" ) )) # Int  |-> minimum)
  **  ((( &( "weight" ) )) # Int  |-> weight)
  **  (IntArray.seg heap 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  “ ((i * 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i * 2 )) ”
.

Definition heap_pop_safety_wit_10 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((i * 2 ) < size)) (PreH2 : (1 <= size)) (PreH3 : (size <= 10000)) (PreH4 : (1 <= i)) (PreH5 : (i <= size)) (PreH6 : (i = 1)) (PreH7 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH8 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH9 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH10 : (FruitHeapDown candidate i )) (PreH11 : (FruitHeapRemove before candidate minimum )),
  ((( &( "child" ) )) # Int  |->_)
  **  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "minimum" ) )) # Int  |-> minimum)
  **  ((( &( "weight" ) )) # Int  |-> weight)
  **  (IntArray.seg heap 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition heap_pop_safety_wit_11 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((i * 2 ) < size)) (PreH2 : (1 <= size)) (PreH3 : (size <= 10000)) (PreH4 : (1 <= i)) (PreH5 : (i <= size)) (PreH6 : (i = 1)) (PreH7 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH8 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH9 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH10 : (FruitHeapDown candidate i )) (PreH11 : (FruitHeapRemove before candidate minimum )),
  ((( &( "child" ) )) # Int  |-> (i * 2 ))
  **  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "minimum" ) )) # Int  |-> minimum)
  **  ((( &( "weight" ) )) # Int  |-> weight)
  **  (IntArray.seg heap 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  “ (((i * 2 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i * 2 ) + 1 )) ”
.

Definition heap_pop_safety_wit_12 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((i * 2 ) < size)) (PreH2 : (1 <= size)) (PreH3 : (size <= 10000)) (PreH4 : (1 <= i)) (PreH5 : (i <= size)) (PreH6 : (i < size)) (PreH7 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH8 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH9 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH10 : (FruitHeapDown candidate i )) (PreH11 : (FruitHeapRemove before candidate minimum )),
  ((( &( "child" ) )) # Int  |-> (i * 2 ))
  **  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "minimum" ) )) # Int  |-> minimum)
  **  ((( &( "weight" ) )) # Int  |-> weight)
  **  (IntArray.seg heap 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  “ (((i * 2 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i * 2 ) + 1 )) ”
.

Definition heap_pop_safety_wit_13 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((i * 2 ) < size)) (PreH2 : (1 <= size)) (PreH3 : (size <= 10000)) (PreH4 : (1 <= i)) (PreH5 : (i <= size)) (PreH6 : (i < size)) (PreH7 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH8 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH9 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH10 : (FruitHeapDown candidate i )) (PreH11 : (FruitHeapRemove before candidate minimum )),
  ((( &( "child" ) )) # Int  |-> (i * 2 ))
  **  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "minimum" ) )) # Int  |-> minimum)
  **  ((( &( "weight" ) )) # Int  |-> weight)
  **  (IntArray.seg heap 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition heap_pop_safety_wit_14 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((i * 2 ) < size)) (PreH2 : (1 <= size)) (PreH3 : (size <= 10000)) (PreH4 : (1 <= i)) (PreH5 : (i <= size)) (PreH6 : (i = 1)) (PreH7 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH8 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH9 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH10 : (FruitHeapDown candidate i )) (PreH11 : (FruitHeapRemove before candidate minimum )),
  ((( &( "child" ) )) # Int  |-> (i * 2 ))
  **  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "minimum" ) )) # Int  |-> minimum)
  **  ((( &( "weight" ) )) # Int  |-> weight)
  **  (IntArray.seg heap 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition heap_pop_safety_wit_15 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : (((i * 2 ) + 1 ) < size)) (PreH2 : ((i * 2 ) < size)) (PreH3 : (1 <= size)) (PreH4 : (size <= 10000)) (PreH5 : (1 <= i)) (PreH6 : (i <= size)) (PreH7 : (i < size)) (PreH8 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH9 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH10 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH11 : (FruitHeapDown candidate i )) (PreH12 : (FruitHeapRemove before candidate minimum )),
  ((( &( "child" ) )) # Int  |-> (i * 2 ))
  **  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "minimum" ) )) # Int  |-> minimum)
  **  ((( &( "weight" ) )) # Int  |-> weight)
  **  (IntArray.seg heap 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  “ (((i * 2 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i * 2 ) + 1 )) ”
.

Definition heap_pop_safety_wit_16 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : (((i * 2 ) + 1 ) < size)) (PreH2 : ((i * 2 ) < size)) (PreH3 : (1 <= size)) (PreH4 : (size <= 10000)) (PreH5 : (1 <= i)) (PreH6 : (i <= size)) (PreH7 : (i = 1)) (PreH8 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH9 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH10 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH11 : (FruitHeapDown candidate i )) (PreH12 : (FruitHeapRemove before candidate minimum )),
  ((( &( "child" ) )) # Int  |-> (i * 2 ))
  **  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "minimum" ) )) # Int  |-> minimum)
  **  ((( &( "weight" ) )) # Int  |-> weight)
  **  (IntArray.seg heap 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  “ (((i * 2 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i * 2 ) + 1 )) ”
.

Definition heap_pop_safety_wit_17 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : (((i * 2 ) + 1 ) < size)) (PreH2 : ((i * 2 ) < size)) (PreH3 : (1 <= size)) (PreH4 : (size <= 10000)) (PreH5 : (1 <= i)) (PreH6 : (i <= size)) (PreH7 : (i = 1)) (PreH8 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH9 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH10 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH11 : (FruitHeapDown candidate i )) (PreH12 : (FruitHeapRemove before candidate minimum )),
  ((( &( "child" ) )) # Int  |-> (i * 2 ))
  **  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "minimum" ) )) # Int  |-> minimum)
  **  ((( &( "weight" ) )) # Int  |-> weight)
  **  (IntArray.seg heap 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition heap_pop_safety_wit_18 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : (((i * 2 ) + 1 ) < size)) (PreH2 : ((i * 2 ) < size)) (PreH3 : (1 <= size)) (PreH4 : (size <= 10000)) (PreH5 : (1 <= i)) (PreH6 : (i <= size)) (PreH7 : (i < size)) (PreH8 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH9 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH10 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH11 : (FruitHeapDown candidate i )) (PreH12 : (FruitHeapRemove before candidate minimum )),
  ((( &( "child" ) )) # Int  |-> (i * 2 ))
  **  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "minimum" ) )) # Int  |-> minimum)
  **  ((( &( "weight" ) )) # Int  |-> weight)
  **  (IntArray.seg heap 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition heap_pop_safety_wit_19 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) < (Znth ((i * 2 ) - 1 ) stored 0))) (PreH2 : (((i * 2 ) + 1 ) < size)) (PreH3 : ((i * 2 ) < size)) (PreH4 : (1 <= size)) (PreH5 : (size <= 10000)) (PreH6 : (1 <= i)) (PreH7 : (i <= size)) (PreH8 : (i < size)) (PreH9 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH10 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH11 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH12 : (FruitHeapDown candidate i )) (PreH13 : (FruitHeapRemove before candidate minimum )),
  (IntArray.seg heap 1 (size + 1 ) stored )
  **  ((( &( "child" ) )) # Int  |-> (i * 2 ))
  **  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "minimum" ) )) # Int  |-> minimum)
  **  ((( &( "weight" ) )) # Int  |-> weight)
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  “ (((i * 2 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i * 2 ) + 1 )) ”
.

Definition heap_pop_safety_wit_20 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) < (Znth ((i * 2 ) - 1 ) stored 0))) (PreH2 : (((i * 2 ) + 1 ) < size)) (PreH3 : ((i * 2 ) < size)) (PreH4 : (1 <= size)) (PreH5 : (size <= 10000)) (PreH6 : (1 <= i)) (PreH7 : (i <= size)) (PreH8 : (i < size)) (PreH9 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH10 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH11 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH12 : (FruitHeapDown candidate i )) (PreH13 : (FruitHeapRemove before candidate minimum )),
  (IntArray.seg heap 1 (size + 1 ) stored )
  **  ((( &( "child" ) )) # Int  |-> (i * 2 ))
  **  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "minimum" ) )) # Int  |-> minimum)
  **  ((( &( "weight" ) )) # Int  |-> weight)
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition heap_pop_safety_wit_21 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) < (Znth ((i * 2 ) - 1 ) stored 0))) (PreH2 : (((i * 2 ) + 1 ) < size)) (PreH3 : ((i * 2 ) < size)) (PreH4 : (1 <= size)) (PreH5 : (size <= 10000)) (PreH6 : (1 <= i)) (PreH7 : (i <= size)) (PreH8 : (i = 1)) (PreH9 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH10 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH11 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH12 : (FruitHeapDown candidate i )) (PreH13 : (FruitHeapRemove before candidate minimum )),
  (IntArray.seg heap 1 (size + 1 ) stored )
  **  ((( &( "child" ) )) # Int  |-> (i * 2 ))
  **  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "minimum" ) )) # Int  |-> minimum)
  **  ((( &( "weight" ) )) # Int  |-> weight)
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  “ (((i * 2 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i * 2 ) + 1 )) ”
.

Definition heap_pop_safety_wit_22 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) < (Znth ((i * 2 ) - 1 ) stored 0))) (PreH2 : (((i * 2 ) + 1 ) < size)) (PreH3 : ((i * 2 ) < size)) (PreH4 : (1 <= size)) (PreH5 : (size <= 10000)) (PreH6 : (1 <= i)) (PreH7 : (i <= size)) (PreH8 : (i = 1)) (PreH9 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH10 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH11 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH12 : (FruitHeapDown candidate i )) (PreH13 : (FruitHeapRemove before candidate minimum )),
  (IntArray.seg heap 1 (size + 1 ) stored )
  **  ((( &( "child" ) )) # Int  |-> (i * 2 ))
  **  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "minimum" ) )) # Int  |-> minimum)
  **  ((( &( "weight" ) )) # Int  |-> weight)
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition heap_pop_entail_wit_1 :=
forall (before: (@list Z)) (end_: Z) (heap: Z) (size: Z)  (PreH1 : (1 <= size)) (PreH2 : (size <= 10000)) (PreH3 : (end_ = (size + 1 ))) (PreH4 : (FruitHeap before )),
  (IntArray.seg heap 1 end_ before )
  **  (IntArray.undef_seg heap end_ 10001 )
|--
  (EX (stored: (@list Z))  (candidate: (@list Z)) ,
  “ (1 <= size) ”
  &&  “ (size <= 10000) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= size) ”
  &&  “ (1 < size) ”
  &&  “ ((Znth (1 - 1 ) before 0) = ((@Znth Z) (0) (before) (0))) ”
  &&  “ ((Znth (size - 1 ) before 0) = ((@Znth Z) ((size - 1 )) (before) (0))) ”
  &&  “ (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((1 - 1 )) ((Znth (size - 1 ) before 0)) (stored))))) ”
  &&  “ (FruitHeapDown candidate 1 ) ”
  &&  “ (FruitHeapRemove before candidate (Znth (1 - 1 ) before 0) ) ”
  &&  (IntArray.seg heap 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 ))
  ||
  (EX (stored: (@list Z))  (candidate: (@list Z)) ,
  “ (1 <= size) ”
  &&  “ (size <= 10000) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= size) ”
  &&  “ (1 = 1) ”
  &&  “ ((Znth (1 - 1 ) before 0) = ((@Znth Z) (0) (before) (0))) ”
  &&  “ ((Znth (size - 1 ) before 0) = ((@Znth Z) ((size - 1 )) (before) (0))) ”
  &&  “ (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((1 - 1 )) ((Znth (size - 1 ) before 0)) (stored))))) ”
  &&  “ (FruitHeapDown candidate 1 ) ”
  &&  “ (FruitHeapRemove before candidate (Znth (1 - 1 ) before 0) ) ”
  &&  (IntArray.seg heap 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 ))
.

Definition heap_pop_entail_wit_2_1 :=
(
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) < weight)) (PreH2 : ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) < (Znth ((i * 2 ) - 1 ) stored 0))) (PreH3 : (((i * 2 ) + 1 ) < size)) (PreH4 : ((i * 2 ) < size)) (PreH5 : (1 <= size)) (PreH6 : (size <= 10000)) (PreH7 : (1 <= i)) (PreH8 : (i <= size)) (PreH9 : (i < size)) (PreH10 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH11 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH12 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH13 : (FruitHeapDown candidate i )) (PreH14 : (FruitHeapRemove before candidate minimum )),
  (IntArray.seg heap 1 (size + 1 ) ((@replace_Znth Z) ((i - 1 )) ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0)) (stored)) )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  EX (stored_2: (@list Z))  (candidate_2: (@list Z)) ,
  “ (1 <= size) ”
  &&  “ (size <= 10000) ”
  &&  “ (1 <= ((i * 2 ) + 1 )) ”
  &&  “ (((i * 2 ) + 1 ) <= size) ”
  &&  “ (((i * 2 ) + 1 ) < size) ”
  &&  “ (minimum = ((@Znth Z) (0) (before) (0))) ”
  &&  “ (weight = ((@Znth Z) ((size - 1 )) (before) (0))) ”
  &&  “ (candidate_2 = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((((i * 2 ) + 1 ) - 1 )) (weight) (stored_2))))) ”
  &&  “ (FruitHeapDown candidate_2 ((i * 2 ) + 1 ) ) ”
  &&  “ (FruitHeapRemove before candidate_2 minimum ) ”
  &&  (IntArray.seg heap 1 (size + 1 ) stored_2 )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
) \/
(
forall (before: (@list Z)) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) < weight)) (PreH2 : ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) < (Znth ((i * 2 ) - 1 ) stored 0))) (PreH3 : (((i * 2 ) + 1 ) < size)) (PreH4 : ((i * 2 ) < size)) (PreH5 : (1 <= size)) (PreH6 : (size <= 10000)) (PreH7 : (1 <= i)) (PreH8 : (i <= size)) (PreH9 : (i < size)) (PreH10 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH11 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH12 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH13 : (FruitHeapDown candidate i )) (PreH14 : (FruitHeapRemove before candidate minimum )),
  TT && emp 
|--
  “ (FruitHeapRemove before ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((((i * 2 ) + 1 ) - 1 )) (weight) (((@replace_Znth Z) ((i - 1 )) ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0)) (stored)))))) minimum ) ”
  &&  “ (FruitHeapDown ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((((i * 2 ) + 1 ) - 1 )) (weight) (((@replace_Znth Z) ((i - 1 )) ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0)) (stored)))))) ((i * 2 ) + 1 ) ) ”
  &&  emp
).

Definition heap_pop_entail_wit_2_1_split_goal_1 :=
forall (before: (@list Z)) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) < weight)) (PreH2 : ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) < (Znth ((i * 2 ) - 1 ) stored 0))) (PreH3 : (((i * 2 ) + 1 ) < size)) (PreH4 : ((i * 2 ) < size)) (PreH5 : (1 <= size)) (PreH6 : (size <= 10000)) (PreH7 : (1 <= i)) (PreH8 : (i <= size)) (PreH9 : (i < size)) (PreH10 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH11 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH12 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH13 : (FruitHeapDown candidate i )) (PreH14 : (FruitHeapRemove before candidate minimum )),
  (FruitHeapRemove before ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((((i * 2 ) + 1 ) - 1 )) (weight) (((@replace_Znth Z) ((i - 1 )) ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0)) (stored)))))) minimum )
.

Definition heap_pop_entail_wit_2_1_split_goal_2 :=
forall (before: (@list Z)) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) < weight)) (PreH2 : ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) < (Znth ((i * 2 ) - 1 ) stored 0))) (PreH3 : (((i * 2 ) + 1 ) < size)) (PreH4 : ((i * 2 ) < size)) (PreH5 : (1 <= size)) (PreH6 : (size <= 10000)) (PreH7 : (1 <= i)) (PreH8 : (i <= size)) (PreH9 : (i < size)) (PreH10 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH11 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH12 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH13 : (FruitHeapDown candidate i )) (PreH14 : (FruitHeapRemove before candidate minimum )),
  (FruitHeapDown ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((((i * 2 ) + 1 ) - 1 )) (weight) (((@replace_Znth Z) ((i - 1 )) ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0)) (stored)))))) ((i * 2 ) + 1 ) )
.

Definition heap_pop_entail_wit_2_2 :=
(
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) < weight)) (PreH2 : ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) < (Znth ((i * 2 ) - 1 ) stored 0))) (PreH3 : (((i * 2 ) + 1 ) < size)) (PreH4 : ((i * 2 ) < size)) (PreH5 : (1 <= size)) (PreH6 : (size <= 10000)) (PreH7 : (1 <= i)) (PreH8 : (i <= size)) (PreH9 : (i = 1)) (PreH10 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH11 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH12 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH13 : (FruitHeapDown candidate i )) (PreH14 : (FruitHeapRemove before candidate minimum )),
  (IntArray.seg heap 1 (size + 1 ) ((@replace_Znth Z) ((i - 1 )) ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0)) (stored)) )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  EX (stored_2: (@list Z))  (candidate_2: (@list Z)) ,
  “ (1 <= size) ”
  &&  “ (size <= 10000) ”
  &&  “ (1 <= ((i * 2 ) + 1 )) ”
  &&  “ (((i * 2 ) + 1 ) <= size) ”
  &&  “ (((i * 2 ) + 1 ) < size) ”
  &&  “ (minimum = ((@Znth Z) (0) (before) (0))) ”
  &&  “ (weight = ((@Znth Z) ((size - 1 )) (before) (0))) ”
  &&  “ (candidate_2 = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((((i * 2 ) + 1 ) - 1 )) (weight) (stored_2))))) ”
  &&  “ (FruitHeapDown candidate_2 ((i * 2 ) + 1 ) ) ”
  &&  “ (FruitHeapRemove before candidate_2 minimum ) ”
  &&  (IntArray.seg heap 1 (size + 1 ) stored_2 )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
) \/
(
forall (before: (@list Z)) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) < weight)) (PreH2 : ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) < (Znth ((i * 2 ) - 1 ) stored 0))) (PreH3 : (((i * 2 ) + 1 ) < size)) (PreH4 : ((i * 2 ) < size)) (PreH5 : (1 <= size)) (PreH6 : (size <= 10000)) (PreH7 : (1 <= i)) (PreH8 : (i <= size)) (PreH9 : (i = 1)) (PreH10 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH11 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH12 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH13 : (FruitHeapDown candidate i )) (PreH14 : (FruitHeapRemove before candidate minimum )),
  TT && emp 
|--
  “ (FruitHeapRemove before ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((((1 * 2 ) + 1 ) - 1 )) (weight) (((@replace_Znth Z) ((1 - 1 )) ((Znth (((1 * 2 ) + 1 ) - 1 ) stored 0)) (stored)))))) minimum ) ”
  &&  “ (FruitHeapDown ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((((1 * 2 ) + 1 ) - 1 )) (weight) (((@replace_Znth Z) ((1 - 1 )) ((Znth (((1 * 2 ) + 1 ) - 1 ) stored 0)) (stored)))))) ((1 * 2 ) + 1 ) ) ”
  &&  emp
).

Definition heap_pop_entail_wit_2_2_split_goal_1 :=
forall (before: (@list Z)) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) < weight)) (PreH2 : ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) < (Znth ((i * 2 ) - 1 ) stored 0))) (PreH3 : (((i * 2 ) + 1 ) < size)) (PreH4 : ((i * 2 ) < size)) (PreH5 : (1 <= size)) (PreH6 : (size <= 10000)) (PreH7 : (1 <= i)) (PreH8 : (i <= size)) (PreH9 : (i = 1)) (PreH10 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH11 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH12 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH13 : (FruitHeapDown candidate i )) (PreH14 : (FruitHeapRemove before candidate minimum )),
  (FruitHeapRemove before ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((((1 * 2 ) + 1 ) - 1 )) (weight) (((@replace_Znth Z) ((1 - 1 )) ((Znth (((1 * 2 ) + 1 ) - 1 ) stored 0)) (stored)))))) minimum )
.

Definition heap_pop_entail_wit_2_2_split_goal_2 :=
forall (before: (@list Z)) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) < weight)) (PreH2 : ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) < (Znth ((i * 2 ) - 1 ) stored 0))) (PreH3 : (((i * 2 ) + 1 ) < size)) (PreH4 : ((i * 2 ) < size)) (PreH5 : (1 <= size)) (PreH6 : (size <= 10000)) (PreH7 : (1 <= i)) (PreH8 : (i <= size)) (PreH9 : (i = 1)) (PreH10 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH11 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH12 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH13 : (FruitHeapDown candidate i )) (PreH14 : (FruitHeapRemove before candidate minimum )),
  (FruitHeapDown ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((((1 * 2 ) + 1 ) - 1 )) (weight) (((@replace_Znth Z) ((1 - 1 )) ((Znth (((1 * 2 ) + 1 ) - 1 ) stored 0)) (stored)))))) ((1 * 2 ) + 1 ) )
.

Definition heap_pop_entail_wit_2_3 :=
(
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((Znth ((i * 2 ) - 1 ) stored 0) < weight)) (PreH2 : (((i * 2 ) + 1 ) >= size)) (PreH3 : ((i * 2 ) < size)) (PreH4 : (1 <= size)) (PreH5 : (size <= 10000)) (PreH6 : (1 <= i)) (PreH7 : (i <= size)) (PreH8 : (i = 1)) (PreH9 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH10 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH11 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH12 : (FruitHeapDown candidate i )) (PreH13 : (FruitHeapRemove before candidate minimum )),
  (IntArray.seg heap 1 (size + 1 ) ((@replace_Znth Z) ((i - 1 )) ((Znth ((i * 2 ) - 1 ) stored 0)) (stored)) )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  EX (stored_2: (@list Z))  (candidate_2: (@list Z)) ,
  “ (1 <= size) ”
  &&  “ (size <= 10000) ”
  &&  “ (1 <= (i * 2 )) ”
  &&  “ ((i * 2 ) <= size) ”
  &&  “ ((i * 2 ) < size) ”
  &&  “ (minimum = ((@Znth Z) (0) (before) (0))) ”
  &&  “ (weight = ((@Znth Z) ((size - 1 )) (before) (0))) ”
  &&  “ (candidate_2 = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) (((i * 2 ) - 1 )) (weight) (stored_2))))) ”
  &&  “ (FruitHeapDown candidate_2 (i * 2 ) ) ”
  &&  “ (FruitHeapRemove before candidate_2 minimum ) ”
  &&  (IntArray.seg heap 1 (size + 1 ) stored_2 )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
) \/
(
forall (before: (@list Z)) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((Znth ((i * 2 ) - 1 ) stored 0) < weight)) (PreH2 : (((i * 2 ) + 1 ) >= size)) (PreH3 : ((i * 2 ) < size)) (PreH4 : (1 <= size)) (PreH5 : (size <= 10000)) (PreH6 : (1 <= i)) (PreH7 : (i <= size)) (PreH8 : (i = 1)) (PreH9 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH10 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH11 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH12 : (FruitHeapDown candidate i )) (PreH13 : (FruitHeapRemove before candidate minimum )),
  TT && emp 
|--
  “ (FruitHeapRemove before ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) (((1 * 2 ) - 1 )) (weight) (((@replace_Znth Z) ((1 - 1 )) ((Znth ((1 * 2 ) - 1 ) stored 0)) (stored)))))) minimum ) ”
  &&  “ (FruitHeapDown ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) (((1 * 2 ) - 1 )) (weight) (((@replace_Znth Z) ((1 - 1 )) ((Znth ((1 * 2 ) - 1 ) stored 0)) (stored)))))) (1 * 2 ) ) ”
  &&  emp
).

Definition heap_pop_entail_wit_2_3_split_goal_1 :=
forall (before: (@list Z)) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((Znth ((i * 2 ) - 1 ) stored 0) < weight)) (PreH2 : (((i * 2 ) + 1 ) >= size)) (PreH3 : ((i * 2 ) < size)) (PreH4 : (1 <= size)) (PreH5 : (size <= 10000)) (PreH6 : (1 <= i)) (PreH7 : (i <= size)) (PreH8 : (i = 1)) (PreH9 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH10 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH11 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH12 : (FruitHeapDown candidate i )) (PreH13 : (FruitHeapRemove before candidate minimum )),
  (FruitHeapRemove before ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) (((1 * 2 ) - 1 )) (weight) (((@replace_Znth Z) ((1 - 1 )) ((Znth ((1 * 2 ) - 1 ) stored 0)) (stored)))))) minimum )
.

Definition heap_pop_entail_wit_2_3_split_goal_2 :=
forall (before: (@list Z)) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((Znth ((i * 2 ) - 1 ) stored 0) < weight)) (PreH2 : (((i * 2 ) + 1 ) >= size)) (PreH3 : ((i * 2 ) < size)) (PreH4 : (1 <= size)) (PreH5 : (size <= 10000)) (PreH6 : (1 <= i)) (PreH7 : (i <= size)) (PreH8 : (i = 1)) (PreH9 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH10 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH11 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH12 : (FruitHeapDown candidate i )) (PreH13 : (FruitHeapRemove before candidate minimum )),
  (FruitHeapDown ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) (((1 * 2 ) - 1 )) (weight) (((@replace_Znth Z) ((1 - 1 )) ((Znth ((1 * 2 ) - 1 ) stored 0)) (stored)))))) (1 * 2 ) )
.

Definition heap_pop_entail_wit_2_4 :=
(
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((Znth ((i * 2 ) - 1 ) stored 0) < weight)) (PreH2 : (((i * 2 ) + 1 ) >= size)) (PreH3 : ((i * 2 ) < size)) (PreH4 : (1 <= size)) (PreH5 : (size <= 10000)) (PreH6 : (1 <= i)) (PreH7 : (i <= size)) (PreH8 : (i < size)) (PreH9 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH10 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH11 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH12 : (FruitHeapDown candidate i )) (PreH13 : (FruitHeapRemove before candidate minimum )),
  (IntArray.seg heap 1 (size + 1 ) ((@replace_Znth Z) ((i - 1 )) ((Znth ((i * 2 ) - 1 ) stored 0)) (stored)) )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  EX (stored_2: (@list Z))  (candidate_2: (@list Z)) ,
  “ (1 <= size) ”
  &&  “ (size <= 10000) ”
  &&  “ (1 <= (i * 2 )) ”
  &&  “ ((i * 2 ) <= size) ”
  &&  “ ((i * 2 ) < size) ”
  &&  “ (minimum = ((@Znth Z) (0) (before) (0))) ”
  &&  “ (weight = ((@Znth Z) ((size - 1 )) (before) (0))) ”
  &&  “ (candidate_2 = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) (((i * 2 ) - 1 )) (weight) (stored_2))))) ”
  &&  “ (FruitHeapDown candidate_2 (i * 2 ) ) ”
  &&  “ (FruitHeapRemove before candidate_2 minimum ) ”
  &&  (IntArray.seg heap 1 (size + 1 ) stored_2 )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
) \/
(
forall (before: (@list Z)) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((Znth ((i * 2 ) - 1 ) stored 0) < weight)) (PreH2 : (((i * 2 ) + 1 ) >= size)) (PreH3 : ((i * 2 ) < size)) (PreH4 : (1 <= size)) (PreH5 : (size <= 10000)) (PreH6 : (1 <= i)) (PreH7 : (i <= size)) (PreH8 : (i < size)) (PreH9 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH10 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH11 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH12 : (FruitHeapDown candidate i )) (PreH13 : (FruitHeapRemove before candidate minimum )),
  TT && emp 
|--
  “ (FruitHeapRemove before ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) (((i * 2 ) - 1 )) (weight) (((@replace_Znth Z) ((i - 1 )) ((Znth ((i * 2 ) - 1 ) stored 0)) (stored)))))) minimum ) ”
  &&  “ (FruitHeapDown ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) (((i * 2 ) - 1 )) (weight) (((@replace_Znth Z) ((i - 1 )) ((Znth ((i * 2 ) - 1 ) stored 0)) (stored)))))) (i * 2 ) ) ”
  &&  emp
).

Definition heap_pop_entail_wit_2_4_split_goal_1 :=
forall (before: (@list Z)) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((Znth ((i * 2 ) - 1 ) stored 0) < weight)) (PreH2 : (((i * 2 ) + 1 ) >= size)) (PreH3 : ((i * 2 ) < size)) (PreH4 : (1 <= size)) (PreH5 : (size <= 10000)) (PreH6 : (1 <= i)) (PreH7 : (i <= size)) (PreH8 : (i < size)) (PreH9 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH10 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH11 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH12 : (FruitHeapDown candidate i )) (PreH13 : (FruitHeapRemove before candidate minimum )),
  (FruitHeapRemove before ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) (((i * 2 ) - 1 )) (weight) (((@replace_Znth Z) ((i - 1 )) ((Znth ((i * 2 ) - 1 ) stored 0)) (stored)))))) minimum )
.

Definition heap_pop_entail_wit_2_4_split_goal_2 :=
forall (before: (@list Z)) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((Znth ((i * 2 ) - 1 ) stored 0) < weight)) (PreH2 : (((i * 2 ) + 1 ) >= size)) (PreH3 : ((i * 2 ) < size)) (PreH4 : (1 <= size)) (PreH5 : (size <= 10000)) (PreH6 : (1 <= i)) (PreH7 : (i <= size)) (PreH8 : (i < size)) (PreH9 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH10 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH11 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH12 : (FruitHeapDown candidate i )) (PreH13 : (FruitHeapRemove before candidate minimum )),
  (FruitHeapDown ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) (((i * 2 ) - 1 )) (weight) (((@replace_Znth Z) ((i - 1 )) ((Znth ((i * 2 ) - 1 ) stored 0)) (stored)))))) (i * 2 ) )
.

Definition heap_pop_entail_wit_2_5 :=
(
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((Znth ((i * 2 ) - 1 ) stored 0) < weight)) (PreH2 : ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) >= (Znth ((i * 2 ) - 1 ) stored 0))) (PreH3 : (((i * 2 ) + 1 ) < size)) (PreH4 : ((i * 2 ) < size)) (PreH5 : (1 <= size)) (PreH6 : (size <= 10000)) (PreH7 : (1 <= i)) (PreH8 : (i <= size)) (PreH9 : (i < size)) (PreH10 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH11 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH12 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH13 : (FruitHeapDown candidate i )) (PreH14 : (FruitHeapRemove before candidate minimum )),
  (IntArray.seg heap 1 (size + 1 ) ((@replace_Znth Z) ((i - 1 )) ((Znth ((i * 2 ) - 1 ) stored 0)) (stored)) )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  EX (stored_2: (@list Z))  (candidate_2: (@list Z)) ,
  “ (1 <= size) ”
  &&  “ (size <= 10000) ”
  &&  “ (1 <= (i * 2 )) ”
  &&  “ ((i * 2 ) <= size) ”
  &&  “ ((i * 2 ) < size) ”
  &&  “ (minimum = ((@Znth Z) (0) (before) (0))) ”
  &&  “ (weight = ((@Znth Z) ((size - 1 )) (before) (0))) ”
  &&  “ (candidate_2 = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) (((i * 2 ) - 1 )) (weight) (stored_2))))) ”
  &&  “ (FruitHeapDown candidate_2 (i * 2 ) ) ”
  &&  “ (FruitHeapRemove before candidate_2 minimum ) ”
  &&  (IntArray.seg heap 1 (size + 1 ) stored_2 )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
) \/
(
forall (before: (@list Z)) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((Znth ((i * 2 ) - 1 ) stored 0) < weight)) (PreH2 : ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) >= (Znth ((i * 2 ) - 1 ) stored 0))) (PreH3 : (((i * 2 ) + 1 ) < size)) (PreH4 : ((i * 2 ) < size)) (PreH5 : (1 <= size)) (PreH6 : (size <= 10000)) (PreH7 : (1 <= i)) (PreH8 : (i <= size)) (PreH9 : (i < size)) (PreH10 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH11 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH12 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH13 : (FruitHeapDown candidate i )) (PreH14 : (FruitHeapRemove before candidate minimum )),
  TT && emp 
|--
  “ (FruitHeapRemove before ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) (((i * 2 ) - 1 )) (weight) (((@replace_Znth Z) ((i - 1 )) ((Znth ((i * 2 ) - 1 ) stored 0)) (stored)))))) minimum ) ”
  &&  “ (FruitHeapDown ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) (((i * 2 ) - 1 )) (weight) (((@replace_Znth Z) ((i - 1 )) ((Znth ((i * 2 ) - 1 ) stored 0)) (stored)))))) (i * 2 ) ) ”
  &&  emp
).

Definition heap_pop_entail_wit_2_5_split_goal_1 :=
forall (before: (@list Z)) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((Znth ((i * 2 ) - 1 ) stored 0) < weight)) (PreH2 : ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) >= (Znth ((i * 2 ) - 1 ) stored 0))) (PreH3 : (((i * 2 ) + 1 ) < size)) (PreH4 : ((i * 2 ) < size)) (PreH5 : (1 <= size)) (PreH6 : (size <= 10000)) (PreH7 : (1 <= i)) (PreH8 : (i <= size)) (PreH9 : (i < size)) (PreH10 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH11 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH12 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH13 : (FruitHeapDown candidate i )) (PreH14 : (FruitHeapRemove before candidate minimum )),
  (FruitHeapRemove before ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) (((i * 2 ) - 1 )) (weight) (((@replace_Znth Z) ((i - 1 )) ((Znth ((i * 2 ) - 1 ) stored 0)) (stored)))))) minimum )
.

Definition heap_pop_entail_wit_2_5_split_goal_2 :=
forall (before: (@list Z)) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((Znth ((i * 2 ) - 1 ) stored 0) < weight)) (PreH2 : ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) >= (Znth ((i * 2 ) - 1 ) stored 0))) (PreH3 : (((i * 2 ) + 1 ) < size)) (PreH4 : ((i * 2 ) < size)) (PreH5 : (1 <= size)) (PreH6 : (size <= 10000)) (PreH7 : (1 <= i)) (PreH8 : (i <= size)) (PreH9 : (i < size)) (PreH10 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH11 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH12 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH13 : (FruitHeapDown candidate i )) (PreH14 : (FruitHeapRemove before candidate minimum )),
  (FruitHeapDown ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) (((i * 2 ) - 1 )) (weight) (((@replace_Znth Z) ((i - 1 )) ((Znth ((i * 2 ) - 1 ) stored 0)) (stored)))))) (i * 2 ) )
.

Definition heap_pop_entail_wit_2_6 :=
(
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((Znth ((i * 2 ) - 1 ) stored 0) < weight)) (PreH2 : ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) >= (Znth ((i * 2 ) - 1 ) stored 0))) (PreH3 : (((i * 2 ) + 1 ) < size)) (PreH4 : ((i * 2 ) < size)) (PreH5 : (1 <= size)) (PreH6 : (size <= 10000)) (PreH7 : (1 <= i)) (PreH8 : (i <= size)) (PreH9 : (i = 1)) (PreH10 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH11 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH12 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH13 : (FruitHeapDown candidate i )) (PreH14 : (FruitHeapRemove before candidate minimum )),
  (IntArray.seg heap 1 (size + 1 ) ((@replace_Znth Z) ((i - 1 )) ((Znth ((i * 2 ) - 1 ) stored 0)) (stored)) )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  EX (stored_2: (@list Z))  (candidate_2: (@list Z)) ,
  “ (1 <= size) ”
  &&  “ (size <= 10000) ”
  &&  “ (1 <= (i * 2 )) ”
  &&  “ ((i * 2 ) <= size) ”
  &&  “ ((i * 2 ) < size) ”
  &&  “ (minimum = ((@Znth Z) (0) (before) (0))) ”
  &&  “ (weight = ((@Znth Z) ((size - 1 )) (before) (0))) ”
  &&  “ (candidate_2 = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) (((i * 2 ) - 1 )) (weight) (stored_2))))) ”
  &&  “ (FruitHeapDown candidate_2 (i * 2 ) ) ”
  &&  “ (FruitHeapRemove before candidate_2 minimum ) ”
  &&  (IntArray.seg heap 1 (size + 1 ) stored_2 )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
) \/
(
forall (before: (@list Z)) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((Znth ((i * 2 ) - 1 ) stored 0) < weight)) (PreH2 : ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) >= (Znth ((i * 2 ) - 1 ) stored 0))) (PreH3 : (((i * 2 ) + 1 ) < size)) (PreH4 : ((i * 2 ) < size)) (PreH5 : (1 <= size)) (PreH6 : (size <= 10000)) (PreH7 : (1 <= i)) (PreH8 : (i <= size)) (PreH9 : (i = 1)) (PreH10 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH11 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH12 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH13 : (FruitHeapDown candidate i )) (PreH14 : (FruitHeapRemove before candidate minimum )),
  TT && emp 
|--
  “ (FruitHeapRemove before ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) (((1 * 2 ) - 1 )) (weight) (((@replace_Znth Z) ((1 - 1 )) ((Znth ((1 * 2 ) - 1 ) stored 0)) (stored)))))) minimum ) ”
  &&  “ (FruitHeapDown ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) (((1 * 2 ) - 1 )) (weight) (((@replace_Znth Z) ((1 - 1 )) ((Znth ((1 * 2 ) - 1 ) stored 0)) (stored)))))) (1 * 2 ) ) ”
  &&  emp
).

Definition heap_pop_entail_wit_2_6_split_goal_1 :=
forall (before: (@list Z)) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((Znth ((i * 2 ) - 1 ) stored 0) < weight)) (PreH2 : ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) >= (Znth ((i * 2 ) - 1 ) stored 0))) (PreH3 : (((i * 2 ) + 1 ) < size)) (PreH4 : ((i * 2 ) < size)) (PreH5 : (1 <= size)) (PreH6 : (size <= 10000)) (PreH7 : (1 <= i)) (PreH8 : (i <= size)) (PreH9 : (i = 1)) (PreH10 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH11 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH12 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH13 : (FruitHeapDown candidate i )) (PreH14 : (FruitHeapRemove before candidate minimum )),
  (FruitHeapRemove before ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) (((1 * 2 ) - 1 )) (weight) (((@replace_Znth Z) ((1 - 1 )) ((Znth ((1 * 2 ) - 1 ) stored 0)) (stored)))))) minimum )
.

Definition heap_pop_entail_wit_2_6_split_goal_2 :=
forall (before: (@list Z)) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((Znth ((i * 2 ) - 1 ) stored 0) < weight)) (PreH2 : ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) >= (Znth ((i * 2 ) - 1 ) stored 0))) (PreH3 : (((i * 2 ) + 1 ) < size)) (PreH4 : ((i * 2 ) < size)) (PreH5 : (1 <= size)) (PreH6 : (size <= 10000)) (PreH7 : (1 <= i)) (PreH8 : (i <= size)) (PreH9 : (i = 1)) (PreH10 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH11 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH12 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH13 : (FruitHeapDown candidate i )) (PreH14 : (FruitHeapRemove before candidate minimum )),
  (FruitHeapDown ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) (((1 * 2 ) - 1 )) (weight) (((@replace_Znth Z) ((1 - 1 )) ((Znth ((1 * 2 ) - 1 ) stored 0)) (stored)))))) (1 * 2 ) )
.

Definition heap_pop_return_wit_1 :=
(
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((i * 2 ) >= size)) (PreH2 : (1 <= size)) (PreH3 : (size <= 10000)) (PreH4 : (1 <= i)) (PreH5 : (i <= size)) (PreH6 : (i < size)) (PreH7 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH8 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH9 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH10 : (FruitHeapDown candidate i )) (PreH11 : (FruitHeapRemove before candidate minimum )),
  (IntArray.seg heap 1 (size + 1 ) ((@replace_Znth Z) ((i - 1 )) (weight) (stored)) )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  EX (after: (@list Z)) ,
  “ (FruitHeap after ) ”
  &&  “ (FruitHeapRemove before after minimum ) ”
  &&  (IntArray.seg heap 1 size after )
  **  (IntArray.undef_seg heap size 10001 )
) \/
(
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((i * 2 ) >= size)) (PreH2 : (1 <= size)) (PreH3 : (size <= 10000)) (PreH4 : (1 <= i)) (PreH5 : (i <= size)) (PreH6 : (i < size)) (PreH7 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH8 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH9 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH10 : (FruitHeapDown candidate i )) (PreH11 : (FruitHeapRemove before candidate minimum )),
  (IntArray.seg heap 1 (size + 1 ) ((@replace_Znth Z) ((i - 1 )) (weight) (stored)) )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  EX (after: (@list Z)) ,
  “ (FruitHeap after ) ”
  &&  “ (FruitHeapRemove before after minimum ) ”
  &&  (IntArray.seg heap 1 size after )
  **  (IntArray.undef_seg heap size 10001 )
).

Definition heap_pop_return_wit_2 :=
(
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((i * 2 ) >= size)) (PreH2 : (1 <= size)) (PreH3 : (size <= 10000)) (PreH4 : (1 <= i)) (PreH5 : (i <= size)) (PreH6 : (i = 1)) (PreH7 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH8 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH9 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH10 : (FruitHeapDown candidate i )) (PreH11 : (FruitHeapRemove before candidate minimum )),
  (IntArray.seg heap 1 (size + 1 ) ((@replace_Znth Z) ((i - 1 )) (weight) (stored)) )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  EX (after: (@list Z)) ,
  “ (FruitHeap after ) ”
  &&  “ (FruitHeapRemove before after minimum ) ”
  &&  (IntArray.seg heap 1 size after )
  **  (IntArray.undef_seg heap size 10001 )
) \/
(
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((i * 2 ) >= size)) (PreH2 : (1 <= size)) (PreH3 : (size <= 10000)) (PreH4 : (1 <= i)) (PreH5 : (i <= size)) (PreH6 : (i = 1)) (PreH7 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH8 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH9 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH10 : (FruitHeapDown candidate i )) (PreH11 : (FruitHeapRemove before candidate minimum )),
  (IntArray.seg heap 1 (size + 1 ) ((@replace_Znth Z) ((i - 1 )) (weight) (stored)) )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  EX (after: (@list Z)) ,
  “ (FruitHeap after ) ”
  &&  “ (FruitHeapRemove before after minimum ) ”
  &&  (IntArray.seg heap 1 size after )
  **  (IntArray.undef_seg heap size 10001 )
).

Definition heap_pop_return_wit_3 :=
(
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) >= weight)) (PreH2 : ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) < (Znth ((i * 2 ) - 1 ) stored 0))) (PreH3 : (((i * 2 ) + 1 ) < size)) (PreH4 : ((i * 2 ) < size)) (PreH5 : (1 <= size)) (PreH6 : (size <= 10000)) (PreH7 : (1 <= i)) (PreH8 : (i <= size)) (PreH9 : (i < size)) (PreH10 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH11 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH12 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH13 : (FruitHeapDown candidate i )) (PreH14 : (FruitHeapRemove before candidate minimum )),
  (IntArray.seg heap 1 (size + 1 ) ((@replace_Znth Z) ((i - 1 )) (weight) (stored)) )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  EX (after: (@list Z)) ,
  “ (FruitHeap after ) ”
  &&  “ (FruitHeapRemove before after minimum ) ”
  &&  (IntArray.seg heap 1 size after )
  **  (IntArray.undef_seg heap size 10001 )
) \/
(
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) >= weight)) (PreH2 : ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) < (Znth ((i * 2 ) - 1 ) stored 0))) (PreH3 : (((i * 2 ) + 1 ) < size)) (PreH4 : ((i * 2 ) < size)) (PreH5 : (1 <= size)) (PreH6 : (size <= 10000)) (PreH7 : (1 <= i)) (PreH8 : (i <= size)) (PreH9 : (i < size)) (PreH10 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH11 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH12 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH13 : (FruitHeapDown candidate i )) (PreH14 : (FruitHeapRemove before candidate minimum )),
  (IntArray.seg heap 1 (size + 1 ) ((@replace_Znth Z) ((i - 1 )) (weight) (stored)) )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  EX (after: (@list Z)) ,
  “ (FruitHeap after ) ”
  &&  “ (FruitHeapRemove before after minimum ) ”
  &&  (IntArray.seg heap 1 size after )
  **  (IntArray.undef_seg heap size 10001 )
).

Definition heap_pop_return_wit_4 :=
(
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) >= weight)) (PreH2 : ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) < (Znth ((i * 2 ) - 1 ) stored 0))) (PreH3 : (((i * 2 ) + 1 ) < size)) (PreH4 : ((i * 2 ) < size)) (PreH5 : (1 <= size)) (PreH6 : (size <= 10000)) (PreH7 : (1 <= i)) (PreH8 : (i <= size)) (PreH9 : (i = 1)) (PreH10 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH11 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH12 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH13 : (FruitHeapDown candidate i )) (PreH14 : (FruitHeapRemove before candidate minimum )),
  (IntArray.seg heap 1 (size + 1 ) ((@replace_Znth Z) ((i - 1 )) (weight) (stored)) )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  EX (after: (@list Z)) ,
  “ (FruitHeap after ) ”
  &&  “ (FruitHeapRemove before after minimum ) ”
  &&  (IntArray.seg heap 1 size after )
  **  (IntArray.undef_seg heap size 10001 )
) \/
(
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) >= weight)) (PreH2 : ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) < (Znth ((i * 2 ) - 1 ) stored 0))) (PreH3 : (((i * 2 ) + 1 ) < size)) (PreH4 : ((i * 2 ) < size)) (PreH5 : (1 <= size)) (PreH6 : (size <= 10000)) (PreH7 : (1 <= i)) (PreH8 : (i <= size)) (PreH9 : (i = 1)) (PreH10 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH11 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH12 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH13 : (FruitHeapDown candidate i )) (PreH14 : (FruitHeapRemove before candidate minimum )),
  (IntArray.seg heap 1 (size + 1 ) ((@replace_Znth Z) ((i - 1 )) (weight) (stored)) )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  EX (after: (@list Z)) ,
  “ (FruitHeap after ) ”
  &&  “ (FruitHeapRemove before after minimum ) ”
  &&  (IntArray.seg heap 1 size after )
  **  (IntArray.undef_seg heap size 10001 )
).

Definition heap_pop_return_wit_5 :=
(
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((Znth ((i * 2 ) - 1 ) stored 0) >= weight)) (PreH2 : (((i * 2 ) + 1 ) >= size)) (PreH3 : ((i * 2 ) < size)) (PreH4 : (1 <= size)) (PreH5 : (size <= 10000)) (PreH6 : (1 <= i)) (PreH7 : (i <= size)) (PreH8 : (i = 1)) (PreH9 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH10 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH11 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH12 : (FruitHeapDown candidate i )) (PreH13 : (FruitHeapRemove before candidate minimum )),
  (IntArray.seg heap 1 (size + 1 ) ((@replace_Znth Z) ((i - 1 )) (weight) (stored)) )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  EX (after: (@list Z)) ,
  “ (FruitHeap after ) ”
  &&  “ (FruitHeapRemove before after minimum ) ”
  &&  (IntArray.seg heap 1 size after )
  **  (IntArray.undef_seg heap size 10001 )
) \/
(
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((Znth ((i * 2 ) - 1 ) stored 0) >= weight)) (PreH2 : (((i * 2 ) + 1 ) >= size)) (PreH3 : ((i * 2 ) < size)) (PreH4 : (1 <= size)) (PreH5 : (size <= 10000)) (PreH6 : (1 <= i)) (PreH7 : (i <= size)) (PreH8 : (i = 1)) (PreH9 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH10 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH11 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH12 : (FruitHeapDown candidate i )) (PreH13 : (FruitHeapRemove before candidate minimum )),
  (IntArray.seg heap 1 (size + 1 ) ((@replace_Znth Z) ((i - 1 )) (weight) (stored)) )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  EX (after: (@list Z)) ,
  “ (FruitHeap after ) ”
  &&  “ (FruitHeapRemove before after minimum ) ”
  &&  (IntArray.seg heap 1 size after )
  **  (IntArray.undef_seg heap size 10001 )
).

Definition heap_pop_return_wit_6 :=
(
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((Znth ((i * 2 ) - 1 ) stored 0) >= weight)) (PreH2 : (((i * 2 ) + 1 ) >= size)) (PreH3 : ((i * 2 ) < size)) (PreH4 : (1 <= size)) (PreH5 : (size <= 10000)) (PreH6 : (1 <= i)) (PreH7 : (i <= size)) (PreH8 : (i < size)) (PreH9 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH10 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH11 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH12 : (FruitHeapDown candidate i )) (PreH13 : (FruitHeapRemove before candidate minimum )),
  (IntArray.seg heap 1 (size + 1 ) ((@replace_Znth Z) ((i - 1 )) (weight) (stored)) )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  EX (after: (@list Z)) ,
  “ (FruitHeap after ) ”
  &&  “ (FruitHeapRemove before after minimum ) ”
  &&  (IntArray.seg heap 1 size after )
  **  (IntArray.undef_seg heap size 10001 )
) \/
(
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((Znth ((i * 2 ) - 1 ) stored 0) >= weight)) (PreH2 : (((i * 2 ) + 1 ) >= size)) (PreH3 : ((i * 2 ) < size)) (PreH4 : (1 <= size)) (PreH5 : (size <= 10000)) (PreH6 : (1 <= i)) (PreH7 : (i <= size)) (PreH8 : (i < size)) (PreH9 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH10 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH11 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH12 : (FruitHeapDown candidate i )) (PreH13 : (FruitHeapRemove before candidate minimum )),
  (IntArray.seg heap 1 (size + 1 ) ((@replace_Znth Z) ((i - 1 )) (weight) (stored)) )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  EX (after: (@list Z)) ,
  “ (FruitHeap after ) ”
  &&  “ (FruitHeapRemove before after minimum ) ”
  &&  (IntArray.seg heap 1 size after )
  **  (IntArray.undef_seg heap size 10001 )
).

Definition heap_pop_return_wit_7 :=
(
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((Znth ((i * 2 ) - 1 ) stored 0) >= weight)) (PreH2 : ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) >= (Znth ((i * 2 ) - 1 ) stored 0))) (PreH3 : (((i * 2 ) + 1 ) < size)) (PreH4 : ((i * 2 ) < size)) (PreH5 : (1 <= size)) (PreH6 : (size <= 10000)) (PreH7 : (1 <= i)) (PreH8 : (i <= size)) (PreH9 : (i < size)) (PreH10 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH11 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH12 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH13 : (FruitHeapDown candidate i )) (PreH14 : (FruitHeapRemove before candidate minimum )),
  (IntArray.seg heap 1 (size + 1 ) ((@replace_Znth Z) ((i - 1 )) (weight) (stored)) )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  EX (after: (@list Z)) ,
  “ (FruitHeap after ) ”
  &&  “ (FruitHeapRemove before after minimum ) ”
  &&  (IntArray.seg heap 1 size after )
  **  (IntArray.undef_seg heap size 10001 )
) \/
(
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((Znth ((i * 2 ) - 1 ) stored 0) >= weight)) (PreH2 : ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) >= (Znth ((i * 2 ) - 1 ) stored 0))) (PreH3 : (((i * 2 ) + 1 ) < size)) (PreH4 : ((i * 2 ) < size)) (PreH5 : (1 <= size)) (PreH6 : (size <= 10000)) (PreH7 : (1 <= i)) (PreH8 : (i <= size)) (PreH9 : (i < size)) (PreH10 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH11 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH12 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH13 : (FruitHeapDown candidate i )) (PreH14 : (FruitHeapRemove before candidate minimum )),
  (IntArray.seg heap 1 (size + 1 ) ((@replace_Znth Z) ((i - 1 )) (weight) (stored)) )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  EX (after: (@list Z)) ,
  “ (FruitHeap after ) ”
  &&  “ (FruitHeapRemove before after minimum ) ”
  &&  (IntArray.seg heap 1 size after )
  **  (IntArray.undef_seg heap size 10001 )
).

Definition heap_pop_return_wit_8 :=
(
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((Znth ((i * 2 ) - 1 ) stored 0) >= weight)) (PreH2 : ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) >= (Znth ((i * 2 ) - 1 ) stored 0))) (PreH3 : (((i * 2 ) + 1 ) < size)) (PreH4 : ((i * 2 ) < size)) (PreH5 : (1 <= size)) (PreH6 : (size <= 10000)) (PreH7 : (1 <= i)) (PreH8 : (i <= size)) (PreH9 : (i = 1)) (PreH10 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH11 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH12 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH13 : (FruitHeapDown candidate i )) (PreH14 : (FruitHeapRemove before candidate minimum )),
  (IntArray.seg heap 1 (size + 1 ) ((@replace_Znth Z) ((i - 1 )) (weight) (stored)) )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  EX (after: (@list Z)) ,
  “ (FruitHeap after ) ”
  &&  “ (FruitHeapRemove before after minimum ) ”
  &&  (IntArray.seg heap 1 size after )
  **  (IntArray.undef_seg heap size 10001 )
) \/
(
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((Znth ((i * 2 ) - 1 ) stored 0) >= weight)) (PreH2 : ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) >= (Znth ((i * 2 ) - 1 ) stored 0))) (PreH3 : (((i * 2 ) + 1 ) < size)) (PreH4 : ((i * 2 ) < size)) (PreH5 : (1 <= size)) (PreH6 : (size <= 10000)) (PreH7 : (1 <= i)) (PreH8 : (i <= size)) (PreH9 : (i = 1)) (PreH10 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH11 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH12 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH13 : (FruitHeapDown candidate i )) (PreH14 : (FruitHeapRemove before candidate minimum )),
  (IntArray.seg heap 1 (size + 1 ) ((@replace_Znth Z) ((i - 1 )) (weight) (stored)) )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  EX (after: (@list Z)) ,
  “ (FruitHeap after ) ”
  &&  “ (FruitHeapRemove before after minimum ) ”
  &&  (IntArray.seg heap 1 size after )
  **  (IntArray.undef_seg heap size 10001 )
).

Definition heap_pop_partial_solve_wit_1 :=
forall (before: (@list Z)) (end_: Z) (heap: Z) (size: Z)  (PreH1 : (1 <= size)) (PreH2 : (size <= 10000)) (PreH3 : (end_ = (size + 1 ))) (PreH4 : (FruitHeap before )),
  (IntArray.seg heap 1 end_ before )
  **  (IntArray.undef_seg heap end_ 10001 )
|--
  “ (1 <= size) ”
  &&  “ (size <= 10000) ”
  &&  “ (end_ = (size + 1 )) ”
  &&  “ (FruitHeap before ) ”
  &&  (((heap + (1 * sizeof(INT)))) # Int  |-> (Znth (1 - 1 ) before 0))
  **  (IntArray.missing_i heap 1 1 end_ before )
  **  (IntArray.undef_seg heap end_ 10001 )
.

Definition heap_pop_partial_solve_wit_2 :=
forall (before: (@list Z)) (end_: Z) (heap: Z) (size: Z)  (PreH1 : (1 <= size)) (PreH2 : (size <= 10000)) (PreH3 : (end_ = (size + 1 ))) (PreH4 : (FruitHeap before )),
  (IntArray.seg heap 1 end_ before )
  **  (IntArray.undef_seg heap end_ 10001 )
|--
  “ (1 <= size) ”
  &&  “ (size <= 10000) ”
  &&  “ (end_ = (size + 1 )) ”
  &&  “ (FruitHeap before ) ”
  &&  (((heap + (size * sizeof(INT)))) # Int  |-> (Znth (size - 1 ) before 0))
  **  (IntArray.missing_i heap size 1 end_ before )
  **  (IntArray.undef_seg heap end_ 10001 )
.

Definition heap_pop_partial_solve_wit_3 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : (((i * 2 ) + 1 ) < size)) (PreH2 : ((i * 2 ) < size)) (PreH3 : (1 <= size)) (PreH4 : (size <= 10000)) (PreH5 : (1 <= i)) (PreH6 : (i <= size)) (PreH7 : (i = 1)) (PreH8 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH9 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH10 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH11 : (FruitHeapDown candidate i )) (PreH12 : (FruitHeapRemove before candidate minimum )),
  (IntArray.seg heap 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  “ (((i * 2 ) + 1 ) < size) ”
  &&  “ ((i * 2 ) < size) ”
  &&  “ (1 <= size) ”
  &&  “ (size <= 10000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= size) ”
  &&  “ (i = 1) ”
  &&  “ (minimum = ((@Znth Z) (0) (before) (0))) ”
  &&  “ (weight = ((@Znth Z) ((size - 1 )) (before) (0))) ”
  &&  “ (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored))))) ”
  &&  “ (FruitHeapDown candidate i ) ”
  &&  “ (FruitHeapRemove before candidate minimum ) ”
  &&  (((heap + (((i * 2 ) + 1 ) * sizeof(INT)))) # Int  |-> (Znth (((i * 2 ) + 1 ) - 1 ) stored 0))
  **  (IntArray.missing_i heap ((i * 2 ) + 1 ) 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
.

Definition heap_pop_partial_solve_wit_4 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : (((i * 2 ) + 1 ) < size)) (PreH2 : ((i * 2 ) < size)) (PreH3 : (1 <= size)) (PreH4 : (size <= 10000)) (PreH5 : (1 <= i)) (PreH6 : (i <= size)) (PreH7 : (i < size)) (PreH8 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH9 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH10 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH11 : (FruitHeapDown candidate i )) (PreH12 : (FruitHeapRemove before candidate minimum )),
  (IntArray.seg heap 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  “ (((i * 2 ) + 1 ) < size) ”
  &&  “ ((i * 2 ) < size) ”
  &&  “ (1 <= size) ”
  &&  “ (size <= 10000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= size) ”
  &&  “ (i < size) ”
  &&  “ (minimum = ((@Znth Z) (0) (before) (0))) ”
  &&  “ (weight = ((@Znth Z) ((size - 1 )) (before) (0))) ”
  &&  “ (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored))))) ”
  &&  “ (FruitHeapDown candidate i ) ”
  &&  “ (FruitHeapRemove before candidate minimum ) ”
  &&  (((heap + (((i * 2 ) + 1 ) * sizeof(INT)))) # Int  |-> (Znth (((i * 2 ) + 1 ) - 1 ) stored 0))
  **  (IntArray.missing_i heap ((i * 2 ) + 1 ) 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
.

Definition heap_pop_partial_solve_wit_5 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : (((i * 2 ) + 1 ) < size)) (PreH2 : ((i * 2 ) < size)) (PreH3 : (1 <= size)) (PreH4 : (size <= 10000)) (PreH5 : (1 <= i)) (PreH6 : (i <= size)) (PreH7 : (i = 1)) (PreH8 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH9 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH10 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH11 : (FruitHeapDown candidate i )) (PreH12 : (FruitHeapRemove before candidate minimum )),
  (IntArray.seg heap 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  “ (((i * 2 ) + 1 ) < size) ”
  &&  “ ((i * 2 ) < size) ”
  &&  “ (1 <= size) ”
  &&  “ (size <= 10000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= size) ”
  &&  “ (i = 1) ”
  &&  “ (minimum = ((@Znth Z) (0) (before) (0))) ”
  &&  “ (weight = ((@Znth Z) ((size - 1 )) (before) (0))) ”
  &&  “ (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored))))) ”
  &&  “ (FruitHeapDown candidate i ) ”
  &&  “ (FruitHeapRemove before candidate minimum ) ”
  &&  (((heap + ((i * 2 ) * sizeof(INT)))) # Int  |-> (Znth ((i * 2 ) - 1 ) stored 0))
  **  (IntArray.missing_i heap (i * 2 ) 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
.

Definition heap_pop_partial_solve_wit_6 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : (((i * 2 ) + 1 ) < size)) (PreH2 : ((i * 2 ) < size)) (PreH3 : (1 <= size)) (PreH4 : (size <= 10000)) (PreH5 : (1 <= i)) (PreH6 : (i <= size)) (PreH7 : (i < size)) (PreH8 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH9 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH10 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH11 : (FruitHeapDown candidate i )) (PreH12 : (FruitHeapRemove before candidate minimum )),
  (IntArray.seg heap 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  “ (((i * 2 ) + 1 ) < size) ”
  &&  “ ((i * 2 ) < size) ”
  &&  “ (1 <= size) ”
  &&  “ (size <= 10000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= size) ”
  &&  “ (i < size) ”
  &&  “ (minimum = ((@Znth Z) (0) (before) (0))) ”
  &&  “ (weight = ((@Znth Z) ((size - 1 )) (before) (0))) ”
  &&  “ (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored))))) ”
  &&  “ (FruitHeapDown candidate i ) ”
  &&  “ (FruitHeapRemove before candidate minimum ) ”
  &&  (((heap + ((i * 2 ) * sizeof(INT)))) # Int  |-> (Znth ((i * 2 ) - 1 ) stored 0))
  **  (IntArray.missing_i heap (i * 2 ) 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
.

Definition heap_pop_partial_solve_wit_7 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) < (Znth ((i * 2 ) - 1 ) stored 0))) (PreH2 : (((i * 2 ) + 1 ) < size)) (PreH3 : ((i * 2 ) < size)) (PreH4 : (1 <= size)) (PreH5 : (size <= 10000)) (PreH6 : (1 <= i)) (PreH7 : (i <= size)) (PreH8 : (i < size)) (PreH9 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH10 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH11 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH12 : (FruitHeapDown candidate i )) (PreH13 : (FruitHeapRemove before candidate minimum )),
  (IntArray.seg heap 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  “ ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) < (Znth ((i * 2 ) - 1 ) stored 0)) ”
  &&  “ (((i * 2 ) + 1 ) < size) ”
  &&  “ ((i * 2 ) < size) ”
  &&  “ (1 <= size) ”
  &&  “ (size <= 10000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= size) ”
  &&  “ (i < size) ”
  &&  “ (minimum = ((@Znth Z) (0) (before) (0))) ”
  &&  “ (weight = ((@Znth Z) ((size - 1 )) (before) (0))) ”
  &&  “ (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored))))) ”
  &&  “ (FruitHeapDown candidate i ) ”
  &&  “ (FruitHeapRemove before candidate minimum ) ”
  &&  (((heap + (((i * 2 ) + 1 ) * sizeof(INT)))) # Int  |-> (Znth (((i * 2 ) + 1 ) - 1 ) stored 0))
  **  (IntArray.missing_i heap ((i * 2 ) + 1 ) 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
.

Definition heap_pop_partial_solve_wit_8 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) < (Znth ((i * 2 ) - 1 ) stored 0))) (PreH2 : (((i * 2 ) + 1 ) < size)) (PreH3 : ((i * 2 ) < size)) (PreH4 : (1 <= size)) (PreH5 : (size <= 10000)) (PreH6 : (1 <= i)) (PreH7 : (i <= size)) (PreH8 : (i = 1)) (PreH9 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH10 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH11 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH12 : (FruitHeapDown candidate i )) (PreH13 : (FruitHeapRemove before candidate minimum )),
  (IntArray.seg heap 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  “ ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) < (Znth ((i * 2 ) - 1 ) stored 0)) ”
  &&  “ (((i * 2 ) + 1 ) < size) ”
  &&  “ ((i * 2 ) < size) ”
  &&  “ (1 <= size) ”
  &&  “ (size <= 10000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= size) ”
  &&  “ (i = 1) ”
  &&  “ (minimum = ((@Znth Z) (0) (before) (0))) ”
  &&  “ (weight = ((@Znth Z) ((size - 1 )) (before) (0))) ”
  &&  “ (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored))))) ”
  &&  “ (FruitHeapDown candidate i ) ”
  &&  “ (FruitHeapRemove before candidate minimum ) ”
  &&  (((heap + (((i * 2 ) + 1 ) * sizeof(INT)))) # Int  |-> (Znth (((i * 2 ) + 1 ) - 1 ) stored 0))
  **  (IntArray.missing_i heap ((i * 2 ) + 1 ) 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
.

Definition heap_pop_partial_solve_wit_9 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : (((i * 2 ) + 1 ) >= size)) (PreH2 : ((i * 2 ) < size)) (PreH3 : (1 <= size)) (PreH4 : (size <= 10000)) (PreH5 : (1 <= i)) (PreH6 : (i <= size)) (PreH7 : (i = 1)) (PreH8 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH9 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH10 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH11 : (FruitHeapDown candidate i )) (PreH12 : (FruitHeapRemove before candidate minimum )),
  (IntArray.seg heap 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  “ (((i * 2 ) + 1 ) >= size) ”
  &&  “ ((i * 2 ) < size) ”
  &&  “ (1 <= size) ”
  &&  “ (size <= 10000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= size) ”
  &&  “ (i = 1) ”
  &&  “ (minimum = ((@Znth Z) (0) (before) (0))) ”
  &&  “ (weight = ((@Znth Z) ((size - 1 )) (before) (0))) ”
  &&  “ (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored))))) ”
  &&  “ (FruitHeapDown candidate i ) ”
  &&  “ (FruitHeapRemove before candidate minimum ) ”
  &&  (((heap + ((i * 2 ) * sizeof(INT)))) # Int  |-> (Znth ((i * 2 ) - 1 ) stored 0))
  **  (IntArray.missing_i heap (i * 2 ) 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
.

Definition heap_pop_partial_solve_wit_10 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : (((i * 2 ) + 1 ) >= size)) (PreH2 : ((i * 2 ) < size)) (PreH3 : (1 <= size)) (PreH4 : (size <= 10000)) (PreH5 : (1 <= i)) (PreH6 : (i <= size)) (PreH7 : (i < size)) (PreH8 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH9 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH10 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH11 : (FruitHeapDown candidate i )) (PreH12 : (FruitHeapRemove before candidate minimum )),
  (IntArray.seg heap 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  “ (((i * 2 ) + 1 ) >= size) ”
  &&  “ ((i * 2 ) < size) ”
  &&  “ (1 <= size) ”
  &&  “ (size <= 10000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= size) ”
  &&  “ (i < size) ”
  &&  “ (minimum = ((@Znth Z) (0) (before) (0))) ”
  &&  “ (weight = ((@Znth Z) ((size - 1 )) (before) (0))) ”
  &&  “ (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored))))) ”
  &&  “ (FruitHeapDown candidate i ) ”
  &&  “ (FruitHeapRemove before candidate minimum ) ”
  &&  (((heap + ((i * 2 ) * sizeof(INT)))) # Int  |-> (Znth ((i * 2 ) - 1 ) stored 0))
  **  (IntArray.missing_i heap (i * 2 ) 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
.

Definition heap_pop_partial_solve_wit_11 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) >= (Znth ((i * 2 ) - 1 ) stored 0))) (PreH2 : (((i * 2 ) + 1 ) < size)) (PreH3 : ((i * 2 ) < size)) (PreH4 : (1 <= size)) (PreH5 : (size <= 10000)) (PreH6 : (1 <= i)) (PreH7 : (i <= size)) (PreH8 : (i < size)) (PreH9 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH10 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH11 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH12 : (FruitHeapDown candidate i )) (PreH13 : (FruitHeapRemove before candidate minimum )),
  (IntArray.seg heap 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  “ ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) >= (Znth ((i * 2 ) - 1 ) stored 0)) ”
  &&  “ (((i * 2 ) + 1 ) < size) ”
  &&  “ ((i * 2 ) < size) ”
  &&  “ (1 <= size) ”
  &&  “ (size <= 10000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= size) ”
  &&  “ (i < size) ”
  &&  “ (minimum = ((@Znth Z) (0) (before) (0))) ”
  &&  “ (weight = ((@Znth Z) ((size - 1 )) (before) (0))) ”
  &&  “ (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored))))) ”
  &&  “ (FruitHeapDown candidate i ) ”
  &&  “ (FruitHeapRemove before candidate minimum ) ”
  &&  (((heap + ((i * 2 ) * sizeof(INT)))) # Int  |-> (Znth ((i * 2 ) - 1 ) stored 0))
  **  (IntArray.missing_i heap (i * 2 ) 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
.

Definition heap_pop_partial_solve_wit_12 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) >= (Znth ((i * 2 ) - 1 ) stored 0))) (PreH2 : (((i * 2 ) + 1 ) < size)) (PreH3 : ((i * 2 ) < size)) (PreH4 : (1 <= size)) (PreH5 : (size <= 10000)) (PreH6 : (1 <= i)) (PreH7 : (i <= size)) (PreH8 : (i = 1)) (PreH9 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH10 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH11 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH12 : (FruitHeapDown candidate i )) (PreH13 : (FruitHeapRemove before candidate minimum )),
  (IntArray.seg heap 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  “ ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) >= (Znth ((i * 2 ) - 1 ) stored 0)) ”
  &&  “ (((i * 2 ) + 1 ) < size) ”
  &&  “ ((i * 2 ) < size) ”
  &&  “ (1 <= size) ”
  &&  “ (size <= 10000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= size) ”
  &&  “ (i = 1) ”
  &&  “ (minimum = ((@Znth Z) (0) (before) (0))) ”
  &&  “ (weight = ((@Znth Z) ((size - 1 )) (before) (0))) ”
  &&  “ (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored))))) ”
  &&  “ (FruitHeapDown candidate i ) ”
  &&  “ (FruitHeapRemove before candidate minimum ) ”
  &&  (((heap + ((i * 2 ) * sizeof(INT)))) # Int  |-> (Znth ((i * 2 ) - 1 ) stored 0))
  **  (IntArray.missing_i heap (i * 2 ) 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
.

Definition heap_pop_partial_solve_wit_13 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) < weight)) (PreH2 : ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) < (Znth ((i * 2 ) - 1 ) stored 0))) (PreH3 : (((i * 2 ) + 1 ) < size)) (PreH4 : ((i * 2 ) < size)) (PreH5 : (1 <= size)) (PreH6 : (size <= 10000)) (PreH7 : (1 <= i)) (PreH8 : (i <= size)) (PreH9 : (i < size)) (PreH10 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH11 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH12 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH13 : (FruitHeapDown candidate i )) (PreH14 : (FruitHeapRemove before candidate minimum )),
  (IntArray.seg heap 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  “ ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) < weight) ”
  &&  “ ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) < (Znth ((i * 2 ) - 1 ) stored 0)) ”
  &&  “ (((i * 2 ) + 1 ) < size) ”
  &&  “ ((i * 2 ) < size) ”
  &&  “ (1 <= size) ”
  &&  “ (size <= 10000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= size) ”
  &&  “ (i < size) ”
  &&  “ (minimum = ((@Znth Z) (0) (before) (0))) ”
  &&  “ (weight = ((@Znth Z) ((size - 1 )) (before) (0))) ”
  &&  “ (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored))))) ”
  &&  “ (FruitHeapDown candidate i ) ”
  &&  “ (FruitHeapRemove before candidate minimum ) ”
  &&  (((heap + (((i * 2 ) + 1 ) * sizeof(INT)))) # Int  |-> (Znth (((i * 2 ) + 1 ) - 1 ) stored 0))
  **  (IntArray.missing_i heap ((i * 2 ) + 1 ) 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
.

Definition heap_pop_partial_solve_wit_14 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) < weight)) (PreH2 : ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) < (Znth ((i * 2 ) - 1 ) stored 0))) (PreH3 : (((i * 2 ) + 1 ) < size)) (PreH4 : ((i * 2 ) < size)) (PreH5 : (1 <= size)) (PreH6 : (size <= 10000)) (PreH7 : (1 <= i)) (PreH8 : (i <= size)) (PreH9 : (i < size)) (PreH10 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH11 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH12 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH13 : (FruitHeapDown candidate i )) (PreH14 : (FruitHeapRemove before candidate minimum )),
  (IntArray.seg heap 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  “ ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) < weight) ”
  &&  “ ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) < (Znth ((i * 2 ) - 1 ) stored 0)) ”
  &&  “ (((i * 2 ) + 1 ) < size) ”
  &&  “ ((i * 2 ) < size) ”
  &&  “ (1 <= size) ”
  &&  “ (size <= 10000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= size) ”
  &&  “ (i < size) ”
  &&  “ (minimum = ((@Znth Z) (0) (before) (0))) ”
  &&  “ (weight = ((@Znth Z) ((size - 1 )) (before) (0))) ”
  &&  “ (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored))))) ”
  &&  “ (FruitHeapDown candidate i ) ”
  &&  “ (FruitHeapRemove before candidate minimum ) ”
  &&  (((heap + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i heap i 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
.

Definition heap_pop_partial_solve_wit_15 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) < weight)) (PreH2 : ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) < (Znth ((i * 2 ) - 1 ) stored 0))) (PreH3 : (((i * 2 ) + 1 ) < size)) (PreH4 : ((i * 2 ) < size)) (PreH5 : (1 <= size)) (PreH6 : (size <= 10000)) (PreH7 : (1 <= i)) (PreH8 : (i <= size)) (PreH9 : (i = 1)) (PreH10 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH11 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH12 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH13 : (FruitHeapDown candidate i )) (PreH14 : (FruitHeapRemove before candidate minimum )),
  (IntArray.seg heap 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  “ ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) < weight) ”
  &&  “ ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) < (Znth ((i * 2 ) - 1 ) stored 0)) ”
  &&  “ (((i * 2 ) + 1 ) < size) ”
  &&  “ ((i * 2 ) < size) ”
  &&  “ (1 <= size) ”
  &&  “ (size <= 10000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= size) ”
  &&  “ (i = 1) ”
  &&  “ (minimum = ((@Znth Z) (0) (before) (0))) ”
  &&  “ (weight = ((@Znth Z) ((size - 1 )) (before) (0))) ”
  &&  “ (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored))))) ”
  &&  “ (FruitHeapDown candidate i ) ”
  &&  “ (FruitHeapRemove before candidate minimum ) ”
  &&  (((heap + (((i * 2 ) + 1 ) * sizeof(INT)))) # Int  |-> (Znth (((i * 2 ) + 1 ) - 1 ) stored 0))
  **  (IntArray.missing_i heap ((i * 2 ) + 1 ) 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
.

Definition heap_pop_partial_solve_wit_16 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) < weight)) (PreH2 : ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) < (Znth ((i * 2 ) - 1 ) stored 0))) (PreH3 : (((i * 2 ) + 1 ) < size)) (PreH4 : ((i * 2 ) < size)) (PreH5 : (1 <= size)) (PreH6 : (size <= 10000)) (PreH7 : (1 <= i)) (PreH8 : (i <= size)) (PreH9 : (i = 1)) (PreH10 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH11 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH12 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH13 : (FruitHeapDown candidate i )) (PreH14 : (FruitHeapRemove before candidate minimum )),
  (IntArray.seg heap 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  “ ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) < weight) ”
  &&  “ ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) < (Znth ((i * 2 ) - 1 ) stored 0)) ”
  &&  “ (((i * 2 ) + 1 ) < size) ”
  &&  “ ((i * 2 ) < size) ”
  &&  “ (1 <= size) ”
  &&  “ (size <= 10000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= size) ”
  &&  “ (i = 1) ”
  &&  “ (minimum = ((@Znth Z) (0) (before) (0))) ”
  &&  “ (weight = ((@Znth Z) ((size - 1 )) (before) (0))) ”
  &&  “ (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored))))) ”
  &&  “ (FruitHeapDown candidate i ) ”
  &&  “ (FruitHeapRemove before candidate minimum ) ”
  &&  (((heap + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i heap i 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
.

Definition heap_pop_partial_solve_wit_17 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((Znth ((i * 2 ) - 1 ) stored 0) < weight)) (PreH2 : (((i * 2 ) + 1 ) >= size)) (PreH3 : ((i * 2 ) < size)) (PreH4 : (1 <= size)) (PreH5 : (size <= 10000)) (PreH6 : (1 <= i)) (PreH7 : (i <= size)) (PreH8 : (i = 1)) (PreH9 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH10 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH11 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH12 : (FruitHeapDown candidate i )) (PreH13 : (FruitHeapRemove before candidate minimum )),
  (IntArray.seg heap 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  “ ((Znth ((i * 2 ) - 1 ) stored 0) < weight) ”
  &&  “ (((i * 2 ) + 1 ) >= size) ”
  &&  “ ((i * 2 ) < size) ”
  &&  “ (1 <= size) ”
  &&  “ (size <= 10000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= size) ”
  &&  “ (i = 1) ”
  &&  “ (minimum = ((@Znth Z) (0) (before) (0))) ”
  &&  “ (weight = ((@Znth Z) ((size - 1 )) (before) (0))) ”
  &&  “ (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored))))) ”
  &&  “ (FruitHeapDown candidate i ) ”
  &&  “ (FruitHeapRemove before candidate minimum ) ”
  &&  (((heap + ((i * 2 ) * sizeof(INT)))) # Int  |-> (Znth ((i * 2 ) - 1 ) stored 0))
  **  (IntArray.missing_i heap (i * 2 ) 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
.

Definition heap_pop_partial_solve_wit_18 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((Znth ((i * 2 ) - 1 ) stored 0) < weight)) (PreH2 : (((i * 2 ) + 1 ) >= size)) (PreH3 : ((i * 2 ) < size)) (PreH4 : (1 <= size)) (PreH5 : (size <= 10000)) (PreH6 : (1 <= i)) (PreH7 : (i <= size)) (PreH8 : (i = 1)) (PreH9 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH10 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH11 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH12 : (FruitHeapDown candidate i )) (PreH13 : (FruitHeapRemove before candidate minimum )),
  (IntArray.seg heap 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  “ ((Znth ((i * 2 ) - 1 ) stored 0) < weight) ”
  &&  “ (((i * 2 ) + 1 ) >= size) ”
  &&  “ ((i * 2 ) < size) ”
  &&  “ (1 <= size) ”
  &&  “ (size <= 10000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= size) ”
  &&  “ (i = 1) ”
  &&  “ (minimum = ((@Znth Z) (0) (before) (0))) ”
  &&  “ (weight = ((@Znth Z) ((size - 1 )) (before) (0))) ”
  &&  “ (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored))))) ”
  &&  “ (FruitHeapDown candidate i ) ”
  &&  “ (FruitHeapRemove before candidate minimum ) ”
  &&  (((heap + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i heap i 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
.

Definition heap_pop_partial_solve_wit_19 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((Znth ((i * 2 ) - 1 ) stored 0) < weight)) (PreH2 : (((i * 2 ) + 1 ) >= size)) (PreH3 : ((i * 2 ) < size)) (PreH4 : (1 <= size)) (PreH5 : (size <= 10000)) (PreH6 : (1 <= i)) (PreH7 : (i <= size)) (PreH8 : (i < size)) (PreH9 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH10 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH11 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH12 : (FruitHeapDown candidate i )) (PreH13 : (FruitHeapRemove before candidate minimum )),
  (IntArray.seg heap 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  “ ((Znth ((i * 2 ) - 1 ) stored 0) < weight) ”
  &&  “ (((i * 2 ) + 1 ) >= size) ”
  &&  “ ((i * 2 ) < size) ”
  &&  “ (1 <= size) ”
  &&  “ (size <= 10000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= size) ”
  &&  “ (i < size) ”
  &&  “ (minimum = ((@Znth Z) (0) (before) (0))) ”
  &&  “ (weight = ((@Znth Z) ((size - 1 )) (before) (0))) ”
  &&  “ (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored))))) ”
  &&  “ (FruitHeapDown candidate i ) ”
  &&  “ (FruitHeapRemove before candidate minimum ) ”
  &&  (((heap + ((i * 2 ) * sizeof(INT)))) # Int  |-> (Znth ((i * 2 ) - 1 ) stored 0))
  **  (IntArray.missing_i heap (i * 2 ) 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
.

Definition heap_pop_partial_solve_wit_20 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((Znth ((i * 2 ) - 1 ) stored 0) < weight)) (PreH2 : (((i * 2 ) + 1 ) >= size)) (PreH3 : ((i * 2 ) < size)) (PreH4 : (1 <= size)) (PreH5 : (size <= 10000)) (PreH6 : (1 <= i)) (PreH7 : (i <= size)) (PreH8 : (i < size)) (PreH9 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH10 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH11 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH12 : (FruitHeapDown candidate i )) (PreH13 : (FruitHeapRemove before candidate minimum )),
  (IntArray.seg heap 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  “ ((Znth ((i * 2 ) - 1 ) stored 0) < weight) ”
  &&  “ (((i * 2 ) + 1 ) >= size) ”
  &&  “ ((i * 2 ) < size) ”
  &&  “ (1 <= size) ”
  &&  “ (size <= 10000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= size) ”
  &&  “ (i < size) ”
  &&  “ (minimum = ((@Znth Z) (0) (before) (0))) ”
  &&  “ (weight = ((@Znth Z) ((size - 1 )) (before) (0))) ”
  &&  “ (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored))))) ”
  &&  “ (FruitHeapDown candidate i ) ”
  &&  “ (FruitHeapRemove before candidate minimum ) ”
  &&  (((heap + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i heap i 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
.

Definition heap_pop_partial_solve_wit_21 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((Znth ((i * 2 ) - 1 ) stored 0) < weight)) (PreH2 : ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) >= (Znth ((i * 2 ) - 1 ) stored 0))) (PreH3 : (((i * 2 ) + 1 ) < size)) (PreH4 : ((i * 2 ) < size)) (PreH5 : (1 <= size)) (PreH6 : (size <= 10000)) (PreH7 : (1 <= i)) (PreH8 : (i <= size)) (PreH9 : (i < size)) (PreH10 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH11 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH12 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH13 : (FruitHeapDown candidate i )) (PreH14 : (FruitHeapRemove before candidate minimum )),
  (IntArray.seg heap 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  “ ((Znth ((i * 2 ) - 1 ) stored 0) < weight) ”
  &&  “ ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) >= (Znth ((i * 2 ) - 1 ) stored 0)) ”
  &&  “ (((i * 2 ) + 1 ) < size) ”
  &&  “ ((i * 2 ) < size) ”
  &&  “ (1 <= size) ”
  &&  “ (size <= 10000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= size) ”
  &&  “ (i < size) ”
  &&  “ (minimum = ((@Znth Z) (0) (before) (0))) ”
  &&  “ (weight = ((@Znth Z) ((size - 1 )) (before) (0))) ”
  &&  “ (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored))))) ”
  &&  “ (FruitHeapDown candidate i ) ”
  &&  “ (FruitHeapRemove before candidate minimum ) ”
  &&  (((heap + ((i * 2 ) * sizeof(INT)))) # Int  |-> (Znth ((i * 2 ) - 1 ) stored 0))
  **  (IntArray.missing_i heap (i * 2 ) 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
.

Definition heap_pop_partial_solve_wit_22 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((Znth ((i * 2 ) - 1 ) stored 0) < weight)) (PreH2 : ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) >= (Znth ((i * 2 ) - 1 ) stored 0))) (PreH3 : (((i * 2 ) + 1 ) < size)) (PreH4 : ((i * 2 ) < size)) (PreH5 : (1 <= size)) (PreH6 : (size <= 10000)) (PreH7 : (1 <= i)) (PreH8 : (i <= size)) (PreH9 : (i < size)) (PreH10 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH11 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH12 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH13 : (FruitHeapDown candidate i )) (PreH14 : (FruitHeapRemove before candidate minimum )),
  (IntArray.seg heap 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  “ ((Znth ((i * 2 ) - 1 ) stored 0) < weight) ”
  &&  “ ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) >= (Znth ((i * 2 ) - 1 ) stored 0)) ”
  &&  “ (((i * 2 ) + 1 ) < size) ”
  &&  “ ((i * 2 ) < size) ”
  &&  “ (1 <= size) ”
  &&  “ (size <= 10000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= size) ”
  &&  “ (i < size) ”
  &&  “ (minimum = ((@Znth Z) (0) (before) (0))) ”
  &&  “ (weight = ((@Znth Z) ((size - 1 )) (before) (0))) ”
  &&  “ (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored))))) ”
  &&  “ (FruitHeapDown candidate i ) ”
  &&  “ (FruitHeapRemove before candidate minimum ) ”
  &&  (((heap + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i heap i 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
.

Definition heap_pop_partial_solve_wit_23 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((Znth ((i * 2 ) - 1 ) stored 0) < weight)) (PreH2 : ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) >= (Znth ((i * 2 ) - 1 ) stored 0))) (PreH3 : (((i * 2 ) + 1 ) < size)) (PreH4 : ((i * 2 ) < size)) (PreH5 : (1 <= size)) (PreH6 : (size <= 10000)) (PreH7 : (1 <= i)) (PreH8 : (i <= size)) (PreH9 : (i = 1)) (PreH10 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH11 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH12 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH13 : (FruitHeapDown candidate i )) (PreH14 : (FruitHeapRemove before candidate minimum )),
  (IntArray.seg heap 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  “ ((Znth ((i * 2 ) - 1 ) stored 0) < weight) ”
  &&  “ ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) >= (Znth ((i * 2 ) - 1 ) stored 0)) ”
  &&  “ (((i * 2 ) + 1 ) < size) ”
  &&  “ ((i * 2 ) < size) ”
  &&  “ (1 <= size) ”
  &&  “ (size <= 10000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= size) ”
  &&  “ (i = 1) ”
  &&  “ (minimum = ((@Znth Z) (0) (before) (0))) ”
  &&  “ (weight = ((@Znth Z) ((size - 1 )) (before) (0))) ”
  &&  “ (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored))))) ”
  &&  “ (FruitHeapDown candidate i ) ”
  &&  “ (FruitHeapRemove before candidate minimum ) ”
  &&  (((heap + ((i * 2 ) * sizeof(INT)))) # Int  |-> (Znth ((i * 2 ) - 1 ) stored 0))
  **  (IntArray.missing_i heap (i * 2 ) 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
.

Definition heap_pop_partial_solve_wit_24 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((Znth ((i * 2 ) - 1 ) stored 0) < weight)) (PreH2 : ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) >= (Znth ((i * 2 ) - 1 ) stored 0))) (PreH3 : (((i * 2 ) + 1 ) < size)) (PreH4 : ((i * 2 ) < size)) (PreH5 : (1 <= size)) (PreH6 : (size <= 10000)) (PreH7 : (1 <= i)) (PreH8 : (i <= size)) (PreH9 : (i = 1)) (PreH10 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH11 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH12 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH13 : (FruitHeapDown candidate i )) (PreH14 : (FruitHeapRemove before candidate minimum )),
  (IntArray.seg heap 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  “ ((Znth ((i * 2 ) - 1 ) stored 0) < weight) ”
  &&  “ ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) >= (Znth ((i * 2 ) - 1 ) stored 0)) ”
  &&  “ (((i * 2 ) + 1 ) < size) ”
  &&  “ ((i * 2 ) < size) ”
  &&  “ (1 <= size) ”
  &&  “ (size <= 10000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= size) ”
  &&  “ (i = 1) ”
  &&  “ (minimum = ((@Znth Z) (0) (before) (0))) ”
  &&  “ (weight = ((@Znth Z) ((size - 1 )) (before) (0))) ”
  &&  “ (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored))))) ”
  &&  “ (FruitHeapDown candidate i ) ”
  &&  “ (FruitHeapRemove before candidate minimum ) ”
  &&  (((heap + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i heap i 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
.

Definition heap_pop_partial_solve_wit_25 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((i * 2 ) >= size)) (PreH2 : (1 <= size)) (PreH3 : (size <= 10000)) (PreH4 : (1 <= i)) (PreH5 : (i <= size)) (PreH6 : (i < size)) (PreH7 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH8 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH9 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH10 : (FruitHeapDown candidate i )) (PreH11 : (FruitHeapRemove before candidate minimum )),
  (IntArray.seg heap 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  “ ((i * 2 ) >= size) ”
  &&  “ (1 <= size) ”
  &&  “ (size <= 10000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= size) ”
  &&  “ (i < size) ”
  &&  “ (minimum = ((@Znth Z) (0) (before) (0))) ”
  &&  “ (weight = ((@Znth Z) ((size - 1 )) (before) (0))) ”
  &&  “ (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored))))) ”
  &&  “ (FruitHeapDown candidate i ) ”
  &&  “ (FruitHeapRemove before candidate minimum ) ”
  &&  (((heap + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i heap i 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
.

Definition heap_pop_partial_solve_wit_26 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((i * 2 ) >= size)) (PreH2 : (1 <= size)) (PreH3 : (size <= 10000)) (PreH4 : (1 <= i)) (PreH5 : (i <= size)) (PreH6 : (i = 1)) (PreH7 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH8 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH9 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH10 : (FruitHeapDown candidate i )) (PreH11 : (FruitHeapRemove before candidate minimum )),
  (IntArray.seg heap 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  “ ((i * 2 ) >= size) ”
  &&  “ (1 <= size) ”
  &&  “ (size <= 10000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= size) ”
  &&  “ (i = 1) ”
  &&  “ (minimum = ((@Znth Z) (0) (before) (0))) ”
  &&  “ (weight = ((@Znth Z) ((size - 1 )) (before) (0))) ”
  &&  “ (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored))))) ”
  &&  “ (FruitHeapDown candidate i ) ”
  &&  “ (FruitHeapRemove before candidate minimum ) ”
  &&  (((heap + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i heap i 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
.

Definition heap_pop_partial_solve_wit_27 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) >= weight)) (PreH2 : ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) < (Znth ((i * 2 ) - 1 ) stored 0))) (PreH3 : (((i * 2 ) + 1 ) < size)) (PreH4 : ((i * 2 ) < size)) (PreH5 : (1 <= size)) (PreH6 : (size <= 10000)) (PreH7 : (1 <= i)) (PreH8 : (i <= size)) (PreH9 : (i < size)) (PreH10 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH11 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH12 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH13 : (FruitHeapDown candidate i )) (PreH14 : (FruitHeapRemove before candidate minimum )),
  (IntArray.seg heap 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  “ ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) >= weight) ”
  &&  “ ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) < (Znth ((i * 2 ) - 1 ) stored 0)) ”
  &&  “ (((i * 2 ) + 1 ) < size) ”
  &&  “ ((i * 2 ) < size) ”
  &&  “ (1 <= size) ”
  &&  “ (size <= 10000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= size) ”
  &&  “ (i < size) ”
  &&  “ (minimum = ((@Znth Z) (0) (before) (0))) ”
  &&  “ (weight = ((@Znth Z) ((size - 1 )) (before) (0))) ”
  &&  “ (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored))))) ”
  &&  “ (FruitHeapDown candidate i ) ”
  &&  “ (FruitHeapRemove before candidate minimum ) ”
  &&  (((heap + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i heap i 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
.

Definition heap_pop_partial_solve_wit_28 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) >= weight)) (PreH2 : ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) < (Znth ((i * 2 ) - 1 ) stored 0))) (PreH3 : (((i * 2 ) + 1 ) < size)) (PreH4 : ((i * 2 ) < size)) (PreH5 : (1 <= size)) (PreH6 : (size <= 10000)) (PreH7 : (1 <= i)) (PreH8 : (i <= size)) (PreH9 : (i = 1)) (PreH10 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH11 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH12 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH13 : (FruitHeapDown candidate i )) (PreH14 : (FruitHeapRemove before candidate minimum )),
  (IntArray.seg heap 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  “ ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) >= weight) ”
  &&  “ ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) < (Znth ((i * 2 ) - 1 ) stored 0)) ”
  &&  “ (((i * 2 ) + 1 ) < size) ”
  &&  “ ((i * 2 ) < size) ”
  &&  “ (1 <= size) ”
  &&  “ (size <= 10000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= size) ”
  &&  “ (i = 1) ”
  &&  “ (minimum = ((@Znth Z) (0) (before) (0))) ”
  &&  “ (weight = ((@Znth Z) ((size - 1 )) (before) (0))) ”
  &&  “ (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored))))) ”
  &&  “ (FruitHeapDown candidate i ) ”
  &&  “ (FruitHeapRemove before candidate minimum ) ”
  &&  (((heap + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i heap i 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
.

Definition heap_pop_partial_solve_wit_29 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((Znth ((i * 2 ) - 1 ) stored 0) >= weight)) (PreH2 : (((i * 2 ) + 1 ) >= size)) (PreH3 : ((i * 2 ) < size)) (PreH4 : (1 <= size)) (PreH5 : (size <= 10000)) (PreH6 : (1 <= i)) (PreH7 : (i <= size)) (PreH8 : (i = 1)) (PreH9 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH10 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH11 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH12 : (FruitHeapDown candidate i )) (PreH13 : (FruitHeapRemove before candidate minimum )),
  (IntArray.seg heap 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  “ ((Znth ((i * 2 ) - 1 ) stored 0) >= weight) ”
  &&  “ (((i * 2 ) + 1 ) >= size) ”
  &&  “ ((i * 2 ) < size) ”
  &&  “ (1 <= size) ”
  &&  “ (size <= 10000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= size) ”
  &&  “ (i = 1) ”
  &&  “ (minimum = ((@Znth Z) (0) (before) (0))) ”
  &&  “ (weight = ((@Znth Z) ((size - 1 )) (before) (0))) ”
  &&  “ (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored))))) ”
  &&  “ (FruitHeapDown candidate i ) ”
  &&  “ (FruitHeapRemove before candidate minimum ) ”
  &&  (((heap + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i heap i 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
.

Definition heap_pop_partial_solve_wit_30 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((Znth ((i * 2 ) - 1 ) stored 0) >= weight)) (PreH2 : (((i * 2 ) + 1 ) >= size)) (PreH3 : ((i * 2 ) < size)) (PreH4 : (1 <= size)) (PreH5 : (size <= 10000)) (PreH6 : (1 <= i)) (PreH7 : (i <= size)) (PreH8 : (i < size)) (PreH9 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH10 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH11 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH12 : (FruitHeapDown candidate i )) (PreH13 : (FruitHeapRemove before candidate minimum )),
  (IntArray.seg heap 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  “ ((Znth ((i * 2 ) - 1 ) stored 0) >= weight) ”
  &&  “ (((i * 2 ) + 1 ) >= size) ”
  &&  “ ((i * 2 ) < size) ”
  &&  “ (1 <= size) ”
  &&  “ (size <= 10000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= size) ”
  &&  “ (i < size) ”
  &&  “ (minimum = ((@Znth Z) (0) (before) (0))) ”
  &&  “ (weight = ((@Znth Z) ((size - 1 )) (before) (0))) ”
  &&  “ (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored))))) ”
  &&  “ (FruitHeapDown candidate i ) ”
  &&  “ (FruitHeapRemove before candidate minimum ) ”
  &&  (((heap + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i heap i 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
.

Definition heap_pop_partial_solve_wit_31 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((Znth ((i * 2 ) - 1 ) stored 0) >= weight)) (PreH2 : ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) >= (Znth ((i * 2 ) - 1 ) stored 0))) (PreH3 : (((i * 2 ) + 1 ) < size)) (PreH4 : ((i * 2 ) < size)) (PreH5 : (1 <= size)) (PreH6 : (size <= 10000)) (PreH7 : (1 <= i)) (PreH8 : (i <= size)) (PreH9 : (i < size)) (PreH10 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH11 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH12 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH13 : (FruitHeapDown candidate i )) (PreH14 : (FruitHeapRemove before candidate minimum )),
  (IntArray.seg heap 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  “ ((Znth ((i * 2 ) - 1 ) stored 0) >= weight) ”
  &&  “ ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) >= (Znth ((i * 2 ) - 1 ) stored 0)) ”
  &&  “ (((i * 2 ) + 1 ) < size) ”
  &&  “ ((i * 2 ) < size) ”
  &&  “ (1 <= size) ”
  &&  “ (size <= 10000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= size) ”
  &&  “ (i < size) ”
  &&  “ (minimum = ((@Znth Z) (0) (before) (0))) ”
  &&  “ (weight = ((@Znth Z) ((size - 1 )) (before) (0))) ”
  &&  “ (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored))))) ”
  &&  “ (FruitHeapDown candidate i ) ”
  &&  “ (FruitHeapRemove before candidate minimum ) ”
  &&  (((heap + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i heap i 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
.

Definition heap_pop_partial_solve_wit_32 :=
forall (before: (@list Z)) (heap: Z) (size: Z) (stored: (@list Z)) (candidate: (@list Z)) (i: Z) (minimum: Z) (weight: Z)  (PreH1 : ((Znth ((i * 2 ) - 1 ) stored 0) >= weight)) (PreH2 : ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) >= (Znth ((i * 2 ) - 1 ) stored 0))) (PreH3 : (((i * 2 ) + 1 ) < size)) (PreH4 : ((i * 2 ) < size)) (PreH5 : (1 <= size)) (PreH6 : (size <= 10000)) (PreH7 : (1 <= i)) (PreH8 : (i <= size)) (PreH9 : (i = 1)) (PreH10 : (minimum = ((@Znth Z) (0) (before) (0)))) (PreH11 : (weight = ((@Znth Z) ((size - 1 )) (before) (0)))) (PreH12 : (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored)))))) (PreH13 : (FruitHeapDown candidate i )) (PreH14 : (FruitHeapRemove before candidate minimum )),
  (IntArray.seg heap 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
|--
  “ ((Znth ((i * 2 ) - 1 ) stored 0) >= weight) ”
  &&  “ ((Znth (((i * 2 ) + 1 ) - 1 ) stored 0) >= (Znth ((i * 2 ) - 1 ) stored 0)) ”
  &&  “ (((i * 2 ) + 1 ) < size) ”
  &&  “ ((i * 2 ) < size) ”
  &&  “ (1 <= size) ”
  &&  “ (size <= 10000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= size) ”
  &&  “ (i = 1) ”
  &&  “ (minimum = ((@Znth Z) (0) (before) (0))) ”
  &&  “ (weight = ((@Znth Z) ((size - 1 )) (before) (0))) ”
  &&  “ (candidate = ((@sublist Z) (0) ((size - 1 )) (((@replace_Znth Z) ((i - 1 )) (weight) (stored))))) ”
  &&  “ (FruitHeapDown candidate i ) ”
  &&  “ (FruitHeapRemove before candidate minimum ) ”
  &&  (((heap + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i heap i 1 (size + 1 ) stored )
  **  (IntArray.undef_seg heap (size + 1 ) 10001 )
.

(*----- Function merge_fruits -----*)

Definition merge_fruits_safety_wit_1 :=
forall (input: (@list Z)) (weights: Z) (n: Z) (best: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : ((@Forall Z) (Z.le (1)) input )) (PreH4 : ((@Forall Z) (Z.ge (20000)) input )) (PreH5 : (0 <= best)) (PreH6 : (best <= INT_MAX)) (PreH7 : (HuffmanOptimalCost input best )),
  ((( &( "size" ) )) # Int  |->_)
  **  (IntArray.undef_full ( &( "heap" ) ) 10001 )
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full weights n input )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition merge_fruits_safety_wit_2 :=
forall (input: (@list Z)) (weights: Z) (n: Z) (live: (@list Z)) (best: Z) (size: Z)  (PreH1 : (size < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : ((@Forall Z) (Z.le (1)) input )) (PreH5 : ((@Forall Z) (Z.ge (20000)) input )) (PreH6 : (0 <= best)) (PreH7 : (best <= INT_MAX)) (PreH8 : (HuffmanOptimalCost input best )) (PreH9 : (0 <= size)) (PreH10 : (size <= n)) (PreH11 : (FruitHeap live )) (PreH12 : ((@Permutation Z) ((@sublist Z) (0) (size) (input)) live )),
  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  (IntArray.full weights n input )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) 0 1 )
  **  (IntArray.seg (( &( "heap" ) ) + (0 * sizeof(INT))) 1 (size + 1 ) live )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) (size + 1 ) 10001 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition merge_fruits_safety_wit_3 :=
forall (input: (@list Z)) (weights: Z) (n: Z) (live: (@list Z)) (best: Z) (size: Z) (after: (@list Z))  (PreH1 : (FruitHeap after )) (PreH2 : ((@Permutation Z) ((@cons Z) ((Znth size input 0)) (live)) after )) (PreH3 : (size < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 10000)) (PreH6 : ((@Forall Z) (Z.le (1)) input )) (PreH7 : ((@Forall Z) (Z.ge (20000)) input )) (PreH8 : (0 <= best)) (PreH9 : (best <= INT_MAX)) (PreH10 : (HuffmanOptimalCost input best )) (PreH11 : (0 <= size)) (PreH12 : (size <= n)) (PreH13 : (FruitHeap live )) (PreH14 : ((@Permutation Z) ((@sublist Z) (0) (size) (input)) live )),
  (IntArray.seg (( &( "heap" ) ) + (0 * sizeof(INT))) 1 (size + 2 ) after )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) (size + 2 ) 10001 )
  **  (IntArray.full weights n input )
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) 0 1 )
|--
  “ ((size + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (size + 1 )) ”
.

Definition merge_fruits_safety_wit_4 :=
forall (input: (@list Z)) (weights: Z) (n: Z) (live: (@list Z)) (best: Z) (size: Z) (after: (@list Z))  (PreH1 : (FruitHeap after )) (PreH2 : ((@Permutation Z) ((@cons Z) ((Znth size input 0)) (live)) after )) (PreH3 : (size < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 10000)) (PreH6 : ((@Forall Z) (Z.le (1)) input )) (PreH7 : ((@Forall Z) (Z.ge (20000)) input )) (PreH8 : (0 <= best)) (PreH9 : (best <= INT_MAX)) (PreH10 : (HuffmanOptimalCost input best )) (PreH11 : (0 <= size)) (PreH12 : (size <= n)) (PreH13 : (FruitHeap live )) (PreH14 : ((@Permutation Z) ((@sublist Z) (0) (size) (input)) live )),
  (IntArray.seg (( &( "heap" ) ) + (0 * sizeof(INT))) 1 (size + 2 ) after )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) (size + 2 ) 10001 )
  **  (IntArray.full weights n input )
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) 0 1 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition merge_fruits_safety_wit_5 :=
forall (input: (@list Z)) (weights: Z) (n: Z) (live: (@list Z)) (best: Z) (size: Z)  (PreH1 : (size >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : ((@Forall Z) (Z.le (1)) input )) (PreH5 : ((@Forall Z) (Z.ge (20000)) input )) (PreH6 : (0 <= best)) (PreH7 : (best <= INT_MAX)) (PreH8 : (HuffmanOptimalCost input best )) (PreH9 : (0 <= size)) (PreH10 : (size <= n)) (PreH11 : (FruitHeap live )) (PreH12 : ((@Permutation Z) ((@sublist Z) (0) (size) (input)) live )),
  ((( &( "cost" ) )) # Int64  |->_)
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  (IntArray.full weights n input )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) 0 1 )
  **  (IntArray.seg (( &( "heap" ) ) + (0 * sizeof(INT))) 1 (size + 1 ) live )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) (size + 1 ) 10001 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition merge_fruits_safety_wit_6 :=
forall (input: (@list Z)) (weights: Z) (n: Z) (live: (@list Z)) (best: Z) (size: Z) (cost: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : ((@Forall Z) (Z.le (1)) input )) (PreH4 : ((@Forall Z) (Z.ge (20000)) input )) (PreH5 : (0 <= best)) (PreH6 : (best <= INT_MAX)) (PreH7 : (HuffmanOptimalCost input best )) (PreH8 : (2 <= size)) (PreH9 : (size <= n)) (PreH10 : (0 <= cost)) (PreH11 : (cost <= (200000000 * (n - size ) ))) (PreH12 : ((@Forall Z) (Z.le (1)) live )) (PreH13 : (FruitHeap live )) (PreH14 : (HuffmanResidualOptimum input live cost )),
  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  (IntArray.full weights n input )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) 0 1 )
  **  (IntArray.seg (( &( "heap" ) ) + (0 * sizeof(INT))) 1 (size + 1 ) live )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) (size + 1 ) 10001 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition merge_fruits_safety_wit_7 :=
forall (input: (@list Z)) (weights: Z) (n: Z) (size: Z) (cost: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (size = 1)) (PreH4 : (0 <= cost)) (PreH5 : (cost <= INT_MAX)) (PreH6 : (HuffmanOptimalCost input cost )),
  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  (IntArray.full weights n input )
  **  (IntArray.undef_full ( &( "heap" ) ) 10001 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition merge_fruits_safety_wit_8 :=
forall (input: (@list Z)) (weights: Z) (n: Z) (live: (@list Z)) (best: Z) (size: Z) (cost: Z)  (PreH1 : (size <= 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : ((@Forall Z) (Z.le (1)) input )) (PreH5 : ((@Forall Z) (Z.ge (20000)) input )) (PreH6 : (0 <= best)) (PreH7 : (best <= INT_MAX)) (PreH8 : (HuffmanOptimalCost input best )) (PreH9 : (2 <= size)) (PreH10 : (size <= n)) (PreH11 : (0 <= cost)) (PreH12 : (cost <= (200000000 * (n - size ) ))) (PreH13 : ((@Forall Z) (Z.le (1)) live )) (PreH14 : (FruitHeap live )) (PreH15 : (HuffmanResidualOptimum input live cost )),
  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  (IntArray.full weights n input )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) 0 1 )
  **  (IntArray.seg (( &( "heap" ) ) + (0 * sizeof(INT))) 1 (size + 1 ) live )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) (size + 1 ) 10001 )
|--
  “ False ”
.

Definition merge_fruits_safety_wit_9 :=
forall (input: (@list Z)) (weights: Z) (n: Z) (size: Z) (cost: Z)  (PreH1 : (size > 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (size = 1)) (PreH5 : (0 <= cost)) (PreH6 : (cost <= INT_MAX)) (PreH7 : (HuffmanOptimalCost input cost )),
  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  (IntArray.full weights n input )
  **  (IntArray.undef_full ( &( "heap" ) ) 10001 )
|--
  “ False ”
.

Definition merge_fruits_safety_wit_10 :=
forall (input: (@list Z)) (weights: Z) (n: Z) (live: (@list Z)) (best: Z) (size: Z) (cost: Z)  (PreH1 : (size > 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : ((@Forall Z) (Z.le (1)) input )) (PreH5 : ((@Forall Z) (Z.ge (20000)) input )) (PreH6 : (0 <= best)) (PreH7 : (best <= INT_MAX)) (PreH8 : (HuffmanOptimalCost input best )) (PreH9 : (2 <= size)) (PreH10 : (size <= n)) (PreH11 : (0 <= cost)) (PreH12 : (cost <= (200000000 * (n - size ) ))) (PreH13 : ((@Forall Z) (Z.le (1)) live )) (PreH14 : (FruitHeap live )) (PreH15 : (HuffmanResidualOptimum input live cost )),
  ((( &( "first" ) )) # Int  |->_)
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  (IntArray.full weights n input )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) 0 1 )
  **  (IntArray.seg (( &( "heap" ) ) + (0 * sizeof(INT))) 1 (size + 1 ) live )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) (size + 1 ) 10001 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition merge_fruits_safety_wit_11 :=
forall (input: (@list Z)) (weights: Z) (n: Z) (live: (@list Z)) (best: Z) (size: Z) (cost: Z) (retval: Z) (after: (@list Z))  (PreH1 : (FruitHeap after )) (PreH2 : (FruitHeapRemove live after retval )) (PreH3 : (size > 1)) (PreH4 : (1 <= n)) (PreH5 : (n <= 10000)) (PreH6 : ((@Forall Z) (Z.le (1)) input )) (PreH7 : ((@Forall Z) (Z.ge (20000)) input )) (PreH8 : (0 <= best)) (PreH9 : (best <= INT_MAX)) (PreH10 : (HuffmanOptimalCost input best )) (PreH11 : (2 <= size)) (PreH12 : (size <= n)) (PreH13 : (0 <= cost)) (PreH14 : (cost <= (200000000 * (n - size ) ))) (PreH15 : ((@Forall Z) (Z.le (1)) live )) (PreH16 : (FruitHeap live )) (PreH17 : (HuffmanResidualOptimum input live cost )),
  (IntArray.seg (( &( "heap" ) ) + (0 * sizeof(INT))) 1 size after )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) size 10001 )
  **  ((( &( "first" ) )) # Int  |-> retval)
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  (IntArray.full weights n input )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) 0 1 )
|--
  “ ((size - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (size - 1 )) ”
.

Definition merge_fruits_safety_wit_12 :=
forall (input: (@list Z)) (weights: Z) (n: Z) (live: (@list Z)) (best: Z) (size: Z) (cost: Z) (retval: Z) (after: (@list Z))  (PreH1 : (FruitHeap after )) (PreH2 : (FruitHeapRemove live after retval )) (PreH3 : (size > 1)) (PreH4 : (1 <= n)) (PreH5 : (n <= 10000)) (PreH6 : ((@Forall Z) (Z.le (1)) input )) (PreH7 : ((@Forall Z) (Z.ge (20000)) input )) (PreH8 : (0 <= best)) (PreH9 : (best <= INT_MAX)) (PreH10 : (HuffmanOptimalCost input best )) (PreH11 : (2 <= size)) (PreH12 : (size <= n)) (PreH13 : (0 <= cost)) (PreH14 : (cost <= (200000000 * (n - size ) ))) (PreH15 : ((@Forall Z) (Z.le (1)) live )) (PreH16 : (FruitHeap live )) (PreH17 : (HuffmanResidualOptimum input live cost )),
  (IntArray.seg (( &( "heap" ) ) + (0 * sizeof(INT))) 1 size after )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) size 10001 )
  **  ((( &( "first" ) )) # Int  |-> retval)
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  (IntArray.full weights n input )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) 0 1 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition merge_fruits_safety_wit_13 :=
forall (input: (@list Z)) (weights: Z) (n: Z) (live: (@list Z)) (remaining: (@list Z)) (best: Z) (size: Z) (cost: Z) (first: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (1 <= size)) (PreH4 : (size < n)) (PreH5 : (0 <= cost)) (PreH6 : (cost <= (200000000 * ((n - size ) - 1 ) ))) (PreH7 : ((@Forall Z) (Z.le (1)) input )) (PreH8 : ((@Forall Z) (Z.ge (20000)) input )) (PreH9 : (0 <= best)) (PreH10 : (best <= INT_MAX)) (PreH11 : (HuffmanOptimalCost input best )) (PreH12 : ((@Forall Z) (Z.le (1)) live )) (PreH13 : (HuffmanResidualOptimum input live cost )) (PreH14 : (FruitHeap remaining )) (PreH15 : (FruitHeapRemove live remaining first )),
  ((( &( "second" ) )) # Int  |->_)
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  (IntArray.full weights n input )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) 0 1 )
  **  (IntArray.seg (( &( "heap" ) ) + (0 * sizeof(INT))) 1 (size + 1 ) remaining )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) (size + 1 ) 10001 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition merge_fruits_safety_wit_14 :=
forall (input: (@list Z)) (weights: Z) (n: Z) (live: (@list Z)) (remaining: (@list Z)) (best: Z) (size: Z) (cost: Z) (first: Z) (retval: Z) (after: (@list Z))  (PreH1 : (FruitHeap after )) (PreH2 : (FruitHeapRemove remaining after retval )) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (1 <= size)) (PreH6 : (size < n)) (PreH7 : (0 <= cost)) (PreH8 : (cost <= (200000000 * ((n - size ) - 1 ) ))) (PreH9 : ((@Forall Z) (Z.le (1)) input )) (PreH10 : ((@Forall Z) (Z.ge (20000)) input )) (PreH11 : (0 <= best)) (PreH12 : (best <= INT_MAX)) (PreH13 : (HuffmanOptimalCost input best )) (PreH14 : ((@Forall Z) (Z.le (1)) live )) (PreH15 : (HuffmanResidualOptimum input live cost )) (PreH16 : (FruitHeap remaining )) (PreH17 : (FruitHeapRemove live remaining first )),
  (IntArray.seg (( &( "heap" ) ) + (0 * sizeof(INT))) 1 size after )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) size 10001 )
  **  ((( &( "second" ) )) # Int  |-> retval)
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  (IntArray.full weights n input )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) 0 1 )
|--
  “ ((size - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (size - 1 )) ”
.

Definition merge_fruits_safety_wit_15 :=
forall (input: (@list Z)) (weights: Z) (n: Z) (live: (@list Z)) (remaining: (@list Z)) (best: Z) (size: Z) (cost: Z) (first: Z) (retval: Z) (after: (@list Z))  (PreH1 : (FruitHeap after )) (PreH2 : (FruitHeapRemove remaining after retval )) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (1 <= size)) (PreH6 : (size < n)) (PreH7 : (0 <= cost)) (PreH8 : (cost <= (200000000 * ((n - size ) - 1 ) ))) (PreH9 : ((@Forall Z) (Z.le (1)) input )) (PreH10 : ((@Forall Z) (Z.ge (20000)) input )) (PreH11 : (0 <= best)) (PreH12 : (best <= INT_MAX)) (PreH13 : (HuffmanOptimalCost input best )) (PreH14 : ((@Forall Z) (Z.le (1)) live )) (PreH15 : (HuffmanResidualOptimum input live cost )) (PreH16 : (FruitHeap remaining )) (PreH17 : (FruitHeapRemove live remaining first )),
  (IntArray.seg (( &( "heap" ) ) + (0 * sizeof(INT))) 1 size after )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) size 10001 )
  **  ((( &( "second" ) )) # Int  |-> retval)
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  (IntArray.full weights n input )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) 0 1 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition merge_fruits_safety_wit_16 :=
forall (input: (@list Z)) (weights: Z) (n: Z) (live: (@list Z)) (remaining: (@list Z)) (rest: (@list Z)) (best: Z) (size: Z) (cost: Z) (first: Z) (second: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (0 <= size)) (PreH4 : (size < (n - 1 ))) (PreH5 : (0 <= cost)) (PreH6 : (cost <= (200000000 * ((n - size ) - 2 ) ))) (PreH7 : ((@Forall Z) (Z.le (1)) input )) (PreH8 : ((@Forall Z) (Z.ge (20000)) input )) (PreH9 : (0 <= best)) (PreH10 : (best <= INT_MAX)) (PreH11 : (HuffmanOptimalCost input best )) (PreH12 : ((@Forall Z) (Z.le (1)) live )) (PreH13 : (HuffmanResidualOptimum input live cost )) (PreH14 : (FruitHeap rest )) (PreH15 : (FruitHeapRemove live remaining first )) (PreH16 : (FruitHeapRemove remaining rest second )) (PreH17 : (1 <= first)) (PreH18 : (1 <= second)) (PreH19 : ((first + second ) <= 200000000)),
  ((( &( "weight" ) )) # Int  |->_)
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  (IntArray.full weights n input )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) 0 1 )
  **  (IntArray.seg (( &( "heap" ) ) + (0 * sizeof(INT))) 1 (size + 1 ) rest )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) (size + 1 ) 10001 )
|--
  “ ((first + second ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (first + second )) ”
.

Definition merge_fruits_safety_wit_17 :=
forall (input: (@list Z)) (weights: Z) (n: Z) (live: (@list Z)) (remaining: (@list Z)) (rest: (@list Z)) (best: Z) (size: Z) (cost: Z) (first: Z) (second: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (0 <= size)) (PreH4 : (size < (n - 1 ))) (PreH5 : (0 <= cost)) (PreH6 : (cost <= (200000000 * ((n - size ) - 2 ) ))) (PreH7 : ((@Forall Z) (Z.le (1)) input )) (PreH8 : ((@Forall Z) (Z.ge (20000)) input )) (PreH9 : (0 <= best)) (PreH10 : (best <= INT_MAX)) (PreH11 : (HuffmanOptimalCost input best )) (PreH12 : ((@Forall Z) (Z.le (1)) live )) (PreH13 : (HuffmanResidualOptimum input live cost )) (PreH14 : (FruitHeap rest )) (PreH15 : (FruitHeapRemove live remaining first )) (PreH16 : (FruitHeapRemove remaining rest second )) (PreH17 : (1 <= first)) (PreH18 : (1 <= second)) (PreH19 : ((first + second ) <= 200000000)),
  ((( &( "weight" ) )) # Int  |-> (first + second ))
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  (IntArray.full weights n input )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) 0 1 )
  **  (IntArray.seg (( &( "heap" ) ) + (0 * sizeof(INT))) 1 (size + 1 ) rest )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) (size + 1 ) 10001 )
|--
  “ ((cost + (first + second ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (cost + (first + second ) )) ”
.

Definition merge_fruits_safety_wit_18 :=
forall (input: (@list Z)) (weights: Z) (n: Z) (live: (@list Z)) (remaining: (@list Z)) (rest: (@list Z)) (best: Z) (size: Z) (cost: Z) (first: Z) (second: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (0 <= size)) (PreH4 : (size < (n - 1 ))) (PreH5 : (0 <= cost)) (PreH6 : (cost <= (200000000 * ((n - size ) - 2 ) ))) (PreH7 : ((@Forall Z) (Z.le (1)) input )) (PreH8 : ((@Forall Z) (Z.ge (20000)) input )) (PreH9 : (0 <= best)) (PreH10 : (best <= INT_MAX)) (PreH11 : (HuffmanOptimalCost input best )) (PreH12 : ((@Forall Z) (Z.le (1)) live )) (PreH13 : (HuffmanResidualOptimum input live cost )) (PreH14 : (FruitHeap rest )) (PreH15 : (FruitHeapRemove live remaining first )) (PreH16 : (FruitHeapRemove remaining rest second )) (PreH17 : (1 <= first)) (PreH18 : (1 <= second)) (PreH19 : ((first + second ) <= 200000000)),
  ((( &( "weight" ) )) # Int  |-> (first + second ))
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "cost" ) )) # Int64  |-> (cost + (first + second ) ))
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  (IntArray.full weights n input )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) 0 1 )
  **  (IntArray.seg (( &( "heap" ) ) + (0 * sizeof(INT))) 1 (size + 1 ) rest )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) (size + 1 ) 10001 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition merge_fruits_safety_wit_19 :=
forall (input: (@list Z)) (weights: Z) (n: Z) (live: (@list Z)) (remaining: (@list Z)) (rest: (@list Z)) (best: Z) (size: Z) (cost: Z) (first: Z) (second: Z) (after: (@list Z))  (PreH1 : (FruitHeap after )) (PreH2 : ((@Permutation Z) ((@cons Z) ((first + second )) (rest)) after )) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (0 <= size)) (PreH6 : (size < (n - 1 ))) (PreH7 : (0 <= cost)) (PreH8 : (cost <= (200000000 * ((n - size ) - 2 ) ))) (PreH9 : ((@Forall Z) (Z.le (1)) input )) (PreH10 : ((@Forall Z) (Z.ge (20000)) input )) (PreH11 : (0 <= best)) (PreH12 : (best <= INT_MAX)) (PreH13 : (HuffmanOptimalCost input best )) (PreH14 : ((@Forall Z) (Z.le (1)) live )) (PreH15 : (HuffmanResidualOptimum input live cost )) (PreH16 : (FruitHeap rest )) (PreH17 : (FruitHeapRemove live remaining first )) (PreH18 : (FruitHeapRemove remaining rest second )) (PreH19 : (1 <= first)) (PreH20 : (1 <= second)) (PreH21 : ((first + second ) <= 200000000)),
  (IntArray.seg (( &( "heap" ) ) + (0 * sizeof(INT))) 1 (size + 2 ) after )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) (size + 2 ) 10001 )
  **  ((( &( "weight" ) )) # Int  |-> (first + second ))
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "cost" ) )) # Int64  |-> (cost + (first + second ) ))
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  (IntArray.full weights n input )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) 0 1 )
|--
  “ ((size + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (size + 1 )) ”
.

Definition merge_fruits_safety_wit_20 :=
forall (input: (@list Z)) (weights: Z) (n: Z) (live: (@list Z)) (remaining: (@list Z)) (rest: (@list Z)) (best: Z) (size: Z) (cost: Z) (first: Z) (second: Z) (after: (@list Z))  (PreH1 : (FruitHeap after )) (PreH2 : ((@Permutation Z) ((@cons Z) ((first + second )) (rest)) after )) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (0 <= size)) (PreH6 : (size < (n - 1 ))) (PreH7 : (0 <= cost)) (PreH8 : (cost <= (200000000 * ((n - size ) - 2 ) ))) (PreH9 : ((@Forall Z) (Z.le (1)) input )) (PreH10 : ((@Forall Z) (Z.ge (20000)) input )) (PreH11 : (0 <= best)) (PreH12 : (best <= INT_MAX)) (PreH13 : (HuffmanOptimalCost input best )) (PreH14 : ((@Forall Z) (Z.le (1)) live )) (PreH15 : (HuffmanResidualOptimum input live cost )) (PreH16 : (FruitHeap rest )) (PreH17 : (FruitHeapRemove live remaining first )) (PreH18 : (FruitHeapRemove remaining rest second )) (PreH19 : (1 <= first)) (PreH20 : (1 <= second)) (PreH21 : ((first + second ) <= 200000000)),
  (IntArray.seg (( &( "heap" ) ) + (0 * sizeof(INT))) 1 (size + 2 ) after )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) (size + 2 ) 10001 )
  **  ((( &( "weight" ) )) # Int  |-> (first + second ))
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "cost" ) )) # Int64  |-> (cost + (first + second ) ))
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  (IntArray.full weights n input )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) 0 1 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition merge_fruits_entail_wit_1 :=
(
forall (input: (@list Z)) (weights: Z) (n: Z) (best: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : ((@Forall Z) (Z.le (1)) input )) (PreH4 : ((@Forall Z) (Z.ge (20000)) input )) (PreH5 : (0 <= best)) (PreH6 : (best <= INT_MAX)) (PreH7 : (HuffmanOptimalCost input best )),
  (IntArray.undef_full ( &( "heap" ) ) 10001 )
  **  (IntArray.full weights n input )
|--
  EX (live: (@list Z))  (best_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ ((@Forall Z) (Z.le (1)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (20000)) input ) ”
  &&  “ (0 <= best_2) ”
  &&  “ (best_2 <= INT_MAX) ”
  &&  “ (HuffmanOptimalCost input best_2 ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (FruitHeap live ) ”
  &&  “ ((@Permutation Z) ((@sublist Z) (0) (0) (input)) live ) ”
  &&  (IntArray.full weights n input )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) 0 1 )
  **  (IntArray.seg (( &( "heap" ) ) + (0 * sizeof(INT))) 1 (0 + 1 ) live )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) (0 + 1 ) 10001 )
) \/
(
forall (input: (@list Z)) (n: Z) (best: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : ((@Forall Z) (Z.le (1)) input )) (PreH4 : ((@Forall Z) (Z.ge (20000)) input )) (PreH5 : (0 <= best)) (PreH6 : (best <= INT_MAX)) (PreH7 : (HuffmanOptimalCost input best )),
  (IntArray.undef_full ( &( "heap" ) ) 10001 )
|--
  EX (live: (@list Z))  (best_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ ((@Forall Z) (Z.le (1)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (20000)) input ) ”
  &&  “ (0 <= best_2) ”
  &&  “ (best_2 <= INT_MAX) ”
  &&  “ (HuffmanOptimalCost input best_2 ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (FruitHeap live ) ”
  &&  “ ((@Permutation Z) ((@sublist Z) (0) (0) (input)) live ) ”
  &&  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) 0 1 )
  **  (IntArray.seg (( &( "heap" ) ) + (0 * sizeof(INT))) 1 (0 + 1 ) live )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) (0 + 1 ) 10001 )
).

Definition merge_fruits_entail_wit_2 :=
(
forall (input: (@list Z)) (weights: Z) (n: Z) (live: (@list Z)) (best: Z) (size: Z) (after: (@list Z))  (PreH1 : (FruitHeap after )) (PreH2 : ((@Permutation Z) ((@cons Z) ((Znth size input 0)) (live)) after )) (PreH3 : (size < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 10000)) (PreH6 : ((@Forall Z) (Z.le (1)) input )) (PreH7 : ((@Forall Z) (Z.ge (20000)) input )) (PreH8 : (0 <= best)) (PreH9 : (best <= INT_MAX)) (PreH10 : (HuffmanOptimalCost input best )) (PreH11 : (0 <= size)) (PreH12 : (size <= n)) (PreH13 : (FruitHeap live )) (PreH14 : ((@Permutation Z) ((@sublist Z) (0) (size) (input)) live )),
  (IntArray.seg (( &( "heap" ) ) + (0 * sizeof(INT))) 1 (size + 2 ) after )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) (size + 2 ) 10001 )
  **  (IntArray.full weights n input )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) 0 1 )
|--
  EX (live_2: (@list Z))  (best_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ ((@Forall Z) (Z.le (1)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (20000)) input ) ”
  &&  “ (0 <= best_2) ”
  &&  “ (best_2 <= INT_MAX) ”
  &&  “ (HuffmanOptimalCost input best_2 ) ”
  &&  “ (0 <= (size + 1 )) ”
  &&  “ ((size + 1 ) <= n) ”
  &&  “ (FruitHeap live_2 ) ”
  &&  “ ((@Permutation Z) ((@sublist Z) (0) ((size + 1 )) (input)) live_2 ) ”
  &&  (IntArray.full weights n input )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) 0 1 )
  **  (IntArray.seg (( &( "heap" ) ) + (0 * sizeof(INT))) 1 ((size + 1 ) + 1 ) live_2 )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) ((size + 1 ) + 1 ) 10001 )
) \/
(
forall (input: (@list Z)) (n: Z) (live: (@list Z)) (best: Z) (size: Z) (after: (@list Z))  (PreH1 : (FruitHeap after )) (PreH2 : ((@Permutation Z) ((@cons Z) ((Znth size input 0)) (live)) after )) (PreH3 : (size < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 10000)) (PreH6 : ((@Forall Z) (Z.le (1)) input )) (PreH7 : ((@Forall Z) (Z.ge (20000)) input )) (PreH8 : (0 <= best)) (PreH9 : (best <= INT_MAX)) (PreH10 : (HuffmanOptimalCost input best )) (PreH11 : (0 <= size)) (PreH12 : (size <= n)) (PreH13 : (FruitHeap live )) (PreH14 : ((@Permutation Z) ((@sublist Z) (0) (size) (input)) live )),
  (IntArray.seg (( &( "heap" ) ) + (0 * sizeof(INT))) 1 (size + 2 ) after )
|--
  EX (live_2: (@list Z))  (best_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ ((@Forall Z) (Z.le (1)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (20000)) input ) ”
  &&  “ (0 <= best_2) ”
  &&  “ (best_2 <= INT_MAX) ”
  &&  “ (HuffmanOptimalCost input best_2 ) ”
  &&  “ (0 <= (size + 1 )) ”
  &&  “ ((size + 1 ) <= n) ”
  &&  “ (FruitHeap live_2 ) ”
  &&  “ ((@Permutation Z) ((@sublist Z) (0) ((size + 1 )) (input)) live_2 ) ”
  &&  (IntArray.seg (( &( "heap" ) ) + (0 * sizeof(INT))) 1 ((size + 1 ) + 1 ) live_2 )
).

Definition merge_fruits_entail_wit_3 :=
forall (input: (@list Z)) (weights: Z) (n: Z) (live: (@list Z)) (best: Z) (size: Z)  (PreH1 : (size >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : ((@Forall Z) (Z.le (1)) input )) (PreH5 : ((@Forall Z) (Z.ge (20000)) input )) (PreH6 : (0 <= best)) (PreH7 : (best <= INT_MAX)) (PreH8 : (HuffmanOptimalCost input best )) (PreH9 : (0 <= size)) (PreH10 : (size <= n)) (PreH11 : (FruitHeap live )) (PreH12 : ((@Permutation Z) ((@sublist Z) (0) (size) (input)) live )),
  (IntArray.full weights n input )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) 0 1 )
  **  (IntArray.seg (( &( "heap" ) ) + (0 * sizeof(INT))) 1 (size + 1 ) live )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) (size + 1 ) 10001 )
|--
  (EX (live_2: (@list Z))  (best_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ ((@Forall Z) (Z.le (1)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (20000)) input ) ”
  &&  “ (0 <= best_2) ”
  &&  “ (best_2 <= INT_MAX) ”
  &&  “ (HuffmanOptimalCost input best_2 ) ”
  &&  “ (2 <= size) ”
  &&  “ (size <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (200000000 * (n - size ) )) ”
  &&  “ ((@Forall Z) (Z.le (1)) live_2 ) ”
  &&  “ (FruitHeap live_2 ) ”
  &&  “ (HuffmanResidualOptimum input live_2 0 ) ”
  &&  (IntArray.full weights n input )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) 0 1 )
  **  (IntArray.seg (( &( "heap" ) ) + (0 * sizeof(INT))) 1 (size + 1 ) live_2 )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) (size + 1 ) 10001 ))
  ||
  (“ (1 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (size = 1) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= INT_MAX) ”
  &&  “ (HuffmanOptimalCost input 0 ) ”
  &&  (IntArray.full weights n input )
  **  (IntArray.undef_full ( &( "heap" ) ) 10001 ))
.

Definition merge_fruits_entail_wit_4 :=
(
forall (input: (@list Z)) (weights: Z) (n: Z) (live: (@list Z)) (best: Z) (size: Z) (cost: Z) (retval: Z) (after: (@list Z))  (PreH1 : (FruitHeap after )) (PreH2 : (FruitHeapRemove live after retval )) (PreH3 : (size > 1)) (PreH4 : (1 <= n)) (PreH5 : (n <= 10000)) (PreH6 : ((@Forall Z) (Z.le (1)) input )) (PreH7 : ((@Forall Z) (Z.ge (20000)) input )) (PreH8 : (0 <= best)) (PreH9 : (best <= INT_MAX)) (PreH10 : (HuffmanOptimalCost input best )) (PreH11 : (2 <= size)) (PreH12 : (size <= n)) (PreH13 : (0 <= cost)) (PreH14 : (cost <= (200000000 * (n - size ) ))) (PreH15 : ((@Forall Z) (Z.le (1)) live )) (PreH16 : (FruitHeap live )) (PreH17 : (HuffmanResidualOptimum input live cost )),
  (IntArray.seg (( &( "heap" ) ) + (0 * sizeof(INT))) 1 size after )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) size 10001 )
  **  (IntArray.full weights n input )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) 0 1 )
|--
  EX (live_2: (@list Z))  (remaining: (@list Z))  (best_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (1 <= (size - 1 )) ”
  &&  “ ((size - 1 ) < n) ”
  &&  “ (0 <= cost) ”
  &&  “ (cost <= (200000000 * ((n - (size - 1 ) ) - 1 ) )) ”
  &&  “ ((@Forall Z) (Z.le (1)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (20000)) input ) ”
  &&  “ (0 <= best_2) ”
  &&  “ (best_2 <= INT_MAX) ”
  &&  “ (HuffmanOptimalCost input best_2 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) live_2 ) ”
  &&  “ (HuffmanResidualOptimum input live_2 cost ) ”
  &&  “ (FruitHeap remaining ) ”
  &&  “ (FruitHeapRemove live_2 remaining retval ) ”
  &&  (IntArray.full weights n input )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) 0 1 )
  **  (IntArray.seg (( &( "heap" ) ) + (0 * sizeof(INT))) 1 ((size - 1 ) + 1 ) remaining )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) ((size - 1 ) + 1 ) 10001 )
) \/
(
forall (input: (@list Z)) (n: Z) (live: (@list Z)) (best: Z) (size: Z) (cost: Z) (retval: Z) (after: (@list Z))  (PreH1 : (FruitHeap after )) (PreH2 : (FruitHeapRemove live after retval )) (PreH3 : (size > 1)) (PreH4 : (1 <= n)) (PreH5 : (n <= 10000)) (PreH6 : ((@Forall Z) (Z.le (1)) input )) (PreH7 : ((@Forall Z) (Z.ge (20000)) input )) (PreH8 : (0 <= best)) (PreH9 : (best <= INT_MAX)) (PreH10 : (HuffmanOptimalCost input best )) (PreH11 : (2 <= size)) (PreH12 : (size <= n)) (PreH13 : (0 <= cost)) (PreH14 : (cost <= (200000000 * (n - size ) ))) (PreH15 : ((@Forall Z) (Z.le (1)) live )) (PreH16 : (FruitHeap live )) (PreH17 : (HuffmanResidualOptimum input live cost )),
  (IntArray.seg (( &( "heap" ) ) + (0 * sizeof(INT))) 1 size after )
|--
  EX (live_2: (@list Z))  (remaining: (@list Z))  (best_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (1 <= (size - 1 )) ”
  &&  “ ((size - 1 ) < n) ”
  &&  “ (0 <= cost) ”
  &&  “ (cost <= (200000000 * ((n - (size - 1 ) ) - 1 ) )) ”
  &&  “ ((@Forall Z) (Z.le (1)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (20000)) input ) ”
  &&  “ (0 <= best_2) ”
  &&  “ (best_2 <= INT_MAX) ”
  &&  “ (HuffmanOptimalCost input best_2 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) live_2 ) ”
  &&  “ (HuffmanResidualOptimum input live_2 cost ) ”
  &&  “ (FruitHeap remaining ) ”
  &&  “ (FruitHeapRemove live_2 remaining retval ) ”
  &&  (IntArray.seg (( &( "heap" ) ) + (0 * sizeof(INT))) 1 ((size - 1 ) + 1 ) remaining )
).

Definition merge_fruits_entail_wit_5 :=
(
forall (input: (@list Z)) (weights: Z) (n: Z) (live: (@list Z)) (remaining: (@list Z)) (best: Z) (size: Z) (cost: Z) (first: Z) (retval: Z) (after: (@list Z))  (PreH1 : (FruitHeap after )) (PreH2 : (FruitHeapRemove remaining after retval )) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (1 <= size)) (PreH6 : (size < n)) (PreH7 : (0 <= cost)) (PreH8 : (cost <= (200000000 * ((n - size ) - 1 ) ))) (PreH9 : ((@Forall Z) (Z.le (1)) input )) (PreH10 : ((@Forall Z) (Z.ge (20000)) input )) (PreH11 : (0 <= best)) (PreH12 : (best <= INT_MAX)) (PreH13 : (HuffmanOptimalCost input best )) (PreH14 : ((@Forall Z) (Z.le (1)) live )) (PreH15 : (HuffmanResidualOptimum input live cost )) (PreH16 : (FruitHeap remaining )) (PreH17 : (FruitHeapRemove live remaining first )),
  (IntArray.seg (( &( "heap" ) ) + (0 * sizeof(INT))) 1 size after )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) size 10001 )
  **  (IntArray.full weights n input )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) 0 1 )
|--
  EX (live_2: (@list Z))  (remaining_2: (@list Z))  (rest: (@list Z))  (best_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (0 <= (size - 1 )) ”
  &&  “ ((size - 1 ) < (n - 1 )) ”
  &&  “ (0 <= cost) ”
  &&  “ (cost <= (200000000 * ((n - (size - 1 ) ) - 2 ) )) ”
  &&  “ ((@Forall Z) (Z.le (1)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (20000)) input ) ”
  &&  “ (0 <= best_2) ”
  &&  “ (best_2 <= INT_MAX) ”
  &&  “ (HuffmanOptimalCost input best_2 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) live_2 ) ”
  &&  “ (HuffmanResidualOptimum input live_2 cost ) ”
  &&  “ (FruitHeap rest ) ”
  &&  “ (FruitHeapRemove live_2 remaining_2 first ) ”
  &&  “ (FruitHeapRemove remaining_2 rest retval ) ”
  &&  “ (1 <= first) ”
  &&  “ (1 <= retval) ”
  &&  “ ((first + retval ) <= 200000000) ”
  &&  (IntArray.full weights n input )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) 0 1 )
  **  (IntArray.seg (( &( "heap" ) ) + (0 * sizeof(INT))) 1 ((size - 1 ) + 1 ) rest )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) ((size - 1 ) + 1 ) 10001 )
) \/
(
forall (input: (@list Z)) (n: Z) (live: (@list Z)) (remaining: (@list Z)) (best: Z) (size: Z) (cost: Z) (first: Z) (retval: Z) (after: (@list Z))  (PreH1 : (FruitHeap after )) (PreH2 : (FruitHeapRemove remaining after retval )) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (1 <= size)) (PreH6 : (size < n)) (PreH7 : (0 <= cost)) (PreH8 : (cost <= (200000000 * ((n - size ) - 1 ) ))) (PreH9 : ((@Forall Z) (Z.le (1)) input )) (PreH10 : ((@Forall Z) (Z.ge (20000)) input )) (PreH11 : (0 <= best)) (PreH12 : (best <= INT_MAX)) (PreH13 : (HuffmanOptimalCost input best )) (PreH14 : ((@Forall Z) (Z.le (1)) live )) (PreH15 : (HuffmanResidualOptimum input live cost )) (PreH16 : (FruitHeap remaining )) (PreH17 : (FruitHeapRemove live remaining first )),
  (IntArray.seg (( &( "heap" ) ) + (0 * sizeof(INT))) 1 size after )
|--
  EX (live_2: (@list Z))  (remaining_2: (@list Z))  (rest: (@list Z))  (best_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (0 <= (size - 1 )) ”
  &&  “ ((size - 1 ) < (n - 1 )) ”
  &&  “ (0 <= cost) ”
  &&  “ (cost <= (200000000 * ((n - (size - 1 ) ) - 2 ) )) ”
  &&  “ ((@Forall Z) (Z.le (1)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (20000)) input ) ”
  &&  “ (0 <= best_2) ”
  &&  “ (best_2 <= INT_MAX) ”
  &&  “ (HuffmanOptimalCost input best_2 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) live_2 ) ”
  &&  “ (HuffmanResidualOptimum input live_2 cost ) ”
  &&  “ (FruitHeap rest ) ”
  &&  “ (FruitHeapRemove live_2 remaining_2 first ) ”
  &&  “ (FruitHeapRemove remaining_2 rest retval ) ”
  &&  “ (1 <= first) ”
  &&  “ (1 <= retval) ”
  &&  “ ((first + retval ) <= 200000000) ”
  &&  (IntArray.seg (( &( "heap" ) ) + (0 * sizeof(INT))) 1 ((size - 1 ) + 1 ) rest )
).

Definition merge_fruits_entail_wit_6 :=
forall (input: (@list Z)) (weights: Z) (n: Z) (live: (@list Z)) (remaining: (@list Z)) (rest: (@list Z)) (best: Z) (size: Z) (cost: Z) (first: Z) (second: Z) (after: (@list Z))  (PreH1 : (FruitHeap after )) (PreH2 : ((@Permutation Z) ((@cons Z) ((first + second )) (rest)) after )) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (0 <= size)) (PreH6 : (size < (n - 1 ))) (PreH7 : (0 <= cost)) (PreH8 : (cost <= (200000000 * ((n - size ) - 2 ) ))) (PreH9 : ((@Forall Z) (Z.le (1)) input )) (PreH10 : ((@Forall Z) (Z.ge (20000)) input )) (PreH11 : (0 <= best)) (PreH12 : (best <= INT_MAX)) (PreH13 : (HuffmanOptimalCost input best )) (PreH14 : ((@Forall Z) (Z.le (1)) live )) (PreH15 : (HuffmanResidualOptimum input live cost )) (PreH16 : (FruitHeap rest )) (PreH17 : (FruitHeapRemove live remaining first )) (PreH18 : (FruitHeapRemove remaining rest second )) (PreH19 : (1 <= first)) (PreH20 : (1 <= second)) (PreH21 : ((first + second ) <= 200000000)),
  (IntArray.seg (( &( "heap" ) ) + (0 * sizeof(INT))) 1 (size + 2 ) after )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) (size + 2 ) 10001 )
  **  (IntArray.full weights n input )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) 0 1 )
|--
  (EX (live_2: (@list Z))  (best_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ ((@Forall Z) (Z.le (1)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (20000)) input ) ”
  &&  “ (0 <= best_2) ”
  &&  “ (best_2 <= INT_MAX) ”
  &&  “ (HuffmanOptimalCost input best_2 ) ”
  &&  “ (2 <= (size + 1 )) ”
  &&  “ ((size + 1 ) <= n) ”
  &&  “ (0 <= (cost + (first + second ) )) ”
  &&  “ ((cost + (first + second ) ) <= (200000000 * (n - (size + 1 ) ) )) ”
  &&  “ ((@Forall Z) (Z.le (1)) live_2 ) ”
  &&  “ (FruitHeap live_2 ) ”
  &&  “ (HuffmanResidualOptimum input live_2 (cost + (first + second ) ) ) ”
  &&  (IntArray.full weights n input )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) 0 1 )
  **  (IntArray.seg (( &( "heap" ) ) + (0 * sizeof(INT))) 1 ((size + 1 ) + 1 ) live_2 )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) ((size + 1 ) + 1 ) 10001 ))
  ||
  (“ (1 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ ((size + 1 ) = 1) ”
  &&  “ (0 <= (cost + (first + second ) )) ”
  &&  “ ((cost + (first + second ) ) <= INT_MAX) ”
  &&  “ (HuffmanOptimalCost input (cost + (first + second ) ) ) ”
  &&  (IntArray.full weights n input )
  **  (IntArray.undef_full ( &( "heap" ) ) 10001 ))
.

Definition merge_fruits_return_wit_1 :=
forall (input: (@list Z)) (weights: Z) (n: Z) (size: Z) (cost: Z)  (PreH1 : (size <= 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (size = 1)) (PreH5 : (0 <= cost)) (PreH6 : (cost <= INT_MAX)) (PreH7 : (HuffmanOptimalCost input cost )),
  (IntArray.full weights n input )
|--
  “ (HuffmanOptimalCost input cost ) ”
  &&  (IntArray.full weights n input )
.

Definition merge_fruits_partial_solve_wit_1 :=
forall (input: (@list Z)) (weights: Z) (n: Z) (live: (@list Z)) (best: Z) (size: Z)  (PreH1 : (size < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : ((@Forall Z) (Z.le (1)) input )) (PreH5 : ((@Forall Z) (Z.ge (20000)) input )) (PreH6 : (0 <= best)) (PreH7 : (best <= INT_MAX)) (PreH8 : (HuffmanOptimalCost input best )) (PreH9 : (0 <= size)) (PreH10 : (size <= n)) (PreH11 : (FruitHeap live )) (PreH12 : ((@Permutation Z) ((@sublist Z) (0) (size) (input)) live )),
  (IntArray.full weights n input )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) 0 1 )
  **  (IntArray.seg (( &( "heap" ) ) + (0 * sizeof(INT))) 1 (size + 1 ) live )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) (size + 1 ) 10001 )
|--
  “ (size < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ ((@Forall Z) (Z.le (1)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (20000)) input ) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= INT_MAX) ”
  &&  “ (HuffmanOptimalCost input best ) ”
  &&  “ (0 <= size) ”
  &&  “ (size <= n) ”
  &&  “ (FruitHeap live ) ”
  &&  “ ((@Permutation Z) ((@sublist Z) (0) (size) (input)) live ) ”
  &&  (((weights + (size * sizeof(INT)))) # Int  |-> (Znth size input 0))
  **  (IntArray.missing_i weights size 0 n input )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) 0 1 )
  **  (IntArray.seg (( &( "heap" ) ) + (0 * sizeof(INT))) 1 (size + 1 ) live )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) (size + 1 ) 10001 )
.

Definition merge_fruits_partial_solve_wit_2 :=
forall (input: (@list Z)) (weights: Z) (n: Z) (live: (@list Z)) (best: Z) (size: Z)  (PreH1 : (size < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : ((@Forall Z) (Z.le (1)) input )) (PreH5 : ((@Forall Z) (Z.ge (20000)) input )) (PreH6 : (0 <= best)) (PreH7 : (best <= INT_MAX)) (PreH8 : (HuffmanOptimalCost input best )) (PreH9 : (0 <= size)) (PreH10 : (size <= n)) (PreH11 : (FruitHeap live )) (PreH12 : ((@Permutation Z) ((@sublist Z) (0) (size) (input)) live )),
  (IntArray.full weights n input )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) 0 1 )
  **  (IntArray.seg (( &( "heap" ) ) + (0 * sizeof(INT))) 1 (size + 1 ) live )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) (size + 1 ) 10001 )
|--
  “ (0 <= size) ”
  &&  “ (size < 10000) ”
  &&  “ ((size + 1 ) = (size + 1 )) ”
  &&  “ (FruitHeap live ) ”
  &&  “ (size < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ ((@Forall Z) (Z.le (1)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (20000)) input ) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= INT_MAX) ”
  &&  “ (HuffmanOptimalCost input best ) ”
  &&  “ (0 <= size) ”
  &&  “ (size <= n) ”
  &&  “ (FruitHeap live ) ”
  &&  “ ((@Permutation Z) ((@sublist Z) (0) (size) (input)) live ) ”
  &&  (IntArray.seg (( &( "heap" ) ) + (0 * sizeof(INT))) 1 (size + 1 ) live )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) (size + 1 ) 10001 )
  **  (IntArray.full weights n input )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) 0 1 )
.

Definition merge_fruits_partial_solve_wit_3 :=
forall (input: (@list Z)) (weights: Z) (n: Z) (live: (@list Z)) (best: Z) (size: Z) (cost: Z)  (PreH1 : (size > 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : ((@Forall Z) (Z.le (1)) input )) (PreH5 : ((@Forall Z) (Z.ge (20000)) input )) (PreH6 : (0 <= best)) (PreH7 : (best <= INT_MAX)) (PreH8 : (HuffmanOptimalCost input best )) (PreH9 : (2 <= size)) (PreH10 : (size <= n)) (PreH11 : (0 <= cost)) (PreH12 : (cost <= (200000000 * (n - size ) ))) (PreH13 : ((@Forall Z) (Z.le (1)) live )) (PreH14 : (FruitHeap live )) (PreH15 : (HuffmanResidualOptimum input live cost )),
  (IntArray.full weights n input )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) 0 1 )
  **  (IntArray.seg (( &( "heap" ) ) + (0 * sizeof(INT))) 1 (size + 1 ) live )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) (size + 1 ) 10001 )
|--
  “ (1 <= size) ”
  &&  “ (size <= 10000) ”
  &&  “ ((size + 1 ) = (size + 1 )) ”
  &&  “ (FruitHeap live ) ”
  &&  “ (size > 1) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ ((@Forall Z) (Z.le (1)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (20000)) input ) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= INT_MAX) ”
  &&  “ (HuffmanOptimalCost input best ) ”
  &&  “ (2 <= size) ”
  &&  “ (size <= n) ”
  &&  “ (0 <= cost) ”
  &&  “ (cost <= (200000000 * (n - size ) )) ”
  &&  “ ((@Forall Z) (Z.le (1)) live ) ”
  &&  “ (FruitHeap live ) ”
  &&  “ (HuffmanResidualOptimum input live cost ) ”
  &&  (IntArray.seg (( &( "heap" ) ) + (0 * sizeof(INT))) 1 (size + 1 ) live )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) (size + 1 ) 10001 )
  **  (IntArray.full weights n input )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) 0 1 )
.

Definition merge_fruits_partial_solve_wit_4 :=
forall (input: (@list Z)) (weights: Z) (n: Z) (live: (@list Z)) (remaining: (@list Z)) (best: Z) (size: Z) (cost: Z) (first: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (1 <= size)) (PreH4 : (size < n)) (PreH5 : (0 <= cost)) (PreH6 : (cost <= (200000000 * ((n - size ) - 1 ) ))) (PreH7 : ((@Forall Z) (Z.le (1)) input )) (PreH8 : ((@Forall Z) (Z.ge (20000)) input )) (PreH9 : (0 <= best)) (PreH10 : (best <= INT_MAX)) (PreH11 : (HuffmanOptimalCost input best )) (PreH12 : ((@Forall Z) (Z.le (1)) live )) (PreH13 : (HuffmanResidualOptimum input live cost )) (PreH14 : (FruitHeap remaining )) (PreH15 : (FruitHeapRemove live remaining first )),
  (IntArray.full weights n input )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) 0 1 )
  **  (IntArray.seg (( &( "heap" ) ) + (0 * sizeof(INT))) 1 (size + 1 ) remaining )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) (size + 1 ) 10001 )
|--
  “ (1 <= size) ”
  &&  “ (size <= 10000) ”
  &&  “ ((size + 1 ) = (size + 1 )) ”
  &&  “ (FruitHeap remaining ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (1 <= size) ”
  &&  “ (size < n) ”
  &&  “ (0 <= cost) ”
  &&  “ (cost <= (200000000 * ((n - size ) - 1 ) )) ”
  &&  “ ((@Forall Z) (Z.le (1)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (20000)) input ) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= INT_MAX) ”
  &&  “ (HuffmanOptimalCost input best ) ”
  &&  “ ((@Forall Z) (Z.le (1)) live ) ”
  &&  “ (HuffmanResidualOptimum input live cost ) ”
  &&  “ (FruitHeap remaining ) ”
  &&  “ (FruitHeapRemove live remaining first ) ”
  &&  (IntArray.seg (( &( "heap" ) ) + (0 * sizeof(INT))) 1 (size + 1 ) remaining )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) (size + 1 ) 10001 )
  **  (IntArray.full weights n input )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) 0 1 )
.

Definition merge_fruits_partial_solve_wit_5 :=
forall (input: (@list Z)) (weights: Z) (n: Z) (live: (@list Z)) (remaining: (@list Z)) (rest: (@list Z)) (best: Z) (size: Z) (cost: Z) (first: Z) (second: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (0 <= size)) (PreH4 : (size < (n - 1 ))) (PreH5 : (0 <= cost)) (PreH6 : (cost <= (200000000 * ((n - size ) - 2 ) ))) (PreH7 : ((@Forall Z) (Z.le (1)) input )) (PreH8 : ((@Forall Z) (Z.ge (20000)) input )) (PreH9 : (0 <= best)) (PreH10 : (best <= INT_MAX)) (PreH11 : (HuffmanOptimalCost input best )) (PreH12 : ((@Forall Z) (Z.le (1)) live )) (PreH13 : (HuffmanResidualOptimum input live cost )) (PreH14 : (FruitHeap rest )) (PreH15 : (FruitHeapRemove live remaining first )) (PreH16 : (FruitHeapRemove remaining rest second )) (PreH17 : (1 <= first)) (PreH18 : (1 <= second)) (PreH19 : ((first + second ) <= 200000000)),
  (IntArray.full weights n input )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) 0 1 )
  **  (IntArray.seg (( &( "heap" ) ) + (0 * sizeof(INT))) 1 (size + 1 ) rest )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) (size + 1 ) 10001 )
|--
  “ (0 <= size) ”
  &&  “ (size < 10000) ”
  &&  “ ((size + 1 ) = (size + 1 )) ”
  &&  “ (FruitHeap rest ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (0 <= size) ”
  &&  “ (size < (n - 1 )) ”
  &&  “ (0 <= cost) ”
  &&  “ (cost <= (200000000 * ((n - size ) - 2 ) )) ”
  &&  “ ((@Forall Z) (Z.le (1)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (20000)) input ) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= INT_MAX) ”
  &&  “ (HuffmanOptimalCost input best ) ”
  &&  “ ((@Forall Z) (Z.le (1)) live ) ”
  &&  “ (HuffmanResidualOptimum input live cost ) ”
  &&  “ (FruitHeap rest ) ”
  &&  “ (FruitHeapRemove live remaining first ) ”
  &&  “ (FruitHeapRemove remaining rest second ) ”
  &&  “ (1 <= first) ”
  &&  “ (1 <= second) ”
  &&  “ ((first + second ) <= 200000000) ”
  &&  (IntArray.seg (( &( "heap" ) ) + (0 * sizeof(INT))) 1 (size + 1 ) rest )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) (size + 1 ) 10001 )
  **  (IntArray.full weights n input )
  **  (IntArray.undef_seg (( &( "heap" ) ) + (0 * sizeof(INT))) 0 1 )
.

Module Type VC_Correct.


Axiom proof_of_heap_push_safety_wit_1 : heap_push_safety_wit_1.
Axiom proof_of_heap_push_safety_wit_2 : heap_push_safety_wit_2.
Axiom proof_of_heap_push_safety_wit_3 : heap_push_safety_wit_3.
Axiom proof_of_heap_push_safety_wit_4 : heap_push_safety_wit_4.
Axiom proof_of_heap_push_safety_wit_5 : heap_push_safety_wit_5.
Axiom proof_of_heap_push_safety_wit_6 : heap_push_safety_wit_6.
Axiom proof_of_heap_push_safety_wit_7 : heap_push_safety_wit_7.
Axiom proof_of_heap_push_safety_wit_8 : heap_push_safety_wit_8.
Axiom proof_of_heap_push_safety_wit_9 : heap_push_safety_wit_9.
Axiom proof_of_heap_push_safety_wit_10 : heap_push_safety_wit_10.
Axiom proof_of_heap_push_safety_wit_11 : heap_push_safety_wit_11.
Axiom proof_of_heap_push_safety_wit_12 : heap_push_safety_wit_12.
Axiom proof_of_heap_push_safety_wit_13 : heap_push_safety_wit_13.
Axiom proof_of_heap_push_safety_wit_14 : heap_push_safety_wit_14.
Axiom proof_of_heap_push_safety_wit_15 : heap_push_safety_wit_15.
Axiom proof_of_heap_push_safety_wit_16 : heap_push_safety_wit_16.
Axiom proof_of_heap_push_safety_wit_17 : heap_push_safety_wit_17.
Axiom proof_of_heap_push_safety_wit_18 : heap_push_safety_wit_18.
Axiom proof_of_heap_push_safety_wit_19 : heap_push_safety_wit_19.
Axiom proof_of_heap_push_safety_wit_20 : heap_push_safety_wit_20.
Axiom proof_of_heap_push_safety_wit_21 : heap_push_safety_wit_21.
Axiom proof_of_heap_push_entail_wit_1 : heap_push_entail_wit_1.
Axiom proof_of_heap_push_entail_wit_2_1 : heap_push_entail_wit_2_1.
Axiom proof_of_heap_push_entail_wit_2_2 : heap_push_entail_wit_2_2.
Axiom proof_of_heap_push_return_wit_1 : heap_push_return_wit_1.
Axiom proof_of_heap_push_return_wit_2 : heap_push_return_wit_2.
Axiom proof_of_heap_push_return_wit_3 : heap_push_return_wit_3.
Axiom proof_of_heap_push_return_wit_4 : heap_push_return_wit_4.
Axiom proof_of_heap_push_return_wit_5 : heap_push_return_wit_5.
Axiom proof_of_heap_push_partial_solve_wit_1 : heap_push_partial_solve_wit_1.
Axiom proof_of_heap_push_partial_solve_wit_2 : heap_push_partial_solve_wit_2.
Axiom proof_of_heap_push_partial_solve_wit_3 : heap_push_partial_solve_wit_3.
Axiom proof_of_heap_push_partial_solve_wit_4 : heap_push_partial_solve_wit_4.
Axiom proof_of_heap_push_partial_solve_wit_5 : heap_push_partial_solve_wit_5.
Axiom proof_of_heap_push_partial_solve_wit_6 : heap_push_partial_solve_wit_6.
Axiom proof_of_heap_push_partial_solve_wit_7 : heap_push_partial_solve_wit_7.
Axiom proof_of_heap_push_partial_solve_wit_8 : heap_push_partial_solve_wit_8.
Axiom proof_of_heap_push_partial_solve_wit_9 : heap_push_partial_solve_wit_9.
Axiom proof_of_heap_push_partial_solve_wit_10 : heap_push_partial_solve_wit_10.
Axiom proof_of_heap_push_partial_solve_wit_11 : heap_push_partial_solve_wit_11.
Axiom proof_of_heap_pop_safety_wit_1 : heap_pop_safety_wit_1.
Axiom proof_of_heap_pop_safety_wit_2 : heap_pop_safety_wit_2.
Axiom proof_of_heap_pop_safety_wit_3 : heap_pop_safety_wit_3.
Axiom proof_of_heap_pop_safety_wit_4 : heap_pop_safety_wit_4.
Axiom proof_of_heap_pop_safety_wit_5 : heap_pop_safety_wit_5.
Axiom proof_of_heap_pop_safety_wit_6 : heap_pop_safety_wit_6.
Axiom proof_of_heap_pop_safety_wit_7 : heap_pop_safety_wit_7.
Axiom proof_of_heap_pop_safety_wit_8 : heap_pop_safety_wit_8.
Axiom proof_of_heap_pop_safety_wit_9 : heap_pop_safety_wit_9.
Axiom proof_of_heap_pop_safety_wit_10 : heap_pop_safety_wit_10.
Axiom proof_of_heap_pop_safety_wit_11 : heap_pop_safety_wit_11.
Axiom proof_of_heap_pop_safety_wit_12 : heap_pop_safety_wit_12.
Axiom proof_of_heap_pop_safety_wit_13 : heap_pop_safety_wit_13.
Axiom proof_of_heap_pop_safety_wit_14 : heap_pop_safety_wit_14.
Axiom proof_of_heap_pop_safety_wit_15 : heap_pop_safety_wit_15.
Axiom proof_of_heap_pop_safety_wit_16 : heap_pop_safety_wit_16.
Axiom proof_of_heap_pop_safety_wit_17 : heap_pop_safety_wit_17.
Axiom proof_of_heap_pop_safety_wit_18 : heap_pop_safety_wit_18.
Axiom proof_of_heap_pop_safety_wit_19 : heap_pop_safety_wit_19.
Axiom proof_of_heap_pop_safety_wit_20 : heap_pop_safety_wit_20.
Axiom proof_of_heap_pop_safety_wit_21 : heap_pop_safety_wit_21.
Axiom proof_of_heap_pop_safety_wit_22 : heap_pop_safety_wit_22.
Axiom proof_of_heap_pop_entail_wit_1 : heap_pop_entail_wit_1.
Axiom proof_of_heap_pop_entail_wit_2_1 : heap_pop_entail_wit_2_1.
Axiom proof_of_heap_pop_entail_wit_2_2 : heap_pop_entail_wit_2_2.
Axiom proof_of_heap_pop_entail_wit_2_3 : heap_pop_entail_wit_2_3.
Axiom proof_of_heap_pop_entail_wit_2_4 : heap_pop_entail_wit_2_4.
Axiom proof_of_heap_pop_entail_wit_2_5 : heap_pop_entail_wit_2_5.
Axiom proof_of_heap_pop_entail_wit_2_6 : heap_pop_entail_wit_2_6.
Axiom proof_of_heap_pop_return_wit_1 : heap_pop_return_wit_1.
Axiom proof_of_heap_pop_return_wit_2 : heap_pop_return_wit_2.
Axiom proof_of_heap_pop_return_wit_3 : heap_pop_return_wit_3.
Axiom proof_of_heap_pop_return_wit_4 : heap_pop_return_wit_4.
Axiom proof_of_heap_pop_return_wit_5 : heap_pop_return_wit_5.
Axiom proof_of_heap_pop_return_wit_6 : heap_pop_return_wit_6.
Axiom proof_of_heap_pop_return_wit_7 : heap_pop_return_wit_7.
Axiom proof_of_heap_pop_return_wit_8 : heap_pop_return_wit_8.
Axiom proof_of_heap_pop_partial_solve_wit_1 : heap_pop_partial_solve_wit_1.
Axiom proof_of_heap_pop_partial_solve_wit_2 : heap_pop_partial_solve_wit_2.
Axiom proof_of_heap_pop_partial_solve_wit_3 : heap_pop_partial_solve_wit_3.
Axiom proof_of_heap_pop_partial_solve_wit_4 : heap_pop_partial_solve_wit_4.
Axiom proof_of_heap_pop_partial_solve_wit_5 : heap_pop_partial_solve_wit_5.
Axiom proof_of_heap_pop_partial_solve_wit_6 : heap_pop_partial_solve_wit_6.
Axiom proof_of_heap_pop_partial_solve_wit_7 : heap_pop_partial_solve_wit_7.
Axiom proof_of_heap_pop_partial_solve_wit_8 : heap_pop_partial_solve_wit_8.
Axiom proof_of_heap_pop_partial_solve_wit_9 : heap_pop_partial_solve_wit_9.
Axiom proof_of_heap_pop_partial_solve_wit_10 : heap_pop_partial_solve_wit_10.
Axiom proof_of_heap_pop_partial_solve_wit_11 : heap_pop_partial_solve_wit_11.
Axiom proof_of_heap_pop_partial_solve_wit_12 : heap_pop_partial_solve_wit_12.
Axiom proof_of_heap_pop_partial_solve_wit_13 : heap_pop_partial_solve_wit_13.
Axiom proof_of_heap_pop_partial_solve_wit_14 : heap_pop_partial_solve_wit_14.
Axiom proof_of_heap_pop_partial_solve_wit_15 : heap_pop_partial_solve_wit_15.
Axiom proof_of_heap_pop_partial_solve_wit_16 : heap_pop_partial_solve_wit_16.
Axiom proof_of_heap_pop_partial_solve_wit_17 : heap_pop_partial_solve_wit_17.
Axiom proof_of_heap_pop_partial_solve_wit_18 : heap_pop_partial_solve_wit_18.
Axiom proof_of_heap_pop_partial_solve_wit_19 : heap_pop_partial_solve_wit_19.
Axiom proof_of_heap_pop_partial_solve_wit_20 : heap_pop_partial_solve_wit_20.
Axiom proof_of_heap_pop_partial_solve_wit_21 : heap_pop_partial_solve_wit_21.
Axiom proof_of_heap_pop_partial_solve_wit_22 : heap_pop_partial_solve_wit_22.
Axiom proof_of_heap_pop_partial_solve_wit_23 : heap_pop_partial_solve_wit_23.
Axiom proof_of_heap_pop_partial_solve_wit_24 : heap_pop_partial_solve_wit_24.
Axiom proof_of_heap_pop_partial_solve_wit_25 : heap_pop_partial_solve_wit_25.
Axiom proof_of_heap_pop_partial_solve_wit_26 : heap_pop_partial_solve_wit_26.
Axiom proof_of_heap_pop_partial_solve_wit_27 : heap_pop_partial_solve_wit_27.
Axiom proof_of_heap_pop_partial_solve_wit_28 : heap_pop_partial_solve_wit_28.
Axiom proof_of_heap_pop_partial_solve_wit_29 : heap_pop_partial_solve_wit_29.
Axiom proof_of_heap_pop_partial_solve_wit_30 : heap_pop_partial_solve_wit_30.
Axiom proof_of_heap_pop_partial_solve_wit_31 : heap_pop_partial_solve_wit_31.
Axiom proof_of_heap_pop_partial_solve_wit_32 : heap_pop_partial_solve_wit_32.
Axiom proof_of_merge_fruits_safety_wit_1 : merge_fruits_safety_wit_1.
Axiom proof_of_merge_fruits_safety_wit_2 : merge_fruits_safety_wit_2.
Axiom proof_of_merge_fruits_safety_wit_3 : merge_fruits_safety_wit_3.
Axiom proof_of_merge_fruits_safety_wit_4 : merge_fruits_safety_wit_4.
Axiom proof_of_merge_fruits_safety_wit_5 : merge_fruits_safety_wit_5.
Axiom proof_of_merge_fruits_safety_wit_6 : merge_fruits_safety_wit_6.
Axiom proof_of_merge_fruits_safety_wit_7 : merge_fruits_safety_wit_7.
Axiom proof_of_merge_fruits_safety_wit_8 : merge_fruits_safety_wit_8.
Axiom proof_of_merge_fruits_safety_wit_9 : merge_fruits_safety_wit_9.
Axiom proof_of_merge_fruits_safety_wit_10 : merge_fruits_safety_wit_10.
Axiom proof_of_merge_fruits_safety_wit_11 : merge_fruits_safety_wit_11.
Axiom proof_of_merge_fruits_safety_wit_12 : merge_fruits_safety_wit_12.
Axiom proof_of_merge_fruits_safety_wit_13 : merge_fruits_safety_wit_13.
Axiom proof_of_merge_fruits_safety_wit_14 : merge_fruits_safety_wit_14.
Axiom proof_of_merge_fruits_safety_wit_15 : merge_fruits_safety_wit_15.
Axiom proof_of_merge_fruits_safety_wit_16 : merge_fruits_safety_wit_16.
Axiom proof_of_merge_fruits_safety_wit_17 : merge_fruits_safety_wit_17.
Axiom proof_of_merge_fruits_safety_wit_18 : merge_fruits_safety_wit_18.
Axiom proof_of_merge_fruits_safety_wit_19 : merge_fruits_safety_wit_19.
Axiom proof_of_merge_fruits_safety_wit_20 : merge_fruits_safety_wit_20.
Axiom proof_of_merge_fruits_entail_wit_1 : merge_fruits_entail_wit_1.
Axiom proof_of_merge_fruits_entail_wit_2 : merge_fruits_entail_wit_2.
Axiom proof_of_merge_fruits_entail_wit_3 : merge_fruits_entail_wit_3.
Axiom proof_of_merge_fruits_entail_wit_4 : merge_fruits_entail_wit_4.
Axiom proof_of_merge_fruits_entail_wit_5 : merge_fruits_entail_wit_5.
Axiom proof_of_merge_fruits_entail_wit_6 : merge_fruits_entail_wit_6.
Axiom proof_of_merge_fruits_return_wit_1 : merge_fruits_return_wit_1.
Axiom proof_of_merge_fruits_partial_solve_wit_1 : merge_fruits_partial_solve_wit_1.
Axiom proof_of_merge_fruits_partial_solve_wit_2 : merge_fruits_partial_solve_wit_2.
Axiom proof_of_merge_fruits_partial_solve_wit_3 : merge_fruits_partial_solve_wit_3.
Axiom proof_of_merge_fruits_partial_solve_wit_4 : merge_fruits_partial_solve_wit_4.
Axiom proof_of_merge_fruits_partial_solve_wit_5 : merge_fruits_partial_solve_wit_5.

End VC_Correct.
