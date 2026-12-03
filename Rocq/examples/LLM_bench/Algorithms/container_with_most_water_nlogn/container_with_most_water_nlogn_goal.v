From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.container_with_most_water_nlogn.container_with_most_water_nlogn_lib.
Local Open Scope sac.

(*----- Function mergeHeightIndexRunsNLogN -----*)

Definition mergeHeightIndexRunsNLogN_safety_wit_1 :=
forall (source_h: (@list Z)) (source_i: (@list Z)) (dest0_h: (@list Z)) (dest0_i: (@list Z)) (sourceHeight: Z) (sourceIndex: Z) (destinationHeight: Z) (destinationIndex: Z) (count: Z) (left: Z) (middle: Z) (right: Z) (dest_h: (@list Z)) (dest_i: (@list Z)) (i: Z) (j: Z) (output: Z)  (PreH1 : ((Znth i source_h 0) >= (Znth j source_h 0))) (PreH2 : (j < right)) (PreH3 : (i < middle)) (PreH4 : (((@Zlength Z) (source_h)) = count)) (PreH5 : (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h)))) (PreH6 : (((@Zlength Z) (dest0_h)) = count)) (PreH7 : (((@Zlength Z) (dest0_i)) = count)) (PreH8 : (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h)))) (PreH9 : (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i)))) (PreH10 : (0 <= left)) (PreH11 : (left <= i)) (PreH12 : (i <= middle)) (PreH13 : (middle <= j)) (PreH14 : (j <= right)) (PreH15 : (right <= count)) (PreH16 : (output = ((left + (i - left ) ) + (j - middle ) ))) (PreH17 : (left <= output)) (PreH18 : (output <= right)) (PreH19 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output )),
  (IntArray.full destinationIndex count ((@replace_Znth Z) (output) ((Znth i source_i 0)) (dest_i)) )
  **  (IntArray.full sourceIndex count source_i )
  **  (IntArray.full destinationHeight count ((@replace_Znth Z) (output) ((Znth i source_h 0)) (dest_h)) )
  **  (IntArray.full sourceHeight count source_h )
  **  ((( &( "sourceHeight" ) )) # Ptr  |-> sourceHeight)
  **  ((( &( "sourceIndex" ) )) # Ptr  |-> sourceIndex)
  **  ((( &( "destinationHeight" ) )) # Ptr  |-> destinationHeight)
  **  ((( &( "destinationIndex" ) )) # Ptr  |-> destinationIndex)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "output" ) )) # Int  |-> output)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition mergeHeightIndexRunsNLogN_safety_wit_2 :=
forall (source_h: (@list Z)) (source_i: (@list Z)) (dest0_h: (@list Z)) (dest0_i: (@list Z)) (sourceHeight: Z) (sourceIndex: Z) (destinationHeight: Z) (destinationIndex: Z) (count: Z) (left: Z) (middle: Z) (right: Z) (dest_h: (@list Z)) (dest_i: (@list Z)) (i: Z) (j: Z) (output: Z)  (PreH1 : ((Znth i source_h 0) < (Znth j source_h 0))) (PreH2 : (j < right)) (PreH3 : (i < middle)) (PreH4 : (((@Zlength Z) (source_h)) = count)) (PreH5 : (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h)))) (PreH6 : (((@Zlength Z) (dest0_h)) = count)) (PreH7 : (((@Zlength Z) (dest0_i)) = count)) (PreH8 : (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h)))) (PreH9 : (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i)))) (PreH10 : (0 <= left)) (PreH11 : (left <= i)) (PreH12 : (i <= middle)) (PreH13 : (middle <= j)) (PreH14 : (j <= right)) (PreH15 : (right <= count)) (PreH16 : (output = ((left + (i - left ) ) + (j - middle ) ))) (PreH17 : (left <= output)) (PreH18 : (output <= right)) (PreH19 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output )),
  (IntArray.full destinationIndex count ((@replace_Znth Z) (output) ((Znth j source_i 0)) (dest_i)) )
  **  (IntArray.full sourceIndex count source_i )
  **  (IntArray.full destinationHeight count ((@replace_Znth Z) (output) ((Znth j source_h 0)) (dest_h)) )
  **  (IntArray.full sourceHeight count source_h )
  **  ((( &( "sourceHeight" ) )) # Ptr  |-> sourceHeight)
  **  ((( &( "sourceIndex" ) )) # Ptr  |-> sourceIndex)
  **  ((( &( "destinationHeight" ) )) # Ptr  |-> destinationHeight)
  **  ((( &( "destinationIndex" ) )) # Ptr  |-> destinationIndex)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "output" ) )) # Int  |-> output)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition mergeHeightIndexRunsNLogN_safety_wit_3 :=
forall (source_h: (@list Z)) (source_i: (@list Z)) (dest0_h: (@list Z)) (dest0_i: (@list Z)) (sourceHeight: Z) (sourceIndex: Z) (destinationHeight: Z) (destinationIndex: Z) (count: Z) (left: Z) (middle: Z) (right: Z) (dest_h: (@list Z)) (dest_i: (@list Z)) (i: Z) (j: Z) (output: Z)  (PreH1 : ((Znth i source_h 0) >= (Znth j source_h 0))) (PreH2 : (j < right)) (PreH3 : (i < middle)) (PreH4 : (((@Zlength Z) (source_h)) = count)) (PreH5 : (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h)))) (PreH6 : (((@Zlength Z) (dest0_h)) = count)) (PreH7 : (((@Zlength Z) (dest0_i)) = count)) (PreH8 : (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h)))) (PreH9 : (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i)))) (PreH10 : (0 <= left)) (PreH11 : (left <= i)) (PreH12 : (i <= middle)) (PreH13 : (middle <= j)) (PreH14 : (j <= right)) (PreH15 : (right <= count)) (PreH16 : (output = ((left + (i - left ) ) + (j - middle ) ))) (PreH17 : (left <= output)) (PreH18 : (output <= right)) (PreH19 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output )),
  (IntArray.full destinationIndex count ((@replace_Znth Z) (output) ((Znth i source_i 0)) (dest_i)) )
  **  (IntArray.full sourceIndex count source_i )
  **  (IntArray.full destinationHeight count ((@replace_Znth Z) (output) ((Znth i source_h 0)) (dest_h)) )
  **  (IntArray.full sourceHeight count source_h )
  **  ((( &( "sourceHeight" ) )) # Ptr  |-> sourceHeight)
  **  ((( &( "sourceIndex" ) )) # Ptr  |-> sourceIndex)
  **  ((( &( "destinationHeight" ) )) # Ptr  |-> destinationHeight)
  **  ((( &( "destinationIndex" ) )) # Ptr  |-> destinationIndex)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "output" ) )) # Int  |-> output)
|--
  “ ((output + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (output + 1 )) ”
.

Definition mergeHeightIndexRunsNLogN_safety_wit_4 :=
forall (source_h: (@list Z)) (source_i: (@list Z)) (dest0_h: (@list Z)) (dest0_i: (@list Z)) (sourceHeight: Z) (sourceIndex: Z) (destinationHeight: Z) (destinationIndex: Z) (count: Z) (left: Z) (middle: Z) (right: Z) (dest_h: (@list Z)) (dest_i: (@list Z)) (i: Z) (j: Z) (output: Z)  (PreH1 : ((Znth i source_h 0) < (Znth j source_h 0))) (PreH2 : (j < right)) (PreH3 : (i < middle)) (PreH4 : (((@Zlength Z) (source_h)) = count)) (PreH5 : (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h)))) (PreH6 : (((@Zlength Z) (dest0_h)) = count)) (PreH7 : (((@Zlength Z) (dest0_i)) = count)) (PreH8 : (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h)))) (PreH9 : (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i)))) (PreH10 : (0 <= left)) (PreH11 : (left <= i)) (PreH12 : (i <= middle)) (PreH13 : (middle <= j)) (PreH14 : (j <= right)) (PreH15 : (right <= count)) (PreH16 : (output = ((left + (i - left ) ) + (j - middle ) ))) (PreH17 : (left <= output)) (PreH18 : (output <= right)) (PreH19 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output )),
  (IntArray.full destinationIndex count ((@replace_Znth Z) (output) ((Znth j source_i 0)) (dest_i)) )
  **  (IntArray.full sourceIndex count source_i )
  **  (IntArray.full destinationHeight count ((@replace_Znth Z) (output) ((Znth j source_h 0)) (dest_h)) )
  **  (IntArray.full sourceHeight count source_h )
  **  ((( &( "sourceHeight" ) )) # Ptr  |-> sourceHeight)
  **  ((( &( "sourceIndex" ) )) # Ptr  |-> sourceIndex)
  **  ((( &( "destinationHeight" ) )) # Ptr  |-> destinationHeight)
  **  ((( &( "destinationIndex" ) )) # Ptr  |-> destinationIndex)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> (j + 1 ))
  **  ((( &( "output" ) )) # Int  |-> output)
|--
  “ ((output + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (output + 1 )) ”
.

Definition mergeHeightIndexRunsNLogN_safety_wit_5 :=
forall (source_h: (@list Z)) (source_i: (@list Z)) (dest0_h: (@list Z)) (dest0_i: (@list Z)) (sourceHeight: Z) (sourceIndex: Z) (destinationHeight: Z) (destinationIndex: Z) (count: Z) (left: Z) (middle: Z) (right: Z) (dest_h: (@list Z)) (dest_i: (@list Z)) (i: Z) (j: Z) (output: Z)  (PreH1 : (i < middle)) (PreH2 : (((@Zlength Z) (source_h)) = count)) (PreH3 : (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h)))) (PreH4 : (((@Zlength Z) (dest0_h)) = count)) (PreH5 : (((@Zlength Z) (dest0_i)) = count)) (PreH6 : (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h)))) (PreH7 : (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i)))) (PreH8 : (i = middle)) (PreH9 : (0 <= left)) (PreH10 : (left <= i)) (PreH11 : (i <= middle)) (PreH12 : (middle <= j)) (PreH13 : (j <= right)) (PreH14 : (right <= count)) (PreH15 : (output = ((left + (i - left ) ) + (j - middle ) ))) (PreH16 : (left <= output)) (PreH17 : (output <= right)) (PreH18 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output )),
  ((( &( "sourceHeight" ) )) # Ptr  |-> sourceHeight)
  **  ((( &( "sourceIndex" ) )) # Ptr  |-> sourceIndex)
  **  ((( &( "destinationHeight" ) )) # Ptr  |-> destinationHeight)
  **  ((( &( "destinationIndex" ) )) # Ptr  |-> destinationIndex)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "output" ) )) # Int  |-> output)
  **  (IntArray.full sourceHeight count source_h )
  **  (IntArray.full sourceIndex count source_i )
  **  (IntArray.full destinationHeight count dest_h )
  **  (IntArray.full destinationIndex count dest_i )
|--
  “ False ”
.

Definition mergeHeightIndexRunsNLogN_safety_wit_6 :=
forall (source_h: (@list Z)) (source_i: (@list Z)) (dest0_h: (@list Z)) (dest0_i: (@list Z)) (sourceHeight: Z) (sourceIndex: Z) (destinationHeight: Z) (destinationIndex: Z) (count: Z) (left: Z) (middle: Z) (right: Z) (dest_h: (@list Z)) (dest_i: (@list Z)) (j: Z) (i: Z) (output: Z)  (PreH1 : (i < middle)) (PreH2 : (((@Zlength Z) (source_h)) = count)) (PreH3 : (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h)))) (PreH4 : (((@Zlength Z) (dest0_h)) = count)) (PreH5 : (((@Zlength Z) (dest0_i)) = count)) (PreH6 : (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h)))) (PreH7 : (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i)))) (PreH8 : (j = right)) (PreH9 : (0 <= left)) (PreH10 : (left <= i)) (PreH11 : (i <= middle)) (PreH12 : (middle <= j)) (PreH13 : (j <= right)) (PreH14 : (right <= count)) (PreH15 : (output = ((left + (i - left ) ) + (j - middle ) ))) (PreH16 : (left <= output)) (PreH17 : (output <= right)) (PreH18 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output )),
  (IntArray.full destinationIndex count ((@replace_Znth Z) (output) ((Znth i source_i 0)) (dest_i)) )
  **  (IntArray.full sourceIndex count source_i )
  **  (IntArray.full destinationHeight count ((@replace_Znth Z) (output) ((Znth i source_h 0)) (dest_h)) )
  **  (IntArray.full sourceHeight count source_h )
  **  ((( &( "sourceHeight" ) )) # Ptr  |-> sourceHeight)
  **  ((( &( "sourceIndex" ) )) # Ptr  |-> sourceIndex)
  **  ((( &( "destinationHeight" ) )) # Ptr  |-> destinationHeight)
  **  ((( &( "destinationIndex" ) )) # Ptr  |-> destinationIndex)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output" ) )) # Int  |-> output)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition mergeHeightIndexRunsNLogN_safety_wit_7 :=
forall (source_h: (@list Z)) (source_i: (@list Z)) (dest0_h: (@list Z)) (dest0_i: (@list Z)) (sourceHeight: Z) (sourceIndex: Z) (destinationHeight: Z) (destinationIndex: Z) (count: Z) (left: Z) (middle: Z) (right: Z) (dest_h: (@list Z)) (dest_i: (@list Z)) (j: Z) (i: Z) (output: Z)  (PreH1 : (i < middle)) (PreH2 : (((@Zlength Z) (source_h)) = count)) (PreH3 : (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h)))) (PreH4 : (((@Zlength Z) (dest0_h)) = count)) (PreH5 : (((@Zlength Z) (dest0_i)) = count)) (PreH6 : (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h)))) (PreH7 : (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i)))) (PreH8 : (j = right)) (PreH9 : (0 <= left)) (PreH10 : (left <= i)) (PreH11 : (i <= middle)) (PreH12 : (middle <= j)) (PreH13 : (j <= right)) (PreH14 : (right <= count)) (PreH15 : (output = ((left + (i - left ) ) + (j - middle ) ))) (PreH16 : (left <= output)) (PreH17 : (output <= right)) (PreH18 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output )),
  (IntArray.full destinationIndex count ((@replace_Znth Z) (output) ((Znth i source_i 0)) (dest_i)) )
  **  (IntArray.full sourceIndex count source_i )
  **  (IntArray.full destinationHeight count ((@replace_Znth Z) (output) ((Znth i source_h 0)) (dest_h)) )
  **  (IntArray.full sourceHeight count source_h )
  **  ((( &( "sourceHeight" ) )) # Ptr  |-> sourceHeight)
  **  ((( &( "sourceIndex" ) )) # Ptr  |-> sourceIndex)
  **  ((( &( "destinationHeight" ) )) # Ptr  |-> destinationHeight)
  **  ((( &( "destinationIndex" ) )) # Ptr  |-> destinationIndex)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "output" ) )) # Int  |-> output)
|--
  “ ((output + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (output + 1 )) ”
.

Definition mergeHeightIndexRunsNLogN_safety_wit_8 :=
forall (source_h: (@list Z)) (source_i: (@list Z)) (dest0_h: (@list Z)) (dest0_i: (@list Z)) (sourceHeight: Z) (sourceIndex: Z) (destinationHeight: Z) (destinationIndex: Z) (count: Z) (left: Z) (middle: Z) (right: Z) (dest_h: (@list Z)) (dest_i: (@list Z)) (i: Z) (j: Z) (output: Z)  (PreH1 : (j < right)) (PreH2 : (((@Zlength Z) (source_h)) = count)) (PreH3 : (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h)))) (PreH4 : (((@Zlength Z) (dest0_h)) = count)) (PreH5 : (((@Zlength Z) (dest0_i)) = count)) (PreH6 : (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h)))) (PreH7 : (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i)))) (PreH8 : (i = middle)) (PreH9 : (0 <= left)) (PreH10 : (left <= i)) (PreH11 : (i <= middle)) (PreH12 : (middle <= j)) (PreH13 : (j <= right)) (PreH14 : (right <= count)) (PreH15 : (output = ((left + (i - left ) ) + (j - middle ) ))) (PreH16 : (left <= output)) (PreH17 : (output <= right)) (PreH18 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output )),
  (IntArray.full destinationIndex count ((@replace_Znth Z) (output) ((Znth j source_i 0)) (dest_i)) )
  **  (IntArray.full sourceIndex count source_i )
  **  (IntArray.full destinationHeight count ((@replace_Znth Z) (output) ((Znth j source_h 0)) (dest_h)) )
  **  (IntArray.full sourceHeight count source_h )
  **  ((( &( "sourceHeight" ) )) # Ptr  |-> sourceHeight)
  **  ((( &( "sourceIndex" ) )) # Ptr  |-> sourceIndex)
  **  ((( &( "destinationHeight" ) )) # Ptr  |-> destinationHeight)
  **  ((( &( "destinationIndex" ) )) # Ptr  |-> destinationIndex)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "output" ) )) # Int  |-> output)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition mergeHeightIndexRunsNLogN_safety_wit_9 :=
forall (source_h: (@list Z)) (source_i: (@list Z)) (dest0_h: (@list Z)) (dest0_i: (@list Z)) (sourceHeight: Z) (sourceIndex: Z) (destinationHeight: Z) (destinationIndex: Z) (count: Z) (left: Z) (middle: Z) (right: Z) (dest_h: (@list Z)) (dest_i: (@list Z)) (i: Z) (j: Z) (output: Z)  (PreH1 : (j < right)) (PreH2 : (((@Zlength Z) (source_h)) = count)) (PreH3 : (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h)))) (PreH4 : (((@Zlength Z) (dest0_h)) = count)) (PreH5 : (((@Zlength Z) (dest0_i)) = count)) (PreH6 : (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h)))) (PreH7 : (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i)))) (PreH8 : (i = middle)) (PreH9 : (0 <= left)) (PreH10 : (left <= i)) (PreH11 : (i <= middle)) (PreH12 : (middle <= j)) (PreH13 : (j <= right)) (PreH14 : (right <= count)) (PreH15 : (output = ((left + (i - left ) ) + (j - middle ) ))) (PreH16 : (left <= output)) (PreH17 : (output <= right)) (PreH18 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output )),
  (IntArray.full destinationIndex count ((@replace_Znth Z) (output) ((Znth j source_i 0)) (dest_i)) )
  **  (IntArray.full sourceIndex count source_i )
  **  (IntArray.full destinationHeight count ((@replace_Znth Z) (output) ((Znth j source_h 0)) (dest_h)) )
  **  (IntArray.full sourceHeight count source_h )
  **  ((( &( "sourceHeight" ) )) # Ptr  |-> sourceHeight)
  **  ((( &( "sourceIndex" ) )) # Ptr  |-> sourceIndex)
  **  ((( &( "destinationHeight" ) )) # Ptr  |-> destinationHeight)
  **  ((( &( "destinationIndex" ) )) # Ptr  |-> destinationIndex)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> (j + 1 ))
  **  ((( &( "output" ) )) # Int  |-> output)
|--
  “ ((output + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (output + 1 )) ”
.

Definition mergeHeightIndexRunsNLogN_entail_wit_1 :=
(
forall (source_h: (@list Z)) (source_i: (@list Z)) (dest0_h: (@list Z)) (dest0_i: (@list Z)) (sourceHeight: Z) (sourceIndex: Z) (destinationHeight: Z) (destinationIndex: Z) (count: Z) (left: Z) (middle: Z) (right: Z)  (PreH1 : (((@Zlength Z) (source_h)) = count)) (PreH2 : (((@Zlength Z) (source_i)) = count)) (PreH3 : (((@Zlength Z) (dest0_h)) = count)) (PreH4 : (((@Zlength Z) (dest0_i)) = count)) (PreH5 : (0 <= left)) (PreH6 : (left <= middle)) (PreH7 : (middle <= right)) (PreH8 : (right <= count)) (PreH9 : (HeightIndexRangeDescendingNLogN source_h left middle )) (PreH10 : (HeightIndexRangeDescendingNLogN source_h middle right )),
  (IntArray.full sourceHeight count source_h )
  **  (IntArray.full sourceIndex count source_i )
  **  (IntArray.full destinationHeight count dest0_h )
  **  (IntArray.full destinationIndex count dest0_i )
|--
  EX (dest_h: (@list Z))  (dest_i: (@list Z)) ,
  “ (((@Zlength Z) (source_h)) = count) ”
  &&  “ (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h))) ”
  &&  “ (((@Zlength Z) (dest0_h)) = count) ”
  &&  “ (((@Zlength Z) (dest0_i)) = count) ”
  &&  “ (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h))) ”
  &&  “ (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i))) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= left) ”
  &&  “ (left <= middle) ”
  &&  “ (middle <= middle) ”
  &&  “ (middle <= right) ”
  &&  “ (right <= count) ”
  &&  “ (left = ((left + (left - left ) ) + (middle - middle ) )) ”
  &&  “ (left <= left) ”
  &&  “ (left <= right) ”
  &&  “ (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right left middle left ) ”
  &&  (IntArray.full sourceHeight count source_h )
  **  (IntArray.full sourceIndex count source_i )
  **  (IntArray.full destinationHeight count dest_h )
  **  (IntArray.full destinationIndex count dest_i )
) \/
(
forall (source_h: (@list Z)) (source_i: (@list Z)) (dest0_h: (@list Z)) (dest0_i: (@list Z)) (count: Z) (left: Z) (middle: Z) (right: Z)  (PreH1 : (((@Zlength Z) (source_h)) = count)) (PreH2 : (((@Zlength Z) (source_i)) = count)) (PreH3 : (((@Zlength Z) (dest0_h)) = count)) (PreH4 : (((@Zlength Z) (dest0_i)) = count)) (PreH5 : (0 <= left)) (PreH6 : (left <= middle)) (PreH7 : (middle <= right)) (PreH8 : (right <= count)) (PreH9 : (HeightIndexRangeDescendingNLogN source_h left middle )) (PreH10 : (HeightIndexRangeDescendingNLogN source_h middle right )),
  TT && emp 
|--
  “ (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest0_h dest0_i left middle right left middle left ) ”
  &&  emp
).

Definition mergeHeightIndexRunsNLogN_entail_wit_1_split_goal_1 :=
forall (source_h: (@list Z)) (source_i: (@list Z)) (dest0_h: (@list Z)) (dest0_i: (@list Z)) (count: Z) (left: Z) (middle: Z) (right: Z)  (PreH1 : (((@Zlength Z) (source_h)) = count)) (PreH2 : (((@Zlength Z) (source_i)) = count)) (PreH3 : (((@Zlength Z) (dest0_h)) = count)) (PreH4 : (((@Zlength Z) (dest0_i)) = count)) (PreH5 : (0 <= left)) (PreH6 : (left <= middle)) (PreH7 : (middle <= right)) (PreH8 : (right <= count)) (PreH9 : (HeightIndexRangeDescendingNLogN source_h left middle )) (PreH10 : (HeightIndexRangeDescendingNLogN source_h middle right )),
  (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest0_h dest0_i left middle right left middle left )
.

Definition mergeHeightIndexRunsNLogN_entail_wit_2_1 :=
(
forall (source_h: (@list Z)) (source_i: (@list Z)) (dest0_h: (@list Z)) (dest0_i: (@list Z)) (sourceHeight: Z) (sourceIndex: Z) (destinationHeight: Z) (destinationIndex: Z) (count: Z) (left: Z) (middle: Z) (right: Z) (dest_h: (@list Z)) (dest_i: (@list Z)) (i: Z) (j: Z) (output: Z)  (PreH1 : ((Znth i source_h 0) >= (Znth j source_h 0))) (PreH2 : (j < right)) (PreH3 : (i < middle)) (PreH4 : (((@Zlength Z) (source_h)) = count)) (PreH5 : (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h)))) (PreH6 : (((@Zlength Z) (dest0_h)) = count)) (PreH7 : (((@Zlength Z) (dest0_i)) = count)) (PreH8 : (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h)))) (PreH9 : (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i)))) (PreH10 : (0 <= left)) (PreH11 : (left <= i)) (PreH12 : (i <= middle)) (PreH13 : (middle <= j)) (PreH14 : (j <= right)) (PreH15 : (right <= count)) (PreH16 : (output = ((left + (i - left ) ) + (j - middle ) ))) (PreH17 : (left <= output)) (PreH18 : (output <= right)) (PreH19 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output )),
  (IntArray.full destinationIndex count ((@replace_Znth Z) (output) ((Znth i source_i 0)) (dest_i)) )
  **  (IntArray.full sourceIndex count source_i )
  **  (IntArray.full destinationHeight count ((@replace_Znth Z) (output) ((Znth i source_h 0)) (dest_h)) )
  **  (IntArray.full sourceHeight count source_h )
|--
  EX (dest_h_2: (@list Z))  (dest_i_2: (@list Z)) ,
  “ (((@Zlength Z) (source_h)) = count) ”
  &&  “ (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h))) ”
  &&  “ (((@Zlength Z) (dest0_h)) = count) ”
  &&  “ (((@Zlength Z) (dest0_i)) = count) ”
  &&  “ (((@Zlength Z) (dest_h_2)) = ((@Zlength Z) (dest0_h))) ”
  &&  “ (((@Zlength Z) (dest_i_2)) = ((@Zlength Z) (dest0_i))) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= middle) ”
  &&  “ (middle <= j) ”
  &&  “ (j <= right) ”
  &&  “ (right <= count) ”
  &&  “ ((output + 1 ) = ((left + ((i + 1 ) - left ) ) + (j - middle ) )) ”
  &&  “ (left <= (output + 1 )) ”
  &&  “ ((output + 1 ) <= right) ”
  &&  “ (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h_2 dest_i_2 left middle right (i + 1 ) j (output + 1 ) ) ”
  &&  (IntArray.full sourceHeight count source_h )
  **  (IntArray.full sourceIndex count source_i )
  **  (IntArray.full destinationHeight count dest_h_2 )
  **  (IntArray.full destinationIndex count dest_i_2 )
) \/
(
forall (source_h: (@list Z)) (source_i: (@list Z)) (dest0_h: (@list Z)) (dest0_i: (@list Z)) (count: Z) (left: Z) (middle: Z) (right: Z) (dest_h: (@list Z)) (dest_i: (@list Z)) (i: Z) (j: Z) (output: Z)  (PreH1 : ((Znth i source_h 0) >= (Znth j source_h 0))) (PreH2 : (j < right)) (PreH3 : (i < middle)) (PreH4 : (((@Zlength Z) (source_h)) = count)) (PreH5 : (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h)))) (PreH6 : (((@Zlength Z) (dest0_h)) = count)) (PreH7 : (((@Zlength Z) (dest0_i)) = count)) (PreH8 : (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h)))) (PreH9 : (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i)))) (PreH10 : (0 <= left)) (PreH11 : (left <= i)) (PreH12 : (i <= middle)) (PreH13 : (middle <= j)) (PreH14 : (j <= right)) (PreH15 : (right <= count)) (PreH16 : (output = ((left + (i - left ) ) + (j - middle ) ))) (PreH17 : (left <= output)) (PreH18 : (output <= right)) (PreH19 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output )),
  TT && emp 
|--
  “ (MergePrefixStateNLogN source_h source_i dest0_h dest0_i ((@replace_Znth Z) (((left + (i - left ) ) + (j - middle ) )) ((Znth i source_h 0)) (dest_h)) ((@replace_Znth Z) (((left + (i - left ) ) + (j - middle ) )) ((Znth i source_i 0)) (dest_i)) left middle right (i + 1 ) j (((left + (i - left ) ) + (j - middle ) ) + 1 ) ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (((left + (i - left ) ) + (j - middle ) )) ((Znth i source_i 0)) (dest_i)))) = count) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (((left + (i - left ) ) + (j - middle ) )) ((Znth i source_h 0)) (dest_h)))) = count) ”
  &&  emp
).

Definition mergeHeightIndexRunsNLogN_entail_wit_2_1_split_goal_1 :=
forall (source_h: (@list Z)) (source_i: (@list Z)) (dest0_h: (@list Z)) (dest0_i: (@list Z)) (count: Z) (left: Z) (middle: Z) (right: Z) (dest_h: (@list Z)) (dest_i: (@list Z)) (i: Z) (j: Z) (output: Z)  (PreH1 : ((Znth i source_h 0) >= (Znth j source_h 0))) (PreH2 : (j < right)) (PreH3 : (i < middle)) (PreH4 : (((@Zlength Z) (source_h)) = count)) (PreH5 : (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h)))) (PreH6 : (((@Zlength Z) (dest0_h)) = count)) (PreH7 : (((@Zlength Z) (dest0_i)) = count)) (PreH8 : (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h)))) (PreH9 : (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i)))) (PreH10 : (0 <= left)) (PreH11 : (left <= i)) (PreH12 : (i <= middle)) (PreH13 : (middle <= j)) (PreH14 : (j <= right)) (PreH15 : (right <= count)) (PreH16 : (output = ((left + (i - left ) ) + (j - middle ) ))) (PreH17 : (left <= output)) (PreH18 : (output <= right)) (PreH19 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output )),
  (MergePrefixStateNLogN source_h source_i dest0_h dest0_i ((@replace_Znth Z) (((left + (i - left ) ) + (j - middle ) )) ((Znth i source_h 0)) (dest_h)) ((@replace_Znth Z) (((left + (i - left ) ) + (j - middle ) )) ((Znth i source_i 0)) (dest_i)) left middle right (i + 1 ) j (((left + (i - left ) ) + (j - middle ) ) + 1 ) )
.

Definition mergeHeightIndexRunsNLogN_entail_wit_2_1_split_goal_2 :=
forall (source_h: (@list Z)) (source_i: (@list Z)) (dest0_h: (@list Z)) (dest0_i: (@list Z)) (count: Z) (left: Z) (middle: Z) (right: Z) (dest_h: (@list Z)) (dest_i: (@list Z)) (i: Z) (j: Z) (output: Z)  (PreH1 : ((Znth i source_h 0) >= (Znth j source_h 0))) (PreH2 : (j < right)) (PreH3 : (i < middle)) (PreH4 : (((@Zlength Z) (source_h)) = count)) (PreH5 : (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h)))) (PreH6 : (((@Zlength Z) (dest0_h)) = count)) (PreH7 : (((@Zlength Z) (dest0_i)) = count)) (PreH8 : (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h)))) (PreH9 : (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i)))) (PreH10 : (0 <= left)) (PreH11 : (left <= i)) (PreH12 : (i <= middle)) (PreH13 : (middle <= j)) (PreH14 : (j <= right)) (PreH15 : (right <= count)) (PreH16 : (output = ((left + (i - left ) ) + (j - middle ) ))) (PreH17 : (left <= output)) (PreH18 : (output <= right)) (PreH19 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output )),
  (((@Zlength Z) (((@replace_Znth Z) (((left + (i - left ) ) + (j - middle ) )) ((Znth i source_i 0)) (dest_i)))) = count)
.

Definition mergeHeightIndexRunsNLogN_entail_wit_2_1_split_goal_3 :=
forall (source_h: (@list Z)) (source_i: (@list Z)) (dest0_h: (@list Z)) (dest0_i: (@list Z)) (count: Z) (left: Z) (middle: Z) (right: Z) (dest_h: (@list Z)) (dest_i: (@list Z)) (i: Z) (j: Z) (output: Z)  (PreH1 : ((Znth i source_h 0) >= (Znth j source_h 0))) (PreH2 : (j < right)) (PreH3 : (i < middle)) (PreH4 : (((@Zlength Z) (source_h)) = count)) (PreH5 : (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h)))) (PreH6 : (((@Zlength Z) (dest0_h)) = count)) (PreH7 : (((@Zlength Z) (dest0_i)) = count)) (PreH8 : (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h)))) (PreH9 : (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i)))) (PreH10 : (0 <= left)) (PreH11 : (left <= i)) (PreH12 : (i <= middle)) (PreH13 : (middle <= j)) (PreH14 : (j <= right)) (PreH15 : (right <= count)) (PreH16 : (output = ((left + (i - left ) ) + (j - middle ) ))) (PreH17 : (left <= output)) (PreH18 : (output <= right)) (PreH19 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output )),
  (((@Zlength Z) (((@replace_Znth Z) (((left + (i - left ) ) + (j - middle ) )) ((Znth i source_h 0)) (dest_h)))) = count)
.

Definition mergeHeightIndexRunsNLogN_entail_wit_2_2 :=
(
forall (source_h: (@list Z)) (source_i: (@list Z)) (dest0_h: (@list Z)) (dest0_i: (@list Z)) (sourceHeight: Z) (sourceIndex: Z) (destinationHeight: Z) (destinationIndex: Z) (count: Z) (left: Z) (middle: Z) (right: Z) (dest_h: (@list Z)) (dest_i: (@list Z)) (i: Z) (j: Z) (output: Z)  (PreH1 : ((Znth i source_h 0) < (Znth j source_h 0))) (PreH2 : (j < right)) (PreH3 : (i < middle)) (PreH4 : (((@Zlength Z) (source_h)) = count)) (PreH5 : (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h)))) (PreH6 : (((@Zlength Z) (dest0_h)) = count)) (PreH7 : (((@Zlength Z) (dest0_i)) = count)) (PreH8 : (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h)))) (PreH9 : (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i)))) (PreH10 : (0 <= left)) (PreH11 : (left <= i)) (PreH12 : (i <= middle)) (PreH13 : (middle <= j)) (PreH14 : (j <= right)) (PreH15 : (right <= count)) (PreH16 : (output = ((left + (i - left ) ) + (j - middle ) ))) (PreH17 : (left <= output)) (PreH18 : (output <= right)) (PreH19 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output )),
  (IntArray.full destinationIndex count ((@replace_Znth Z) (output) ((Znth j source_i 0)) (dest_i)) )
  **  (IntArray.full sourceIndex count source_i )
  **  (IntArray.full destinationHeight count ((@replace_Znth Z) (output) ((Znth j source_h 0)) (dest_h)) )
  **  (IntArray.full sourceHeight count source_h )
|--
  EX (dest_h_2: (@list Z))  (dest_i_2: (@list Z)) ,
  “ (((@Zlength Z) (source_h)) = count) ”
  &&  “ (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h))) ”
  &&  “ (((@Zlength Z) (dest0_h)) = count) ”
  &&  “ (((@Zlength Z) (dest0_i)) = count) ”
  &&  “ (((@Zlength Z) (dest_h_2)) = ((@Zlength Z) (dest0_h))) ”
  &&  “ (((@Zlength Z) (dest_i_2)) = ((@Zlength Z) (dest0_i))) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= i) ”
  &&  “ (i <= middle) ”
  &&  “ (middle <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= right) ”
  &&  “ (right <= count) ”
  &&  “ ((output + 1 ) = ((left + (i - left ) ) + ((j + 1 ) - middle ) )) ”
  &&  “ (left <= (output + 1 )) ”
  &&  “ ((output + 1 ) <= right) ”
  &&  “ (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h_2 dest_i_2 left middle right i (j + 1 ) (output + 1 ) ) ”
  &&  (IntArray.full sourceHeight count source_h )
  **  (IntArray.full sourceIndex count source_i )
  **  (IntArray.full destinationHeight count dest_h_2 )
  **  (IntArray.full destinationIndex count dest_i_2 )
) \/
(
forall (source_h: (@list Z)) (source_i: (@list Z)) (dest0_h: (@list Z)) (dest0_i: (@list Z)) (count: Z) (left: Z) (middle: Z) (right: Z) (dest_h: (@list Z)) (dest_i: (@list Z)) (i: Z) (j: Z) (output: Z)  (PreH1 : ((Znth i source_h 0) < (Znth j source_h 0))) (PreH2 : (j < right)) (PreH3 : (i < middle)) (PreH4 : (((@Zlength Z) (source_h)) = count)) (PreH5 : (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h)))) (PreH6 : (((@Zlength Z) (dest0_h)) = count)) (PreH7 : (((@Zlength Z) (dest0_i)) = count)) (PreH8 : (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h)))) (PreH9 : (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i)))) (PreH10 : (0 <= left)) (PreH11 : (left <= i)) (PreH12 : (i <= middle)) (PreH13 : (middle <= j)) (PreH14 : (j <= right)) (PreH15 : (right <= count)) (PreH16 : (output = ((left + (i - left ) ) + (j - middle ) ))) (PreH17 : (left <= output)) (PreH18 : (output <= right)) (PreH19 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output )),
  TT && emp 
|--
  “ (MergePrefixStateNLogN source_h source_i dest0_h dest0_i ((@replace_Znth Z) (((left + (i - left ) ) + (j - middle ) )) ((Znth j source_h 0)) (dest_h)) ((@replace_Znth Z) (((left + (i - left ) ) + (j - middle ) )) ((Znth j source_i 0)) (dest_i)) left middle right i (j + 1 ) (((left + (i - left ) ) + (j - middle ) ) + 1 ) ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (((left + (i - left ) ) + (j - middle ) )) ((Znth j source_i 0)) (dest_i)))) = count) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (((left + (i - left ) ) + (j - middle ) )) ((Znth j source_h 0)) (dest_h)))) = count) ”
  &&  emp
).

Definition mergeHeightIndexRunsNLogN_entail_wit_2_2_split_goal_1 :=
forall (source_h: (@list Z)) (source_i: (@list Z)) (dest0_h: (@list Z)) (dest0_i: (@list Z)) (count: Z) (left: Z) (middle: Z) (right: Z) (dest_h: (@list Z)) (dest_i: (@list Z)) (i: Z) (j: Z) (output: Z)  (PreH1 : ((Znth i source_h 0) < (Znth j source_h 0))) (PreH2 : (j < right)) (PreH3 : (i < middle)) (PreH4 : (((@Zlength Z) (source_h)) = count)) (PreH5 : (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h)))) (PreH6 : (((@Zlength Z) (dest0_h)) = count)) (PreH7 : (((@Zlength Z) (dest0_i)) = count)) (PreH8 : (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h)))) (PreH9 : (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i)))) (PreH10 : (0 <= left)) (PreH11 : (left <= i)) (PreH12 : (i <= middle)) (PreH13 : (middle <= j)) (PreH14 : (j <= right)) (PreH15 : (right <= count)) (PreH16 : (output = ((left + (i - left ) ) + (j - middle ) ))) (PreH17 : (left <= output)) (PreH18 : (output <= right)) (PreH19 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output )),
  (MergePrefixStateNLogN source_h source_i dest0_h dest0_i ((@replace_Znth Z) (((left + (i - left ) ) + (j - middle ) )) ((Znth j source_h 0)) (dest_h)) ((@replace_Znth Z) (((left + (i - left ) ) + (j - middle ) )) ((Znth j source_i 0)) (dest_i)) left middle right i (j + 1 ) (((left + (i - left ) ) + (j - middle ) ) + 1 ) )
.

Definition mergeHeightIndexRunsNLogN_entail_wit_2_2_split_goal_2 :=
forall (source_h: (@list Z)) (source_i: (@list Z)) (dest0_h: (@list Z)) (dest0_i: (@list Z)) (count: Z) (left: Z) (middle: Z) (right: Z) (dest_h: (@list Z)) (dest_i: (@list Z)) (i: Z) (j: Z) (output: Z)  (PreH1 : ((Znth i source_h 0) < (Znth j source_h 0))) (PreH2 : (j < right)) (PreH3 : (i < middle)) (PreH4 : (((@Zlength Z) (source_h)) = count)) (PreH5 : (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h)))) (PreH6 : (((@Zlength Z) (dest0_h)) = count)) (PreH7 : (((@Zlength Z) (dest0_i)) = count)) (PreH8 : (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h)))) (PreH9 : (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i)))) (PreH10 : (0 <= left)) (PreH11 : (left <= i)) (PreH12 : (i <= middle)) (PreH13 : (middle <= j)) (PreH14 : (j <= right)) (PreH15 : (right <= count)) (PreH16 : (output = ((left + (i - left ) ) + (j - middle ) ))) (PreH17 : (left <= output)) (PreH18 : (output <= right)) (PreH19 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output )),
  (((@Zlength Z) (((@replace_Znth Z) (((left + (i - left ) ) + (j - middle ) )) ((Znth j source_i 0)) (dest_i)))) = count)
.

Definition mergeHeightIndexRunsNLogN_entail_wit_2_2_split_goal_3 :=
forall (source_h: (@list Z)) (source_i: (@list Z)) (dest0_h: (@list Z)) (dest0_i: (@list Z)) (count: Z) (left: Z) (middle: Z) (right: Z) (dest_h: (@list Z)) (dest_i: (@list Z)) (i: Z) (j: Z) (output: Z)  (PreH1 : ((Znth i source_h 0) < (Znth j source_h 0))) (PreH2 : (j < right)) (PreH3 : (i < middle)) (PreH4 : (((@Zlength Z) (source_h)) = count)) (PreH5 : (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h)))) (PreH6 : (((@Zlength Z) (dest0_h)) = count)) (PreH7 : (((@Zlength Z) (dest0_i)) = count)) (PreH8 : (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h)))) (PreH9 : (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i)))) (PreH10 : (0 <= left)) (PreH11 : (left <= i)) (PreH12 : (i <= middle)) (PreH13 : (middle <= j)) (PreH14 : (j <= right)) (PreH15 : (right <= count)) (PreH16 : (output = ((left + (i - left ) ) + (j - middle ) ))) (PreH17 : (left <= output)) (PreH18 : (output <= right)) (PreH19 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output )),
  (((@Zlength Z) (((@replace_Znth Z) (((left + (i - left ) ) + (j - middle ) )) ((Znth j source_h 0)) (dest_h)))) = count)
.

Definition mergeHeightIndexRunsNLogN_entail_wit_3_1 :=
forall (source_h: (@list Z)) (source_i: (@list Z)) (dest0_h: (@list Z)) (dest0_i: (@list Z)) (sourceHeight: Z) (sourceIndex: Z) (destinationHeight: Z) (destinationIndex: Z) (count: Z) (left: Z) (middle: Z) (right: Z) (dest_h: (@list Z)) (dest_i: (@list Z)) (i: Z) (j: Z) (output: Z)  (PreH1 : (i >= middle)) (PreH2 : (((@Zlength Z) (source_h)) = count)) (PreH3 : (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h)))) (PreH4 : (((@Zlength Z) (dest0_h)) = count)) (PreH5 : (((@Zlength Z) (dest0_i)) = count)) (PreH6 : (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h)))) (PreH7 : (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i)))) (PreH8 : (0 <= left)) (PreH9 : (left <= i)) (PreH10 : (i <= middle)) (PreH11 : (middle <= j)) (PreH12 : (j <= right)) (PreH13 : (right <= count)) (PreH14 : (output = ((left + (i - left ) ) + (j - middle ) ))) (PreH15 : (left <= output)) (PreH16 : (output <= right)) (PreH17 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output )),
  (IntArray.full sourceHeight count source_h )
  **  (IntArray.full sourceIndex count source_i )
  **  (IntArray.full destinationHeight count dest_h )
  **  (IntArray.full destinationIndex count dest_i )
|--
  (EX (dest_h_2: (@list Z))  (dest_i_2: (@list Z)) ,
  “ (((@Zlength Z) (source_h)) = count) ”
  &&  “ (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h))) ”
  &&  “ (((@Zlength Z) (dest0_h)) = count) ”
  &&  “ (((@Zlength Z) (dest0_i)) = count) ”
  &&  “ (((@Zlength Z) (dest_h_2)) = ((@Zlength Z) (dest0_h))) ”
  &&  “ (((@Zlength Z) (dest_i_2)) = ((@Zlength Z) (dest0_i))) ”
  &&  “ (i = middle) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= i) ”
  &&  “ (i <= middle) ”
  &&  “ (middle <= j) ”
  &&  “ (j <= right) ”
  &&  “ (right <= count) ”
  &&  “ (output = ((left + (i - left ) ) + (j - middle ) )) ”
  &&  “ (left <= output) ”
  &&  “ (output <= right) ”
  &&  “ (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h_2 dest_i_2 left middle right i j output ) ”
  &&  (IntArray.full sourceHeight count source_h )
  **  (IntArray.full sourceIndex count source_i )
  **  (IntArray.full destinationHeight count dest_h_2 )
  **  (IntArray.full destinationIndex count dest_i_2 ))
  ||
  (EX (dest_h_2: (@list Z))  (dest_i_2: (@list Z)) ,
  “ (((@Zlength Z) (source_h)) = count) ”
  &&  “ (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h))) ”
  &&  “ (((@Zlength Z) (dest0_h)) = count) ”
  &&  “ (((@Zlength Z) (dest0_i)) = count) ”
  &&  “ (((@Zlength Z) (dest_h_2)) = ((@Zlength Z) (dest0_h))) ”
  &&  “ (((@Zlength Z) (dest_i_2)) = ((@Zlength Z) (dest0_i))) ”
  &&  “ (j = right) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= i) ”
  &&  “ (i <= middle) ”
  &&  “ (middle <= j) ”
  &&  “ (j <= right) ”
  &&  “ (right <= count) ”
  &&  “ (output = ((left + (i - left ) ) + (j - middle ) )) ”
  &&  “ (left <= output) ”
  &&  “ (output <= right) ”
  &&  “ (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h_2 dest_i_2 left middle right i j output ) ”
  &&  (IntArray.full sourceHeight count source_h )
  **  (IntArray.full sourceIndex count source_i )
  **  (IntArray.full destinationHeight count dest_h_2 )
  **  (IntArray.full destinationIndex count dest_i_2 ))
.

Definition mergeHeightIndexRunsNLogN_entail_wit_3_2 :=
forall (source_h: (@list Z)) (source_i: (@list Z)) (dest0_h: (@list Z)) (dest0_i: (@list Z)) (sourceHeight: Z) (sourceIndex: Z) (destinationHeight: Z) (destinationIndex: Z) (count: Z) (left: Z) (middle: Z) (right: Z) (dest_h: (@list Z)) (dest_i: (@list Z)) (i: Z) (j: Z) (output: Z)  (PreH1 : (j >= right)) (PreH2 : (i < middle)) (PreH3 : (((@Zlength Z) (source_h)) = count)) (PreH4 : (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h)))) (PreH5 : (((@Zlength Z) (dest0_h)) = count)) (PreH6 : (((@Zlength Z) (dest0_i)) = count)) (PreH7 : (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h)))) (PreH8 : (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i)))) (PreH9 : (0 <= left)) (PreH10 : (left <= i)) (PreH11 : (i <= middle)) (PreH12 : (middle <= j)) (PreH13 : (j <= right)) (PreH14 : (right <= count)) (PreH15 : (output = ((left + (i - left ) ) + (j - middle ) ))) (PreH16 : (left <= output)) (PreH17 : (output <= right)) (PreH18 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output )),
  (IntArray.full sourceHeight count source_h )
  **  (IntArray.full sourceIndex count source_i )
  **  (IntArray.full destinationHeight count dest_h )
  **  (IntArray.full destinationIndex count dest_i )
|--
  EX (dest_h_2: (@list Z))  (dest_i_2: (@list Z)) ,
  “ (((@Zlength Z) (source_h)) = count) ”
  &&  “ (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h))) ”
  &&  “ (((@Zlength Z) (dest0_h)) = count) ”
  &&  “ (((@Zlength Z) (dest0_i)) = count) ”
  &&  “ (((@Zlength Z) (dest_h_2)) = ((@Zlength Z) (dest0_h))) ”
  &&  “ (((@Zlength Z) (dest_i_2)) = ((@Zlength Z) (dest0_i))) ”
  &&  “ (j = right) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= i) ”
  &&  “ (i <= middle) ”
  &&  “ (middle <= j) ”
  &&  “ (j <= right) ”
  &&  “ (right <= count) ”
  &&  “ (output = ((left + (i - left ) ) + (j - middle ) )) ”
  &&  “ (left <= output) ”
  &&  “ (output <= right) ”
  &&  “ (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h_2 dest_i_2 left middle right i j output ) ”
  &&  (IntArray.full sourceHeight count source_h )
  **  (IntArray.full sourceIndex count source_i )
  **  (IntArray.full destinationHeight count dest_h_2 )
  **  (IntArray.full destinationIndex count dest_i_2 )
.

Definition mergeHeightIndexRunsNLogN_entail_wit_4 :=
forall (source_h: (@list Z)) (source_i: (@list Z)) (dest0_h: (@list Z)) (dest0_i: (@list Z)) (sourceHeight: Z) (sourceIndex: Z) (destinationHeight: Z) (destinationIndex: Z) (count: Z) (left: Z) (middle: Z) (right: Z) (dest_h: (@list Z)) (dest_i: (@list Z)) (j: Z) (i: Z) (output: Z)  (PreH1 : (i < middle)) (PreH2 : (((@Zlength Z) (source_h)) = count)) (PreH3 : (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h)))) (PreH4 : (((@Zlength Z) (dest0_h)) = count)) (PreH5 : (((@Zlength Z) (dest0_i)) = count)) (PreH6 : (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h)))) (PreH7 : (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i)))) (PreH8 : (j = right)) (PreH9 : (0 <= left)) (PreH10 : (left <= i)) (PreH11 : (i <= middle)) (PreH12 : (middle <= j)) (PreH13 : (j <= right)) (PreH14 : (right <= count)) (PreH15 : (output = ((left + (i - left ) ) + (j - middle ) ))) (PreH16 : (left <= output)) (PreH17 : (output <= right)) (PreH18 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output )),
  (IntArray.full destinationIndex count ((@replace_Znth Z) (output) ((Znth i source_i 0)) (dest_i)) )
  **  (IntArray.full sourceIndex count source_i )
  **  (IntArray.full destinationHeight count ((@replace_Znth Z) (output) ((Znth i source_h 0)) (dest_h)) )
  **  (IntArray.full sourceHeight count source_h )
|--
  (EX (dest_h_2: (@list Z))  (dest_i_2: (@list Z)) ,
  “ (((@Zlength Z) (source_h)) = count) ”
  &&  “ (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h))) ”
  &&  “ (((@Zlength Z) (dest0_h)) = count) ”
  &&  “ (((@Zlength Z) (dest0_i)) = count) ”
  &&  “ (((@Zlength Z) (dest_h_2)) = ((@Zlength Z) (dest0_h))) ”
  &&  “ (((@Zlength Z) (dest_i_2)) = ((@Zlength Z) (dest0_i))) ”
  &&  “ ((i + 1 ) = middle) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= middle) ”
  &&  “ (middle <= j) ”
  &&  “ (j <= right) ”
  &&  “ (right <= count) ”
  &&  “ ((output + 1 ) = ((left + ((i + 1 ) - left ) ) + (j - middle ) )) ”
  &&  “ (left <= (output + 1 )) ”
  &&  “ ((output + 1 ) <= right) ”
  &&  “ (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h_2 dest_i_2 left middle right (i + 1 ) j (output + 1 ) ) ”
  &&  (IntArray.full sourceHeight count source_h )
  **  (IntArray.full sourceIndex count source_i )
  **  (IntArray.full destinationHeight count dest_h_2 )
  **  (IntArray.full destinationIndex count dest_i_2 ))
  ||
  (EX (dest_h_2: (@list Z))  (dest_i_2: (@list Z)) ,
  “ (((@Zlength Z) (source_h)) = count) ”
  &&  “ (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h))) ”
  &&  “ (((@Zlength Z) (dest0_h)) = count) ”
  &&  “ (((@Zlength Z) (dest0_i)) = count) ”
  &&  “ (((@Zlength Z) (dest_h_2)) = ((@Zlength Z) (dest0_h))) ”
  &&  “ (((@Zlength Z) (dest_i_2)) = ((@Zlength Z) (dest0_i))) ”
  &&  “ (j = right) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= middle) ”
  &&  “ (middle <= j) ”
  &&  “ (j <= right) ”
  &&  “ (right <= count) ”
  &&  “ ((output + 1 ) = ((left + ((i + 1 ) - left ) ) + (j - middle ) )) ”
  &&  “ (left <= (output + 1 )) ”
  &&  “ ((output + 1 ) <= right) ”
  &&  “ (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h_2 dest_i_2 left middle right (i + 1 ) j (output + 1 ) ) ”
  &&  (IntArray.full sourceHeight count source_h )
  **  (IntArray.full sourceIndex count source_i )
  **  (IntArray.full destinationHeight count dest_h_2 )
  **  (IntArray.full destinationIndex count dest_i_2 ))
.

Definition mergeHeightIndexRunsNLogN_entail_wit_5_1 :=
forall (source_h: (@list Z)) (source_i: (@list Z)) (dest0_h: (@list Z)) (dest0_i: (@list Z)) (sourceHeight: Z) (sourceIndex: Z) (destinationHeight: Z) (destinationIndex: Z) (count: Z) (left: Z) (middle: Z) (right: Z) (dest_h: (@list Z)) (dest_i: (@list Z)) (i: Z) (j: Z) (output: Z)  (PreH1 : (i >= middle)) (PreH2 : (((@Zlength Z) (source_h)) = count)) (PreH3 : (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h)))) (PreH4 : (((@Zlength Z) (dest0_h)) = count)) (PreH5 : (((@Zlength Z) (dest0_i)) = count)) (PreH6 : (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h)))) (PreH7 : (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i)))) (PreH8 : (i = middle)) (PreH9 : (0 <= left)) (PreH10 : (left <= i)) (PreH11 : (i <= middle)) (PreH12 : (middle <= j)) (PreH13 : (j <= right)) (PreH14 : (right <= count)) (PreH15 : (output = ((left + (i - left ) ) + (j - middle ) ))) (PreH16 : (left <= output)) (PreH17 : (output <= right)) (PreH18 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output )),
  (IntArray.full sourceHeight count source_h )
  **  (IntArray.full sourceIndex count source_i )
  **  (IntArray.full destinationHeight count dest_h )
  **  (IntArray.full destinationIndex count dest_i )
|--
  EX (dest_h_2: (@list Z))  (dest_i_2: (@list Z)) ,
  “ (((@Zlength Z) (source_h)) = count) ”
  &&  “ (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h))) ”
  &&  “ (((@Zlength Z) (dest0_h)) = count) ”
  &&  “ (((@Zlength Z) (dest0_i)) = count) ”
  &&  “ (((@Zlength Z) (dest_h_2)) = ((@Zlength Z) (dest0_h))) ”
  &&  “ (((@Zlength Z) (dest_i_2)) = ((@Zlength Z) (dest0_i))) ”
  &&  “ (i = middle) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= i) ”
  &&  “ (i <= middle) ”
  &&  “ (middle <= j) ”
  &&  “ (j <= right) ”
  &&  “ (right <= count) ”
  &&  “ (output = ((left + (i - left ) ) + (j - middle ) )) ”
  &&  “ (left <= output) ”
  &&  “ (output <= right) ”
  &&  “ (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h_2 dest_i_2 left middle right i j output ) ”
  &&  (IntArray.full sourceHeight count source_h )
  **  (IntArray.full sourceIndex count source_i )
  **  (IntArray.full destinationHeight count dest_h_2 )
  **  (IntArray.full destinationIndex count dest_i_2 )
.

Definition mergeHeightIndexRunsNLogN_entail_wit_5_2 :=
forall (source_h: (@list Z)) (source_i: (@list Z)) (dest0_h: (@list Z)) (dest0_i: (@list Z)) (sourceHeight: Z) (sourceIndex: Z) (destinationHeight: Z) (destinationIndex: Z) (count: Z) (left: Z) (middle: Z) (right: Z) (dest_h: (@list Z)) (dest_i: (@list Z)) (j: Z) (i: Z) (output: Z)  (PreH1 : (i >= middle)) (PreH2 : (((@Zlength Z) (source_h)) = count)) (PreH3 : (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h)))) (PreH4 : (((@Zlength Z) (dest0_h)) = count)) (PreH5 : (((@Zlength Z) (dest0_i)) = count)) (PreH6 : (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h)))) (PreH7 : (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i)))) (PreH8 : (j = right)) (PreH9 : (0 <= left)) (PreH10 : (left <= i)) (PreH11 : (i <= middle)) (PreH12 : (middle <= j)) (PreH13 : (j <= right)) (PreH14 : (right <= count)) (PreH15 : (output = ((left + (i - left ) ) + (j - middle ) ))) (PreH16 : (left <= output)) (PreH17 : (output <= right)) (PreH18 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output )),
  (IntArray.full sourceHeight count source_h )
  **  (IntArray.full sourceIndex count source_i )
  **  (IntArray.full destinationHeight count dest_h )
  **  (IntArray.full destinationIndex count dest_i )
|--
  EX (dest_h_2: (@list Z))  (dest_i_2: (@list Z)) ,
  “ (((@Zlength Z) (source_h)) = count) ”
  &&  “ (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h))) ”
  &&  “ (((@Zlength Z) (dest0_h)) = count) ”
  &&  “ (((@Zlength Z) (dest0_i)) = count) ”
  &&  “ (((@Zlength Z) (dest_h_2)) = ((@Zlength Z) (dest0_h))) ”
  &&  “ (((@Zlength Z) (dest_i_2)) = ((@Zlength Z) (dest0_i))) ”
  &&  “ (i = middle) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= i) ”
  &&  “ (i <= middle) ”
  &&  “ (middle <= j) ”
  &&  “ (j <= right) ”
  &&  “ (right <= count) ”
  &&  “ (output = ((left + (i - left ) ) + (j - middle ) )) ”
  &&  “ (left <= output) ”
  &&  “ (output <= right) ”
  &&  “ (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h_2 dest_i_2 left middle right i j output ) ”
  &&  (IntArray.full sourceHeight count source_h )
  **  (IntArray.full sourceIndex count source_i )
  **  (IntArray.full destinationHeight count dest_h_2 )
  **  (IntArray.full destinationIndex count dest_i_2 )
.

Definition mergeHeightIndexRunsNLogN_entail_wit_6 :=
(
forall (source_h: (@list Z)) (source_i: (@list Z)) (dest0_h: (@list Z)) (dest0_i: (@list Z)) (sourceHeight: Z) (sourceIndex: Z) (destinationHeight: Z) (destinationIndex: Z) (count: Z) (left: Z) (middle: Z) (right: Z) (dest_h: (@list Z)) (dest_i: (@list Z)) (i: Z) (j: Z) (output: Z)  (PreH1 : (j < right)) (PreH2 : (((@Zlength Z) (source_h)) = count)) (PreH3 : (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h)))) (PreH4 : (((@Zlength Z) (dest0_h)) = count)) (PreH5 : (((@Zlength Z) (dest0_i)) = count)) (PreH6 : (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h)))) (PreH7 : (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i)))) (PreH8 : (i = middle)) (PreH9 : (0 <= left)) (PreH10 : (left <= i)) (PreH11 : (i <= middle)) (PreH12 : (middle <= j)) (PreH13 : (j <= right)) (PreH14 : (right <= count)) (PreH15 : (output = ((left + (i - left ) ) + (j - middle ) ))) (PreH16 : (left <= output)) (PreH17 : (output <= right)) (PreH18 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output )),
  (IntArray.full destinationIndex count ((@replace_Znth Z) (output) ((Znth j source_i 0)) (dest_i)) )
  **  (IntArray.full sourceIndex count source_i )
  **  (IntArray.full destinationHeight count ((@replace_Znth Z) (output) ((Znth j source_h 0)) (dest_h)) )
  **  (IntArray.full sourceHeight count source_h )
|--
  EX (dest_h_2: (@list Z))  (dest_i_2: (@list Z)) ,
  “ (((@Zlength Z) (source_h)) = count) ”
  &&  “ (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h))) ”
  &&  “ (((@Zlength Z) (dest0_h)) = count) ”
  &&  “ (((@Zlength Z) (dest0_i)) = count) ”
  &&  “ (((@Zlength Z) (dest_h_2)) = ((@Zlength Z) (dest0_h))) ”
  &&  “ (((@Zlength Z) (dest_i_2)) = ((@Zlength Z) (dest0_i))) ”
  &&  “ (i = middle) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= i) ”
  &&  “ (i <= middle) ”
  &&  “ (middle <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= right) ”
  &&  “ (right <= count) ”
  &&  “ ((output + 1 ) = ((left + (i - left ) ) + ((j + 1 ) - middle ) )) ”
  &&  “ (left <= (output + 1 )) ”
  &&  “ ((output + 1 ) <= right) ”
  &&  “ (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h_2 dest_i_2 left middle right i (j + 1 ) (output + 1 ) ) ”
  &&  (IntArray.full sourceHeight count source_h )
  **  (IntArray.full sourceIndex count source_i )
  **  (IntArray.full destinationHeight count dest_h_2 )
  **  (IntArray.full destinationIndex count dest_i_2 )
) \/
(
forall (source_h: (@list Z)) (source_i: (@list Z)) (dest0_h: (@list Z)) (dest0_i: (@list Z)) (count: Z) (left: Z) (middle: Z) (right: Z) (dest_h: (@list Z)) (dest_i: (@list Z)) (i: Z) (j: Z) (output: Z)  (PreH1 : (j < right)) (PreH2 : (((@Zlength Z) (source_h)) = count)) (PreH3 : (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h)))) (PreH4 : (((@Zlength Z) (dest0_h)) = count)) (PreH5 : (((@Zlength Z) (dest0_i)) = count)) (PreH6 : (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h)))) (PreH7 : (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i)))) (PreH8 : (i = middle)) (PreH9 : (0 <= left)) (PreH10 : (left <= i)) (PreH11 : (i <= middle)) (PreH12 : (middle <= j)) (PreH13 : (j <= right)) (PreH14 : (right <= count)) (PreH15 : (output = ((left + (i - left ) ) + (j - middle ) ))) (PreH16 : (left <= output)) (PreH17 : (output <= right)) (PreH18 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output )),
  TT && emp 
|--
  “ (MergePrefixStateNLogN source_h source_i dest0_h dest0_i ((@replace_Znth Z) (((left + (i - left ) ) + (j - middle ) )) ((Znth j source_h 0)) (dest_h)) ((@replace_Znth Z) (((left + (i - left ) ) + (j - middle ) )) ((Znth j source_i 0)) (dest_i)) left middle right middle (j + 1 ) (((left + (i - left ) ) + (j - middle ) ) + 1 ) ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (((left + (i - left ) ) + (j - middle ) )) ((Znth j source_i 0)) (dest_i)))) = count) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (((left + (i - left ) ) + (j - middle ) )) ((Znth j source_h 0)) (dest_h)))) = count) ”
  &&  emp
).

Definition mergeHeightIndexRunsNLogN_entail_wit_6_split_goal_1 :=
forall (source_h: (@list Z)) (source_i: (@list Z)) (dest0_h: (@list Z)) (dest0_i: (@list Z)) (count: Z) (left: Z) (middle: Z) (right: Z) (dest_h: (@list Z)) (dest_i: (@list Z)) (i: Z) (j: Z) (output: Z)  (PreH1 : (j < right)) (PreH2 : (((@Zlength Z) (source_h)) = count)) (PreH3 : (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h)))) (PreH4 : (((@Zlength Z) (dest0_h)) = count)) (PreH5 : (((@Zlength Z) (dest0_i)) = count)) (PreH6 : (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h)))) (PreH7 : (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i)))) (PreH8 : (i = middle)) (PreH9 : (0 <= left)) (PreH10 : (left <= i)) (PreH11 : (i <= middle)) (PreH12 : (middle <= j)) (PreH13 : (j <= right)) (PreH14 : (right <= count)) (PreH15 : (output = ((left + (i - left ) ) + (j - middle ) ))) (PreH16 : (left <= output)) (PreH17 : (output <= right)) (PreH18 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output )),
  (MergePrefixStateNLogN source_h source_i dest0_h dest0_i ((@replace_Znth Z) (((left + (i - left ) ) + (j - middle ) )) ((Znth j source_h 0)) (dest_h)) ((@replace_Znth Z) (((left + (i - left ) ) + (j - middle ) )) ((Znth j source_i 0)) (dest_i)) left middle right middle (j + 1 ) (((left + (i - left ) ) + (j - middle ) ) + 1 ) )
.

Definition mergeHeightIndexRunsNLogN_entail_wit_6_split_goal_2 :=
forall (source_h: (@list Z)) (source_i: (@list Z)) (dest0_h: (@list Z)) (dest0_i: (@list Z)) (count: Z) (left: Z) (middle: Z) (right: Z) (dest_h: (@list Z)) (dest_i: (@list Z)) (i: Z) (j: Z) (output: Z)  (PreH1 : (j < right)) (PreH2 : (((@Zlength Z) (source_h)) = count)) (PreH3 : (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h)))) (PreH4 : (((@Zlength Z) (dest0_h)) = count)) (PreH5 : (((@Zlength Z) (dest0_i)) = count)) (PreH6 : (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h)))) (PreH7 : (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i)))) (PreH8 : (i = middle)) (PreH9 : (0 <= left)) (PreH10 : (left <= i)) (PreH11 : (i <= middle)) (PreH12 : (middle <= j)) (PreH13 : (j <= right)) (PreH14 : (right <= count)) (PreH15 : (output = ((left + (i - left ) ) + (j - middle ) ))) (PreH16 : (left <= output)) (PreH17 : (output <= right)) (PreH18 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output )),
  (((@Zlength Z) (((@replace_Znth Z) (((left + (i - left ) ) + (j - middle ) )) ((Znth j source_i 0)) (dest_i)))) = count)
.

Definition mergeHeightIndexRunsNLogN_entail_wit_6_split_goal_3 :=
forall (source_h: (@list Z)) (source_i: (@list Z)) (dest0_h: (@list Z)) (dest0_i: (@list Z)) (count: Z) (left: Z) (middle: Z) (right: Z) (dest_h: (@list Z)) (dest_i: (@list Z)) (i: Z) (j: Z) (output: Z)  (PreH1 : (j < right)) (PreH2 : (((@Zlength Z) (source_h)) = count)) (PreH3 : (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h)))) (PreH4 : (((@Zlength Z) (dest0_h)) = count)) (PreH5 : (((@Zlength Z) (dest0_i)) = count)) (PreH6 : (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h)))) (PreH7 : (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i)))) (PreH8 : (i = middle)) (PreH9 : (0 <= left)) (PreH10 : (left <= i)) (PreH11 : (i <= middle)) (PreH12 : (middle <= j)) (PreH13 : (j <= right)) (PreH14 : (right <= count)) (PreH15 : (output = ((left + (i - left ) ) + (j - middle ) ))) (PreH16 : (left <= output)) (PreH17 : (output <= right)) (PreH18 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output )),
  (((@Zlength Z) (((@replace_Znth Z) (((left + (i - left ) ) + (j - middle ) )) ((Znth j source_h 0)) (dest_h)))) = count)
.

Definition mergeHeightIndexRunsNLogN_return_wit_1 :=
(
forall (source_h: (@list Z)) (source_i: (@list Z)) (dest0_h: (@list Z)) (dest0_i: (@list Z)) (sourceHeight: Z) (sourceIndex: Z) (destinationHeight: Z) (destinationIndex: Z) (count: Z) (left: Z) (middle: Z) (right: Z) (dest_h: (@list Z)) (dest_i: (@list Z)) (i: Z) (j: Z) (output: Z)  (PreH1 : (j >= right)) (PreH2 : (((@Zlength Z) (source_h)) = count)) (PreH3 : (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h)))) (PreH4 : (((@Zlength Z) (dest0_h)) = count)) (PreH5 : (((@Zlength Z) (dest0_i)) = count)) (PreH6 : (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h)))) (PreH7 : (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i)))) (PreH8 : (i = middle)) (PreH9 : (0 <= left)) (PreH10 : (left <= i)) (PreH11 : (i <= middle)) (PreH12 : (middle <= j)) (PreH13 : (j <= right)) (PreH14 : (right <= count)) (PreH15 : (output = ((left + (i - left ) ) + (j - middle ) ))) (PreH16 : (left <= output)) (PreH17 : (output <= right)) (PreH18 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output )),
  (IntArray.full sourceHeight count source_h )
  **  (IntArray.full sourceIndex count source_i )
  **  (IntArray.full destinationHeight count dest_h )
  **  (IntArray.full destinationIndex count dest_i )
|--
  EX (dest_h_2: (@list Z))  (dest_i_2: (@list Z)) ,
  “ (HeightIndexRangeMergeResultNLogN source_h source_i dest0_h dest0_i dest_h_2 dest_i_2 left middle right ) ”
  &&  (IntArray.full sourceHeight count source_h )
  **  (IntArray.full sourceIndex count source_i )
  **  (IntArray.full destinationHeight count dest_h_2 )
  **  (IntArray.full destinationIndex count dest_i_2 )
) \/
(
forall (source_h: (@list Z)) (source_i: (@list Z)) (dest0_h: (@list Z)) (dest0_i: (@list Z)) (count: Z) (left: Z) (middle: Z) (right: Z) (dest_h: (@list Z)) (dest_i: (@list Z)) (i: Z) (j: Z) (output: Z)  (PreH1 : (j >= right)) (PreH2 : (((@Zlength Z) (source_h)) = count)) (PreH3 : (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h)))) (PreH4 : (((@Zlength Z) (dest0_h)) = count)) (PreH5 : (((@Zlength Z) (dest0_i)) = count)) (PreH6 : (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h)))) (PreH7 : (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i)))) (PreH8 : (i = middle)) (PreH9 : (0 <= left)) (PreH10 : (left <= i)) (PreH11 : (i <= middle)) (PreH12 : (middle <= j)) (PreH13 : (j <= right)) (PreH14 : (right <= count)) (PreH15 : (output = ((left + (i - left ) ) + (j - middle ) ))) (PreH16 : (left <= output)) (PreH17 : (output <= right)) (PreH18 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output )),
  TT && emp 
|--
  “ (HeightIndexRangeMergeResultNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right ) ”
  &&  emp
).

Definition mergeHeightIndexRunsNLogN_return_wit_1_split_goal_1 :=
forall (source_h: (@list Z)) (source_i: (@list Z)) (dest0_h: (@list Z)) (dest0_i: (@list Z)) (count: Z) (left: Z) (middle: Z) (right: Z) (dest_h: (@list Z)) (dest_i: (@list Z)) (i: Z) (j: Z) (output: Z)  (PreH1 : (j >= right)) (PreH2 : (((@Zlength Z) (source_h)) = count)) (PreH3 : (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h)))) (PreH4 : (((@Zlength Z) (dest0_h)) = count)) (PreH5 : (((@Zlength Z) (dest0_i)) = count)) (PreH6 : (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h)))) (PreH7 : (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i)))) (PreH8 : (i = middle)) (PreH9 : (0 <= left)) (PreH10 : (left <= i)) (PreH11 : (i <= middle)) (PreH12 : (middle <= j)) (PreH13 : (j <= right)) (PreH14 : (right <= count)) (PreH15 : (output = ((left + (i - left ) ) + (j - middle ) ))) (PreH16 : (left <= output)) (PreH17 : (output <= right)) (PreH18 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output )),
  (HeightIndexRangeMergeResultNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right )
.

Definition mergeHeightIndexRunsNLogN_partial_solve_wit_1 :=
forall (source_h: (@list Z)) (source_i: (@list Z)) (dest0_h: (@list Z)) (dest0_i: (@list Z)) (sourceHeight: Z) (sourceIndex: Z) (destinationHeight: Z) (destinationIndex: Z) (count: Z) (left: Z) (middle: Z) (right: Z) (dest_h: (@list Z)) (dest_i: (@list Z)) (i: Z) (j: Z) (output: Z)  (PreH1 : (j < right)) (PreH2 : (i < middle)) (PreH3 : (((@Zlength Z) (source_h)) = count)) (PreH4 : (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h)))) (PreH5 : (((@Zlength Z) (dest0_h)) = count)) (PreH6 : (((@Zlength Z) (dest0_i)) = count)) (PreH7 : (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h)))) (PreH8 : (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i)))) (PreH9 : (0 <= left)) (PreH10 : (left <= i)) (PreH11 : (i <= middle)) (PreH12 : (middle <= j)) (PreH13 : (j <= right)) (PreH14 : (right <= count)) (PreH15 : (output = ((left + (i - left ) ) + (j - middle ) ))) (PreH16 : (left <= output)) (PreH17 : (output <= right)) (PreH18 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output )),
  (IntArray.full sourceHeight count source_h )
  **  (IntArray.full sourceIndex count source_i )
  **  (IntArray.full destinationHeight count dest_h )
  **  (IntArray.full destinationIndex count dest_i )
|--
  “ (j < right) ”
  &&  “ (i < middle) ”
  &&  “ (((@Zlength Z) (source_h)) = count) ”
  &&  “ (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h))) ”
  &&  “ (((@Zlength Z) (dest0_h)) = count) ”
  &&  “ (((@Zlength Z) (dest0_i)) = count) ”
  &&  “ (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h))) ”
  &&  “ (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i))) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= i) ”
  &&  “ (i <= middle) ”
  &&  “ (middle <= j) ”
  &&  “ (j <= right) ”
  &&  “ (right <= count) ”
  &&  “ (output = ((left + (i - left ) ) + (j - middle ) )) ”
  &&  “ (left <= output) ”
  &&  “ (output <= right) ”
  &&  “ (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output ) ”
  &&  (((sourceHeight + (i * sizeof(INT)))) # Int  |-> (Znth i source_h 0))
  **  (IntArray.missing_i sourceHeight i 0 count source_h )
  **  (IntArray.full sourceIndex count source_i )
  **  (IntArray.full destinationHeight count dest_h )
  **  (IntArray.full destinationIndex count dest_i )
.

Definition mergeHeightIndexRunsNLogN_partial_solve_wit_2 :=
forall (source_h: (@list Z)) (source_i: (@list Z)) (dest0_h: (@list Z)) (dest0_i: (@list Z)) (sourceHeight: Z) (sourceIndex: Z) (destinationHeight: Z) (destinationIndex: Z) (count: Z) (left: Z) (middle: Z) (right: Z) (dest_h: (@list Z)) (dest_i: (@list Z)) (i: Z) (j: Z) (output: Z)  (PreH1 : (j < right)) (PreH2 : (i < middle)) (PreH3 : (((@Zlength Z) (source_h)) = count)) (PreH4 : (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h)))) (PreH5 : (((@Zlength Z) (dest0_h)) = count)) (PreH6 : (((@Zlength Z) (dest0_i)) = count)) (PreH7 : (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h)))) (PreH8 : (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i)))) (PreH9 : (0 <= left)) (PreH10 : (left <= i)) (PreH11 : (i <= middle)) (PreH12 : (middle <= j)) (PreH13 : (j <= right)) (PreH14 : (right <= count)) (PreH15 : (output = ((left + (i - left ) ) + (j - middle ) ))) (PreH16 : (left <= output)) (PreH17 : (output <= right)) (PreH18 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output )),
  (IntArray.full sourceHeight count source_h )
  **  (IntArray.full sourceIndex count source_i )
  **  (IntArray.full destinationHeight count dest_h )
  **  (IntArray.full destinationIndex count dest_i )
|--
  “ (j < right) ”
  &&  “ (i < middle) ”
  &&  “ (((@Zlength Z) (source_h)) = count) ”
  &&  “ (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h))) ”
  &&  “ (((@Zlength Z) (dest0_h)) = count) ”
  &&  “ (((@Zlength Z) (dest0_i)) = count) ”
  &&  “ (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h))) ”
  &&  “ (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i))) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= i) ”
  &&  “ (i <= middle) ”
  &&  “ (middle <= j) ”
  &&  “ (j <= right) ”
  &&  “ (right <= count) ”
  &&  “ (output = ((left + (i - left ) ) + (j - middle ) )) ”
  &&  “ (left <= output) ”
  &&  “ (output <= right) ”
  &&  “ (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output ) ”
  &&  (((sourceHeight + (j * sizeof(INT)))) # Int  |-> (Znth j source_h 0))
  **  (IntArray.missing_i sourceHeight j 0 count source_h )
  **  (IntArray.full sourceIndex count source_i )
  **  (IntArray.full destinationHeight count dest_h )
  **  (IntArray.full destinationIndex count dest_i )
.

Definition mergeHeightIndexRunsNLogN_partial_solve_wit_3 :=
forall (source_h: (@list Z)) (source_i: (@list Z)) (dest0_h: (@list Z)) (dest0_i: (@list Z)) (sourceHeight: Z) (sourceIndex: Z) (destinationHeight: Z) (destinationIndex: Z) (count: Z) (left: Z) (middle: Z) (right: Z) (dest_h: (@list Z)) (dest_i: (@list Z)) (i: Z) (j: Z) (output: Z)  (PreH1 : ((Znth i source_h 0) >= (Znth j source_h 0))) (PreH2 : (j < right)) (PreH3 : (i < middle)) (PreH4 : (((@Zlength Z) (source_h)) = count)) (PreH5 : (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h)))) (PreH6 : (((@Zlength Z) (dest0_h)) = count)) (PreH7 : (((@Zlength Z) (dest0_i)) = count)) (PreH8 : (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h)))) (PreH9 : (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i)))) (PreH10 : (0 <= left)) (PreH11 : (left <= i)) (PreH12 : (i <= middle)) (PreH13 : (middle <= j)) (PreH14 : (j <= right)) (PreH15 : (right <= count)) (PreH16 : (output = ((left + (i - left ) ) + (j - middle ) ))) (PreH17 : (left <= output)) (PreH18 : (output <= right)) (PreH19 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output )),
  (IntArray.full sourceHeight count source_h )
  **  (IntArray.full sourceIndex count source_i )
  **  (IntArray.full destinationHeight count dest_h )
  **  (IntArray.full destinationIndex count dest_i )
|--
  “ ((Znth i source_h 0) >= (Znth j source_h 0)) ”
  &&  “ (j < right) ”
  &&  “ (i < middle) ”
  &&  “ (((@Zlength Z) (source_h)) = count) ”
  &&  “ (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h))) ”
  &&  “ (((@Zlength Z) (dest0_h)) = count) ”
  &&  “ (((@Zlength Z) (dest0_i)) = count) ”
  &&  “ (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h))) ”
  &&  “ (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i))) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= i) ”
  &&  “ (i <= middle) ”
  &&  “ (middle <= j) ”
  &&  “ (j <= right) ”
  &&  “ (right <= count) ”
  &&  “ (output = ((left + (i - left ) ) + (j - middle ) )) ”
  &&  “ (left <= output) ”
  &&  “ (output <= right) ”
  &&  “ (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output ) ”
  &&  (((sourceHeight + (i * sizeof(INT)))) # Int  |-> (Znth i source_h 0))
  **  (IntArray.missing_i sourceHeight i 0 count source_h )
  **  (IntArray.full sourceIndex count source_i )
  **  (IntArray.full destinationHeight count dest_h )
  **  (IntArray.full destinationIndex count dest_i )
.

Definition mergeHeightIndexRunsNLogN_partial_solve_wit_4 :=
forall (source_h: (@list Z)) (source_i: (@list Z)) (dest0_h: (@list Z)) (dest0_i: (@list Z)) (sourceHeight: Z) (sourceIndex: Z) (destinationHeight: Z) (destinationIndex: Z) (count: Z) (left: Z) (middle: Z) (right: Z) (dest_h: (@list Z)) (dest_i: (@list Z)) (i: Z) (j: Z) (output: Z)  (PreH1 : ((Znth i source_h 0) >= (Znth j source_h 0))) (PreH2 : (j < right)) (PreH3 : (i < middle)) (PreH4 : (((@Zlength Z) (source_h)) = count)) (PreH5 : (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h)))) (PreH6 : (((@Zlength Z) (dest0_h)) = count)) (PreH7 : (((@Zlength Z) (dest0_i)) = count)) (PreH8 : (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h)))) (PreH9 : (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i)))) (PreH10 : (0 <= left)) (PreH11 : (left <= i)) (PreH12 : (i <= middle)) (PreH13 : (middle <= j)) (PreH14 : (j <= right)) (PreH15 : (right <= count)) (PreH16 : (output = ((left + (i - left ) ) + (j - middle ) ))) (PreH17 : (left <= output)) (PreH18 : (output <= right)) (PreH19 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output )),
  (IntArray.full sourceHeight count source_h )
  **  (IntArray.full sourceIndex count source_i )
  **  (IntArray.full destinationHeight count dest_h )
  **  (IntArray.full destinationIndex count dest_i )
|--
  “ ((Znth i source_h 0) >= (Znth j source_h 0)) ”
  &&  “ (j < right) ”
  &&  “ (i < middle) ”
  &&  “ (((@Zlength Z) (source_h)) = count) ”
  &&  “ (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h))) ”
  &&  “ (((@Zlength Z) (dest0_h)) = count) ”
  &&  “ (((@Zlength Z) (dest0_i)) = count) ”
  &&  “ (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h))) ”
  &&  “ (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i))) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= i) ”
  &&  “ (i <= middle) ”
  &&  “ (middle <= j) ”
  &&  “ (j <= right) ”
  &&  “ (right <= count) ”
  &&  “ (output = ((left + (i - left ) ) + (j - middle ) )) ”
  &&  “ (left <= output) ”
  &&  “ (output <= right) ”
  &&  “ (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output ) ”
  &&  (((destinationHeight + (output * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i destinationHeight output 0 count dest_h )
  **  (IntArray.full sourceHeight count source_h )
  **  (IntArray.full sourceIndex count source_i )
  **  (IntArray.full destinationIndex count dest_i )
.

Definition mergeHeightIndexRunsNLogN_partial_solve_wit_5 :=
forall (source_h: (@list Z)) (source_i: (@list Z)) (dest0_h: (@list Z)) (dest0_i: (@list Z)) (sourceHeight: Z) (sourceIndex: Z) (destinationHeight: Z) (destinationIndex: Z) (count: Z) (left: Z) (middle: Z) (right: Z) (dest_h: (@list Z)) (dest_i: (@list Z)) (i: Z) (j: Z) (output: Z)  (PreH1 : ((Znth i source_h 0) >= (Znth j source_h 0))) (PreH2 : (j < right)) (PreH3 : (i < middle)) (PreH4 : (((@Zlength Z) (source_h)) = count)) (PreH5 : (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h)))) (PreH6 : (((@Zlength Z) (dest0_h)) = count)) (PreH7 : (((@Zlength Z) (dest0_i)) = count)) (PreH8 : (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h)))) (PreH9 : (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i)))) (PreH10 : (0 <= left)) (PreH11 : (left <= i)) (PreH12 : (i <= middle)) (PreH13 : (middle <= j)) (PreH14 : (j <= right)) (PreH15 : (right <= count)) (PreH16 : (output = ((left + (i - left ) ) + (j - middle ) ))) (PreH17 : (left <= output)) (PreH18 : (output <= right)) (PreH19 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output )),
  (IntArray.full destinationHeight count ((@replace_Znth Z) (output) ((Znth i source_h 0)) (dest_h)) )
  **  (IntArray.full sourceHeight count source_h )
  **  (IntArray.full sourceIndex count source_i )
  **  (IntArray.full destinationIndex count dest_i )
|--
  “ ((Znth i source_h 0) >= (Znth j source_h 0)) ”
  &&  “ (j < right) ”
  &&  “ (i < middle) ”
  &&  “ (((@Zlength Z) (source_h)) = count) ”
  &&  “ (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h))) ”
  &&  “ (((@Zlength Z) (dest0_h)) = count) ”
  &&  “ (((@Zlength Z) (dest0_i)) = count) ”
  &&  “ (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h))) ”
  &&  “ (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i))) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= i) ”
  &&  “ (i <= middle) ”
  &&  “ (middle <= j) ”
  &&  “ (j <= right) ”
  &&  “ (right <= count) ”
  &&  “ (output = ((left + (i - left ) ) + (j - middle ) )) ”
  &&  “ (left <= output) ”
  &&  “ (output <= right) ”
  &&  “ (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output ) ”
  &&  (((sourceIndex + (i * sizeof(INT)))) # Int  |-> (Znth i source_i 0))
  **  (IntArray.missing_i sourceIndex i 0 count source_i )
  **  (IntArray.full destinationHeight count ((@replace_Znth Z) (output) ((Znth i source_h 0)) (dest_h)) )
  **  (IntArray.full sourceHeight count source_h )
  **  (IntArray.full destinationIndex count dest_i )
.

Definition mergeHeightIndexRunsNLogN_partial_solve_wit_6 :=
forall (source_h: (@list Z)) (source_i: (@list Z)) (dest0_h: (@list Z)) (dest0_i: (@list Z)) (sourceHeight: Z) (sourceIndex: Z) (destinationHeight: Z) (destinationIndex: Z) (count: Z) (left: Z) (middle: Z) (right: Z) (dest_h: (@list Z)) (dest_i: (@list Z)) (i: Z) (j: Z) (output: Z)  (PreH1 : ((Znth i source_h 0) >= (Znth j source_h 0))) (PreH2 : (j < right)) (PreH3 : (i < middle)) (PreH4 : (((@Zlength Z) (source_h)) = count)) (PreH5 : (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h)))) (PreH6 : (((@Zlength Z) (dest0_h)) = count)) (PreH7 : (((@Zlength Z) (dest0_i)) = count)) (PreH8 : (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h)))) (PreH9 : (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i)))) (PreH10 : (0 <= left)) (PreH11 : (left <= i)) (PreH12 : (i <= middle)) (PreH13 : (middle <= j)) (PreH14 : (j <= right)) (PreH15 : (right <= count)) (PreH16 : (output = ((left + (i - left ) ) + (j - middle ) ))) (PreH17 : (left <= output)) (PreH18 : (output <= right)) (PreH19 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output )),
  (IntArray.full sourceIndex count source_i )
  **  (IntArray.full destinationHeight count ((@replace_Znth Z) (output) ((Znth i source_h 0)) (dest_h)) )
  **  (IntArray.full sourceHeight count source_h )
  **  (IntArray.full destinationIndex count dest_i )
|--
  “ ((Znth i source_h 0) >= (Znth j source_h 0)) ”
  &&  “ (j < right) ”
  &&  “ (i < middle) ”
  &&  “ (((@Zlength Z) (source_h)) = count) ”
  &&  “ (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h))) ”
  &&  “ (((@Zlength Z) (dest0_h)) = count) ”
  &&  “ (((@Zlength Z) (dest0_i)) = count) ”
  &&  “ (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h))) ”
  &&  “ (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i))) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= i) ”
  &&  “ (i <= middle) ”
  &&  “ (middle <= j) ”
  &&  “ (j <= right) ”
  &&  “ (right <= count) ”
  &&  “ (output = ((left + (i - left ) ) + (j - middle ) )) ”
  &&  “ (left <= output) ”
  &&  “ (output <= right) ”
  &&  “ (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output ) ”
  &&  (((destinationIndex + (output * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i destinationIndex output 0 count dest_i )
  **  (IntArray.full sourceIndex count source_i )
  **  (IntArray.full destinationHeight count ((@replace_Znth Z) (output) ((Znth i source_h 0)) (dest_h)) )
  **  (IntArray.full sourceHeight count source_h )
.

Definition mergeHeightIndexRunsNLogN_partial_solve_wit_7 :=
forall (source_h: (@list Z)) (source_i: (@list Z)) (dest0_h: (@list Z)) (dest0_i: (@list Z)) (sourceHeight: Z) (sourceIndex: Z) (destinationHeight: Z) (destinationIndex: Z) (count: Z) (left: Z) (middle: Z) (right: Z) (dest_h: (@list Z)) (dest_i: (@list Z)) (i: Z) (j: Z) (output: Z)  (PreH1 : ((Znth i source_h 0) < (Znth j source_h 0))) (PreH2 : (j < right)) (PreH3 : (i < middle)) (PreH4 : (((@Zlength Z) (source_h)) = count)) (PreH5 : (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h)))) (PreH6 : (((@Zlength Z) (dest0_h)) = count)) (PreH7 : (((@Zlength Z) (dest0_i)) = count)) (PreH8 : (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h)))) (PreH9 : (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i)))) (PreH10 : (0 <= left)) (PreH11 : (left <= i)) (PreH12 : (i <= middle)) (PreH13 : (middle <= j)) (PreH14 : (j <= right)) (PreH15 : (right <= count)) (PreH16 : (output = ((left + (i - left ) ) + (j - middle ) ))) (PreH17 : (left <= output)) (PreH18 : (output <= right)) (PreH19 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output )),
  (IntArray.full sourceHeight count source_h )
  **  (IntArray.full sourceIndex count source_i )
  **  (IntArray.full destinationHeight count dest_h )
  **  (IntArray.full destinationIndex count dest_i )
|--
  “ ((Znth i source_h 0) < (Znth j source_h 0)) ”
  &&  “ (j < right) ”
  &&  “ (i < middle) ”
  &&  “ (((@Zlength Z) (source_h)) = count) ”
  &&  “ (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h))) ”
  &&  “ (((@Zlength Z) (dest0_h)) = count) ”
  &&  “ (((@Zlength Z) (dest0_i)) = count) ”
  &&  “ (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h))) ”
  &&  “ (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i))) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= i) ”
  &&  “ (i <= middle) ”
  &&  “ (middle <= j) ”
  &&  “ (j <= right) ”
  &&  “ (right <= count) ”
  &&  “ (output = ((left + (i - left ) ) + (j - middle ) )) ”
  &&  “ (left <= output) ”
  &&  “ (output <= right) ”
  &&  “ (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output ) ”
  &&  (((sourceHeight + (j * sizeof(INT)))) # Int  |-> (Znth j source_h 0))
  **  (IntArray.missing_i sourceHeight j 0 count source_h )
  **  (IntArray.full sourceIndex count source_i )
  **  (IntArray.full destinationHeight count dest_h )
  **  (IntArray.full destinationIndex count dest_i )
.

Definition mergeHeightIndexRunsNLogN_partial_solve_wit_8 :=
forall (source_h: (@list Z)) (source_i: (@list Z)) (dest0_h: (@list Z)) (dest0_i: (@list Z)) (sourceHeight: Z) (sourceIndex: Z) (destinationHeight: Z) (destinationIndex: Z) (count: Z) (left: Z) (middle: Z) (right: Z) (dest_h: (@list Z)) (dest_i: (@list Z)) (i: Z) (j: Z) (output: Z)  (PreH1 : ((Znth i source_h 0) < (Znth j source_h 0))) (PreH2 : (j < right)) (PreH3 : (i < middle)) (PreH4 : (((@Zlength Z) (source_h)) = count)) (PreH5 : (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h)))) (PreH6 : (((@Zlength Z) (dest0_h)) = count)) (PreH7 : (((@Zlength Z) (dest0_i)) = count)) (PreH8 : (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h)))) (PreH9 : (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i)))) (PreH10 : (0 <= left)) (PreH11 : (left <= i)) (PreH12 : (i <= middle)) (PreH13 : (middle <= j)) (PreH14 : (j <= right)) (PreH15 : (right <= count)) (PreH16 : (output = ((left + (i - left ) ) + (j - middle ) ))) (PreH17 : (left <= output)) (PreH18 : (output <= right)) (PreH19 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output )),
  (IntArray.full sourceHeight count source_h )
  **  (IntArray.full sourceIndex count source_i )
  **  (IntArray.full destinationHeight count dest_h )
  **  (IntArray.full destinationIndex count dest_i )
|--
  “ ((Znth i source_h 0) < (Znth j source_h 0)) ”
  &&  “ (j < right) ”
  &&  “ (i < middle) ”
  &&  “ (((@Zlength Z) (source_h)) = count) ”
  &&  “ (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h))) ”
  &&  “ (((@Zlength Z) (dest0_h)) = count) ”
  &&  “ (((@Zlength Z) (dest0_i)) = count) ”
  &&  “ (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h))) ”
  &&  “ (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i))) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= i) ”
  &&  “ (i <= middle) ”
  &&  “ (middle <= j) ”
  &&  “ (j <= right) ”
  &&  “ (right <= count) ”
  &&  “ (output = ((left + (i - left ) ) + (j - middle ) )) ”
  &&  “ (left <= output) ”
  &&  “ (output <= right) ”
  &&  “ (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output ) ”
  &&  (((destinationHeight + (output * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i destinationHeight output 0 count dest_h )
  **  (IntArray.full sourceHeight count source_h )
  **  (IntArray.full sourceIndex count source_i )
  **  (IntArray.full destinationIndex count dest_i )
.

Definition mergeHeightIndexRunsNLogN_partial_solve_wit_9 :=
forall (source_h: (@list Z)) (source_i: (@list Z)) (dest0_h: (@list Z)) (dest0_i: (@list Z)) (sourceHeight: Z) (sourceIndex: Z) (destinationHeight: Z) (destinationIndex: Z) (count: Z) (left: Z) (middle: Z) (right: Z) (dest_h: (@list Z)) (dest_i: (@list Z)) (i: Z) (j: Z) (output: Z)  (PreH1 : ((Znth i source_h 0) < (Znth j source_h 0))) (PreH2 : (j < right)) (PreH3 : (i < middle)) (PreH4 : (((@Zlength Z) (source_h)) = count)) (PreH5 : (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h)))) (PreH6 : (((@Zlength Z) (dest0_h)) = count)) (PreH7 : (((@Zlength Z) (dest0_i)) = count)) (PreH8 : (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h)))) (PreH9 : (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i)))) (PreH10 : (0 <= left)) (PreH11 : (left <= i)) (PreH12 : (i <= middle)) (PreH13 : (middle <= j)) (PreH14 : (j <= right)) (PreH15 : (right <= count)) (PreH16 : (output = ((left + (i - left ) ) + (j - middle ) ))) (PreH17 : (left <= output)) (PreH18 : (output <= right)) (PreH19 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output )),
  (IntArray.full destinationHeight count ((@replace_Znth Z) (output) ((Znth j source_h 0)) (dest_h)) )
  **  (IntArray.full sourceHeight count source_h )
  **  (IntArray.full sourceIndex count source_i )
  **  (IntArray.full destinationIndex count dest_i )
|--
  “ ((Znth i source_h 0) < (Znth j source_h 0)) ”
  &&  “ (j < right) ”
  &&  “ (i < middle) ”
  &&  “ (((@Zlength Z) (source_h)) = count) ”
  &&  “ (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h))) ”
  &&  “ (((@Zlength Z) (dest0_h)) = count) ”
  &&  “ (((@Zlength Z) (dest0_i)) = count) ”
  &&  “ (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h))) ”
  &&  “ (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i))) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= i) ”
  &&  “ (i <= middle) ”
  &&  “ (middle <= j) ”
  &&  “ (j <= right) ”
  &&  “ (right <= count) ”
  &&  “ (output = ((left + (i - left ) ) + (j - middle ) )) ”
  &&  “ (left <= output) ”
  &&  “ (output <= right) ”
  &&  “ (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output ) ”
  &&  (((sourceIndex + (j * sizeof(INT)))) # Int  |-> (Znth j source_i 0))
  **  (IntArray.missing_i sourceIndex j 0 count source_i )
  **  (IntArray.full destinationHeight count ((@replace_Znth Z) (output) ((Znth j source_h 0)) (dest_h)) )
  **  (IntArray.full sourceHeight count source_h )
  **  (IntArray.full destinationIndex count dest_i )
.

Definition mergeHeightIndexRunsNLogN_partial_solve_wit_10 :=
forall (source_h: (@list Z)) (source_i: (@list Z)) (dest0_h: (@list Z)) (dest0_i: (@list Z)) (sourceHeight: Z) (sourceIndex: Z) (destinationHeight: Z) (destinationIndex: Z) (count: Z) (left: Z) (middle: Z) (right: Z) (dest_h: (@list Z)) (dest_i: (@list Z)) (i: Z) (j: Z) (output: Z)  (PreH1 : ((Znth i source_h 0) < (Znth j source_h 0))) (PreH2 : (j < right)) (PreH3 : (i < middle)) (PreH4 : (((@Zlength Z) (source_h)) = count)) (PreH5 : (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h)))) (PreH6 : (((@Zlength Z) (dest0_h)) = count)) (PreH7 : (((@Zlength Z) (dest0_i)) = count)) (PreH8 : (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h)))) (PreH9 : (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i)))) (PreH10 : (0 <= left)) (PreH11 : (left <= i)) (PreH12 : (i <= middle)) (PreH13 : (middle <= j)) (PreH14 : (j <= right)) (PreH15 : (right <= count)) (PreH16 : (output = ((left + (i - left ) ) + (j - middle ) ))) (PreH17 : (left <= output)) (PreH18 : (output <= right)) (PreH19 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output )),
  (IntArray.full sourceIndex count source_i )
  **  (IntArray.full destinationHeight count ((@replace_Znth Z) (output) ((Znth j source_h 0)) (dest_h)) )
  **  (IntArray.full sourceHeight count source_h )
  **  (IntArray.full destinationIndex count dest_i )
|--
  “ ((Znth i source_h 0) < (Znth j source_h 0)) ”
  &&  “ (j < right) ”
  &&  “ (i < middle) ”
  &&  “ (((@Zlength Z) (source_h)) = count) ”
  &&  “ (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h))) ”
  &&  “ (((@Zlength Z) (dest0_h)) = count) ”
  &&  “ (((@Zlength Z) (dest0_i)) = count) ”
  &&  “ (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h))) ”
  &&  “ (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i))) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= i) ”
  &&  “ (i <= middle) ”
  &&  “ (middle <= j) ”
  &&  “ (j <= right) ”
  &&  “ (right <= count) ”
  &&  “ (output = ((left + (i - left ) ) + (j - middle ) )) ”
  &&  “ (left <= output) ”
  &&  “ (output <= right) ”
  &&  “ (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output ) ”
  &&  (((destinationIndex + (output * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i destinationIndex output 0 count dest_i )
  **  (IntArray.full sourceIndex count source_i )
  **  (IntArray.full destinationHeight count ((@replace_Znth Z) (output) ((Znth j source_h 0)) (dest_h)) )
  **  (IntArray.full sourceHeight count source_h )
.

Definition mergeHeightIndexRunsNLogN_partial_solve_wit_11 :=
forall (source_h: (@list Z)) (source_i: (@list Z)) (dest0_h: (@list Z)) (dest0_i: (@list Z)) (sourceHeight: Z) (sourceIndex: Z) (destinationHeight: Z) (destinationIndex: Z) (count: Z) (left: Z) (middle: Z) (right: Z) (dest_h: (@list Z)) (dest_i: (@list Z)) (j: Z) (i: Z) (output: Z)  (PreH1 : (i < middle)) (PreH2 : (((@Zlength Z) (source_h)) = count)) (PreH3 : (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h)))) (PreH4 : (((@Zlength Z) (dest0_h)) = count)) (PreH5 : (((@Zlength Z) (dest0_i)) = count)) (PreH6 : (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h)))) (PreH7 : (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i)))) (PreH8 : (j = right)) (PreH9 : (0 <= left)) (PreH10 : (left <= i)) (PreH11 : (i <= middle)) (PreH12 : (middle <= j)) (PreH13 : (j <= right)) (PreH14 : (right <= count)) (PreH15 : (output = ((left + (i - left ) ) + (j - middle ) ))) (PreH16 : (left <= output)) (PreH17 : (output <= right)) (PreH18 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output )),
  (IntArray.full sourceHeight count source_h )
  **  (IntArray.full sourceIndex count source_i )
  **  (IntArray.full destinationHeight count dest_h )
  **  (IntArray.full destinationIndex count dest_i )
|--
  “ (i < middle) ”
  &&  “ (((@Zlength Z) (source_h)) = count) ”
  &&  “ (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h))) ”
  &&  “ (((@Zlength Z) (dest0_h)) = count) ”
  &&  “ (((@Zlength Z) (dest0_i)) = count) ”
  &&  “ (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h))) ”
  &&  “ (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i))) ”
  &&  “ (j = right) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= i) ”
  &&  “ (i <= middle) ”
  &&  “ (middle <= j) ”
  &&  “ (j <= right) ”
  &&  “ (right <= count) ”
  &&  “ (output = ((left + (i - left ) ) + (j - middle ) )) ”
  &&  “ (left <= output) ”
  &&  “ (output <= right) ”
  &&  “ (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output ) ”
  &&  (((sourceHeight + (i * sizeof(INT)))) # Int  |-> (Znth i source_h 0))
  **  (IntArray.missing_i sourceHeight i 0 count source_h )
  **  (IntArray.full sourceIndex count source_i )
  **  (IntArray.full destinationHeight count dest_h )
  **  (IntArray.full destinationIndex count dest_i )
.

Definition mergeHeightIndexRunsNLogN_partial_solve_wit_12 :=
forall (source_h: (@list Z)) (source_i: (@list Z)) (dest0_h: (@list Z)) (dest0_i: (@list Z)) (sourceHeight: Z) (sourceIndex: Z) (destinationHeight: Z) (destinationIndex: Z) (count: Z) (left: Z) (middle: Z) (right: Z) (dest_h: (@list Z)) (dest_i: (@list Z)) (j: Z) (i: Z) (output: Z)  (PreH1 : (i < middle)) (PreH2 : (((@Zlength Z) (source_h)) = count)) (PreH3 : (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h)))) (PreH4 : (((@Zlength Z) (dest0_h)) = count)) (PreH5 : (((@Zlength Z) (dest0_i)) = count)) (PreH6 : (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h)))) (PreH7 : (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i)))) (PreH8 : (j = right)) (PreH9 : (0 <= left)) (PreH10 : (left <= i)) (PreH11 : (i <= middle)) (PreH12 : (middle <= j)) (PreH13 : (j <= right)) (PreH14 : (right <= count)) (PreH15 : (output = ((left + (i - left ) ) + (j - middle ) ))) (PreH16 : (left <= output)) (PreH17 : (output <= right)) (PreH18 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output )),
  (IntArray.full sourceHeight count source_h )
  **  (IntArray.full sourceIndex count source_i )
  **  (IntArray.full destinationHeight count dest_h )
  **  (IntArray.full destinationIndex count dest_i )
|--
  “ (i < middle) ”
  &&  “ (((@Zlength Z) (source_h)) = count) ”
  &&  “ (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h))) ”
  &&  “ (((@Zlength Z) (dest0_h)) = count) ”
  &&  “ (((@Zlength Z) (dest0_i)) = count) ”
  &&  “ (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h))) ”
  &&  “ (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i))) ”
  &&  “ (j = right) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= i) ”
  &&  “ (i <= middle) ”
  &&  “ (middle <= j) ”
  &&  “ (j <= right) ”
  &&  “ (right <= count) ”
  &&  “ (output = ((left + (i - left ) ) + (j - middle ) )) ”
  &&  “ (left <= output) ”
  &&  “ (output <= right) ”
  &&  “ (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output ) ”
  &&  (((destinationHeight + (output * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i destinationHeight output 0 count dest_h )
  **  (IntArray.full sourceHeight count source_h )
  **  (IntArray.full sourceIndex count source_i )
  **  (IntArray.full destinationIndex count dest_i )
.

Definition mergeHeightIndexRunsNLogN_partial_solve_wit_13 :=
forall (source_h: (@list Z)) (source_i: (@list Z)) (dest0_h: (@list Z)) (dest0_i: (@list Z)) (sourceHeight: Z) (sourceIndex: Z) (destinationHeight: Z) (destinationIndex: Z) (count: Z) (left: Z) (middle: Z) (right: Z) (dest_h: (@list Z)) (dest_i: (@list Z)) (j: Z) (i: Z) (output: Z)  (PreH1 : (i < middle)) (PreH2 : (((@Zlength Z) (source_h)) = count)) (PreH3 : (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h)))) (PreH4 : (((@Zlength Z) (dest0_h)) = count)) (PreH5 : (((@Zlength Z) (dest0_i)) = count)) (PreH6 : (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h)))) (PreH7 : (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i)))) (PreH8 : (j = right)) (PreH9 : (0 <= left)) (PreH10 : (left <= i)) (PreH11 : (i <= middle)) (PreH12 : (middle <= j)) (PreH13 : (j <= right)) (PreH14 : (right <= count)) (PreH15 : (output = ((left + (i - left ) ) + (j - middle ) ))) (PreH16 : (left <= output)) (PreH17 : (output <= right)) (PreH18 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output )),
  (IntArray.full destinationHeight count ((@replace_Znth Z) (output) ((Znth i source_h 0)) (dest_h)) )
  **  (IntArray.full sourceHeight count source_h )
  **  (IntArray.full sourceIndex count source_i )
  **  (IntArray.full destinationIndex count dest_i )
|--
  “ (i < middle) ”
  &&  “ (((@Zlength Z) (source_h)) = count) ”
  &&  “ (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h))) ”
  &&  “ (((@Zlength Z) (dest0_h)) = count) ”
  &&  “ (((@Zlength Z) (dest0_i)) = count) ”
  &&  “ (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h))) ”
  &&  “ (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i))) ”
  &&  “ (j = right) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= i) ”
  &&  “ (i <= middle) ”
  &&  “ (middle <= j) ”
  &&  “ (j <= right) ”
  &&  “ (right <= count) ”
  &&  “ (output = ((left + (i - left ) ) + (j - middle ) )) ”
  &&  “ (left <= output) ”
  &&  “ (output <= right) ”
  &&  “ (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output ) ”
  &&  (((sourceIndex + (i * sizeof(INT)))) # Int  |-> (Znth i source_i 0))
  **  (IntArray.missing_i sourceIndex i 0 count source_i )
  **  (IntArray.full destinationHeight count ((@replace_Znth Z) (output) ((Znth i source_h 0)) (dest_h)) )
  **  (IntArray.full sourceHeight count source_h )
  **  (IntArray.full destinationIndex count dest_i )
.

Definition mergeHeightIndexRunsNLogN_partial_solve_wit_14 :=
forall (source_h: (@list Z)) (source_i: (@list Z)) (dest0_h: (@list Z)) (dest0_i: (@list Z)) (sourceHeight: Z) (sourceIndex: Z) (destinationHeight: Z) (destinationIndex: Z) (count: Z) (left: Z) (middle: Z) (right: Z) (dest_h: (@list Z)) (dest_i: (@list Z)) (j: Z) (i: Z) (output: Z)  (PreH1 : (i < middle)) (PreH2 : (((@Zlength Z) (source_h)) = count)) (PreH3 : (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h)))) (PreH4 : (((@Zlength Z) (dest0_h)) = count)) (PreH5 : (((@Zlength Z) (dest0_i)) = count)) (PreH6 : (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h)))) (PreH7 : (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i)))) (PreH8 : (j = right)) (PreH9 : (0 <= left)) (PreH10 : (left <= i)) (PreH11 : (i <= middle)) (PreH12 : (middle <= j)) (PreH13 : (j <= right)) (PreH14 : (right <= count)) (PreH15 : (output = ((left + (i - left ) ) + (j - middle ) ))) (PreH16 : (left <= output)) (PreH17 : (output <= right)) (PreH18 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output )),
  (IntArray.full sourceIndex count source_i )
  **  (IntArray.full destinationHeight count ((@replace_Znth Z) (output) ((Znth i source_h 0)) (dest_h)) )
  **  (IntArray.full sourceHeight count source_h )
  **  (IntArray.full destinationIndex count dest_i )
|--
  “ (i < middle) ”
  &&  “ (((@Zlength Z) (source_h)) = count) ”
  &&  “ (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h))) ”
  &&  “ (((@Zlength Z) (dest0_h)) = count) ”
  &&  “ (((@Zlength Z) (dest0_i)) = count) ”
  &&  “ (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h))) ”
  &&  “ (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i))) ”
  &&  “ (j = right) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= i) ”
  &&  “ (i <= middle) ”
  &&  “ (middle <= j) ”
  &&  “ (j <= right) ”
  &&  “ (right <= count) ”
  &&  “ (output = ((left + (i - left ) ) + (j - middle ) )) ”
  &&  “ (left <= output) ”
  &&  “ (output <= right) ”
  &&  “ (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output ) ”
  &&  (((destinationIndex + (output * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i destinationIndex output 0 count dest_i )
  **  (IntArray.full sourceIndex count source_i )
  **  (IntArray.full destinationHeight count ((@replace_Znth Z) (output) ((Znth i source_h 0)) (dest_h)) )
  **  (IntArray.full sourceHeight count source_h )
.

Definition mergeHeightIndexRunsNLogN_partial_solve_wit_15 :=
forall (source_h: (@list Z)) (source_i: (@list Z)) (dest0_h: (@list Z)) (dest0_i: (@list Z)) (sourceHeight: Z) (sourceIndex: Z) (destinationHeight: Z) (destinationIndex: Z) (count: Z) (left: Z) (middle: Z) (right: Z) (dest_h: (@list Z)) (dest_i: (@list Z)) (i: Z) (j: Z) (output: Z)  (PreH1 : (j < right)) (PreH2 : (((@Zlength Z) (source_h)) = count)) (PreH3 : (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h)))) (PreH4 : (((@Zlength Z) (dest0_h)) = count)) (PreH5 : (((@Zlength Z) (dest0_i)) = count)) (PreH6 : (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h)))) (PreH7 : (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i)))) (PreH8 : (i = middle)) (PreH9 : (0 <= left)) (PreH10 : (left <= i)) (PreH11 : (i <= middle)) (PreH12 : (middle <= j)) (PreH13 : (j <= right)) (PreH14 : (right <= count)) (PreH15 : (output = ((left + (i - left ) ) + (j - middle ) ))) (PreH16 : (left <= output)) (PreH17 : (output <= right)) (PreH18 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output )),
  (IntArray.full sourceHeight count source_h )
  **  (IntArray.full sourceIndex count source_i )
  **  (IntArray.full destinationHeight count dest_h )
  **  (IntArray.full destinationIndex count dest_i )
|--
  “ (j < right) ”
  &&  “ (((@Zlength Z) (source_h)) = count) ”
  &&  “ (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h))) ”
  &&  “ (((@Zlength Z) (dest0_h)) = count) ”
  &&  “ (((@Zlength Z) (dest0_i)) = count) ”
  &&  “ (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h))) ”
  &&  “ (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i))) ”
  &&  “ (i = middle) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= i) ”
  &&  “ (i <= middle) ”
  &&  “ (middle <= j) ”
  &&  “ (j <= right) ”
  &&  “ (right <= count) ”
  &&  “ (output = ((left + (i - left ) ) + (j - middle ) )) ”
  &&  “ (left <= output) ”
  &&  “ (output <= right) ”
  &&  “ (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output ) ”
  &&  (((sourceHeight + (j * sizeof(INT)))) # Int  |-> (Znth j source_h 0))
  **  (IntArray.missing_i sourceHeight j 0 count source_h )
  **  (IntArray.full sourceIndex count source_i )
  **  (IntArray.full destinationHeight count dest_h )
  **  (IntArray.full destinationIndex count dest_i )
.

Definition mergeHeightIndexRunsNLogN_partial_solve_wit_16 :=
forall (source_h: (@list Z)) (source_i: (@list Z)) (dest0_h: (@list Z)) (dest0_i: (@list Z)) (sourceHeight: Z) (sourceIndex: Z) (destinationHeight: Z) (destinationIndex: Z) (count: Z) (left: Z) (middle: Z) (right: Z) (dest_h: (@list Z)) (dest_i: (@list Z)) (i: Z) (j: Z) (output: Z)  (PreH1 : (j < right)) (PreH2 : (((@Zlength Z) (source_h)) = count)) (PreH3 : (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h)))) (PreH4 : (((@Zlength Z) (dest0_h)) = count)) (PreH5 : (((@Zlength Z) (dest0_i)) = count)) (PreH6 : (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h)))) (PreH7 : (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i)))) (PreH8 : (i = middle)) (PreH9 : (0 <= left)) (PreH10 : (left <= i)) (PreH11 : (i <= middle)) (PreH12 : (middle <= j)) (PreH13 : (j <= right)) (PreH14 : (right <= count)) (PreH15 : (output = ((left + (i - left ) ) + (j - middle ) ))) (PreH16 : (left <= output)) (PreH17 : (output <= right)) (PreH18 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output )),
  (IntArray.full sourceHeight count source_h )
  **  (IntArray.full sourceIndex count source_i )
  **  (IntArray.full destinationHeight count dest_h )
  **  (IntArray.full destinationIndex count dest_i )
|--
  “ (j < right) ”
  &&  “ (((@Zlength Z) (source_h)) = count) ”
  &&  “ (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h))) ”
  &&  “ (((@Zlength Z) (dest0_h)) = count) ”
  &&  “ (((@Zlength Z) (dest0_i)) = count) ”
  &&  “ (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h))) ”
  &&  “ (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i))) ”
  &&  “ (i = middle) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= i) ”
  &&  “ (i <= middle) ”
  &&  “ (middle <= j) ”
  &&  “ (j <= right) ”
  &&  “ (right <= count) ”
  &&  “ (output = ((left + (i - left ) ) + (j - middle ) )) ”
  &&  “ (left <= output) ”
  &&  “ (output <= right) ”
  &&  “ (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output ) ”
  &&  (((destinationHeight + (output * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i destinationHeight output 0 count dest_h )
  **  (IntArray.full sourceHeight count source_h )
  **  (IntArray.full sourceIndex count source_i )
  **  (IntArray.full destinationIndex count dest_i )
.

Definition mergeHeightIndexRunsNLogN_partial_solve_wit_17 :=
forall (source_h: (@list Z)) (source_i: (@list Z)) (dest0_h: (@list Z)) (dest0_i: (@list Z)) (sourceHeight: Z) (sourceIndex: Z) (destinationHeight: Z) (destinationIndex: Z) (count: Z) (left: Z) (middle: Z) (right: Z) (dest_h: (@list Z)) (dest_i: (@list Z)) (i: Z) (j: Z) (output: Z)  (PreH1 : (j < right)) (PreH2 : (((@Zlength Z) (source_h)) = count)) (PreH3 : (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h)))) (PreH4 : (((@Zlength Z) (dest0_h)) = count)) (PreH5 : (((@Zlength Z) (dest0_i)) = count)) (PreH6 : (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h)))) (PreH7 : (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i)))) (PreH8 : (i = middle)) (PreH9 : (0 <= left)) (PreH10 : (left <= i)) (PreH11 : (i <= middle)) (PreH12 : (middle <= j)) (PreH13 : (j <= right)) (PreH14 : (right <= count)) (PreH15 : (output = ((left + (i - left ) ) + (j - middle ) ))) (PreH16 : (left <= output)) (PreH17 : (output <= right)) (PreH18 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output )),
  (IntArray.full destinationHeight count ((@replace_Znth Z) (output) ((Znth j source_h 0)) (dest_h)) )
  **  (IntArray.full sourceHeight count source_h )
  **  (IntArray.full sourceIndex count source_i )
  **  (IntArray.full destinationIndex count dest_i )
|--
  “ (j < right) ”
  &&  “ (((@Zlength Z) (source_h)) = count) ”
  &&  “ (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h))) ”
  &&  “ (((@Zlength Z) (dest0_h)) = count) ”
  &&  “ (((@Zlength Z) (dest0_i)) = count) ”
  &&  “ (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h))) ”
  &&  “ (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i))) ”
  &&  “ (i = middle) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= i) ”
  &&  “ (i <= middle) ”
  &&  “ (middle <= j) ”
  &&  “ (j <= right) ”
  &&  “ (right <= count) ”
  &&  “ (output = ((left + (i - left ) ) + (j - middle ) )) ”
  &&  “ (left <= output) ”
  &&  “ (output <= right) ”
  &&  “ (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output ) ”
  &&  (((sourceIndex + (j * sizeof(INT)))) # Int  |-> (Znth j source_i 0))
  **  (IntArray.missing_i sourceIndex j 0 count source_i )
  **  (IntArray.full destinationHeight count ((@replace_Znth Z) (output) ((Znth j source_h 0)) (dest_h)) )
  **  (IntArray.full sourceHeight count source_h )
  **  (IntArray.full destinationIndex count dest_i )
.

Definition mergeHeightIndexRunsNLogN_partial_solve_wit_18 :=
forall (source_h: (@list Z)) (source_i: (@list Z)) (dest0_h: (@list Z)) (dest0_i: (@list Z)) (sourceHeight: Z) (sourceIndex: Z) (destinationHeight: Z) (destinationIndex: Z) (count: Z) (left: Z) (middle: Z) (right: Z) (dest_h: (@list Z)) (dest_i: (@list Z)) (i: Z) (j: Z) (output: Z)  (PreH1 : (j < right)) (PreH2 : (((@Zlength Z) (source_h)) = count)) (PreH3 : (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h)))) (PreH4 : (((@Zlength Z) (dest0_h)) = count)) (PreH5 : (((@Zlength Z) (dest0_i)) = count)) (PreH6 : (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h)))) (PreH7 : (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i)))) (PreH8 : (i = middle)) (PreH9 : (0 <= left)) (PreH10 : (left <= i)) (PreH11 : (i <= middle)) (PreH12 : (middle <= j)) (PreH13 : (j <= right)) (PreH14 : (right <= count)) (PreH15 : (output = ((left + (i - left ) ) + (j - middle ) ))) (PreH16 : (left <= output)) (PreH17 : (output <= right)) (PreH18 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output )),
  (IntArray.full sourceIndex count source_i )
  **  (IntArray.full destinationHeight count ((@replace_Znth Z) (output) ((Znth j source_h 0)) (dest_h)) )
  **  (IntArray.full sourceHeight count source_h )
  **  (IntArray.full destinationIndex count dest_i )
|--
  “ (j < right) ”
  &&  “ (((@Zlength Z) (source_h)) = count) ”
  &&  “ (((@Zlength Z) (source_i)) = ((@Zlength Z) (source_h))) ”
  &&  “ (((@Zlength Z) (dest0_h)) = count) ”
  &&  “ (((@Zlength Z) (dest0_i)) = count) ”
  &&  “ (((@Zlength Z) (dest_h)) = ((@Zlength Z) (dest0_h))) ”
  &&  “ (((@Zlength Z) (dest_i)) = ((@Zlength Z) (dest0_i))) ”
  &&  “ (i = middle) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= i) ”
  &&  “ (i <= middle) ”
  &&  “ (middle <= j) ”
  &&  “ (j <= right) ”
  &&  “ (right <= count) ”
  &&  “ (output = ((left + (i - left ) ) + (j - middle ) )) ”
  &&  “ (left <= output) ”
  &&  “ (output <= right) ”
  &&  “ (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output ) ”
  &&  (((destinationIndex + (output * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i destinationIndex output 0 count dest_i )
  **  (IntArray.full sourceIndex count source_i )
  **  (IntArray.full destinationHeight count ((@replace_Znth Z) (output) ((Znth j source_h 0)) (dest_h)) )
  **  (IntArray.full sourceHeight count source_h )
.

(*----- Function sortHeightIndexRangeNLogN -----*)

Definition sortHeightIndexRangeNLogN_safety_wit_1 :=
forall (work0_h: (@list Z)) (work0_i: (@list Z)) (buffer0_h: (@list Z)) (buffer0_i: (@list Z)) (workHeight: Z) (workIndex: Z) (bufferHeight: Z) (bufferIndex: Z) (count: Z) (left: Z) (right: Z)  (PreH1 : (((@Zlength Z) (work0_h)) = count)) (PreH2 : (((@Zlength Z) (work0_i)) = count)) (PreH3 : (((@Zlength Z) (buffer0_h)) = count)) (PreH4 : (((@Zlength Z) (buffer0_i)) = count)) (PreH5 : (0 <= left)) (PreH6 : (left <= right)) (PreH7 : (right <= count)) (PreH8 : (count <= 100000)),
  ((( &( "workHeight" ) )) # Ptr  |-> workHeight)
  **  ((( &( "workIndex" ) )) # Ptr  |-> workIndex)
  **  ((( &( "bufferHeight" ) )) # Ptr  |-> bufferHeight)
  **  ((( &( "bufferIndex" ) )) # Ptr  |-> bufferIndex)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  (IntArray.full workHeight count work0_h )
  **  (IntArray.full workIndex count work0_i )
  **  (IntArray.full bufferHeight count buffer0_h )
  **  (IntArray.full bufferIndex count buffer0_i )
|--
  “ ((right - left ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (right - left )) ”
.

Definition sortHeightIndexRangeNLogN_safety_wit_2 :=
forall (work0_h: (@list Z)) (work0_i: (@list Z)) (buffer0_h: (@list Z)) (buffer0_i: (@list Z)) (workHeight: Z) (workIndex: Z) (bufferHeight: Z) (bufferIndex: Z) (count: Z) (left: Z) (right: Z)  (PreH1 : (((@Zlength Z) (work0_h)) = count)) (PreH2 : (((@Zlength Z) (work0_i)) = count)) (PreH3 : (((@Zlength Z) (buffer0_h)) = count)) (PreH4 : (((@Zlength Z) (buffer0_i)) = count)) (PreH5 : (0 <= left)) (PreH6 : (left <= right)) (PreH7 : (right <= count)) (PreH8 : (count <= 100000)),
  ((( &( "workHeight" ) )) # Ptr  |-> workHeight)
  **  ((( &( "workIndex" ) )) # Ptr  |-> workIndex)
  **  ((( &( "bufferHeight" ) )) # Ptr  |-> bufferHeight)
  **  ((( &( "bufferIndex" ) )) # Ptr  |-> bufferIndex)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  (IntArray.full workHeight count work0_h )
  **  (IntArray.full workIndex count work0_i )
  **  (IntArray.full bufferHeight count buffer0_h )
  **  (IntArray.full bufferIndex count buffer0_i )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sortHeightIndexRangeNLogN_safety_wit_3 :=
(
forall (work0_h: (@list Z)) (work0_i: (@list Z)) (buffer0_h: (@list Z)) (buffer0_i: (@list Z)) (workHeight: Z) (workIndex: Z) (bufferHeight: Z) (bufferIndex: Z) (count: Z) (left: Z) (right: Z)  (PreH1 : ((right - left ) > 1)) (PreH2 : (((@Zlength Z) (work0_h)) = count)) (PreH3 : (((@Zlength Z) (work0_i)) = count)) (PreH4 : (((@Zlength Z) (buffer0_h)) = count)) (PreH5 : (((@Zlength Z) (buffer0_i)) = count)) (PreH6 : (0 <= left)) (PreH7 : (left <= right)) (PreH8 : (right <= count)) (PreH9 : (count <= 100000)),
  ((( &( "middle" ) )) # Int  |->_)
  **  ((( &( "workHeight" ) )) # Ptr  |-> workHeight)
  **  ((( &( "workIndex" ) )) # Ptr  |-> workIndex)
  **  ((( &( "bufferHeight" ) )) # Ptr  |-> bufferHeight)
  **  ((( &( "bufferIndex" ) )) # Ptr  |-> bufferIndex)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  (IntArray.full workHeight count work0_h )
  **  (IntArray.full workIndex count work0_i )
  **  (IntArray.full bufferHeight count buffer0_h )
  **  (IntArray.full bufferIndex count buffer0_i )
|--
  “ ((left + ((right - left ) ÷ 2 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (left + ((right - left ) ÷ 2 ) )) ”
) \/
(
forall (work0_h: (@list Z)) (work0_i: (@list Z)) (buffer0_h: (@list Z)) (buffer0_i: (@list Z)) (workHeight: Z) (workIndex: Z) (bufferHeight: Z) (bufferIndex: Z) (count: Z) (left: Z) (right: Z)  (PreH1 : ((right - left ) > 1)) (PreH2 : (((@Zlength Z) (work0_h)) = count)) (PreH3 : (((@Zlength Z) (work0_i)) = count)) (PreH4 : (((@Zlength Z) (buffer0_h)) = count)) (PreH5 : (((@Zlength Z) (buffer0_i)) = count)) (PreH6 : (0 <= left)) (PreH7 : (left <= right)) (PreH8 : (right <= count)) (PreH9 : (count <= 100000)),
  ((( &( "middle" ) )) # Int  |->_)
  **  ((( &( "workHeight" ) )) # Ptr  |-> workHeight)
  **  ((( &( "workIndex" ) )) # Ptr  |-> workIndex)
  **  ((( &( "bufferHeight" ) )) # Ptr  |-> bufferHeight)
  **  ((( &( "bufferIndex" ) )) # Ptr  |-> bufferIndex)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  (IntArray.full workHeight count work0_h )
  **  (IntArray.full workIndex count work0_i )
  **  (IntArray.full bufferHeight count buffer0_h )
  **  (IntArray.full bufferIndex count buffer0_i )
|--
  “ ((left + ((right - left ) ÷ 2 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (left + ((right - left ) ÷ 2 ) )) ”
).

Definition sortHeightIndexRangeNLogN_safety_wit_3_split_goal_1 :=
forall (work0_h: (@list Z)) (work0_i: (@list Z)) (buffer0_h: (@list Z)) (buffer0_i: (@list Z)) (workHeight: Z) (workIndex: Z) (bufferHeight: Z) (bufferIndex: Z) (count: Z) (left: Z) (right: Z)  (PreH1 : ((right - left ) > 1)) (PreH2 : (((@Zlength Z) (work0_h)) = count)) (PreH3 : (((@Zlength Z) (work0_i)) = count)) (PreH4 : (((@Zlength Z) (buffer0_h)) = count)) (PreH5 : (((@Zlength Z) (buffer0_i)) = count)) (PreH6 : (0 <= left)) (PreH7 : (left <= right)) (PreH8 : (right <= count)) (PreH9 : (count <= 100000)),
  ((( &( "middle" ) )) # Int  |->_)
  **  ((( &( "workHeight" ) )) # Ptr  |-> workHeight)
  **  ((( &( "workIndex" ) )) # Ptr  |-> workIndex)
  **  ((( &( "bufferHeight" ) )) # Ptr  |-> bufferHeight)
  **  ((( &( "bufferIndex" ) )) # Ptr  |-> bufferIndex)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  (IntArray.full workHeight count work0_h )
  **  (IntArray.full workIndex count work0_i )
  **  (IntArray.full bufferHeight count buffer0_h )
  **  (IntArray.full bufferIndex count buffer0_i )
|--
  “ ((left + ((right - left ) ÷ 2 ) ) <= INT_MAX) ”
.

Definition sortHeightIndexRangeNLogN_safety_wit_3_split_goal_2 :=
forall (work0_h: (@list Z)) (work0_i: (@list Z)) (buffer0_h: (@list Z)) (buffer0_i: (@list Z)) (workHeight: Z) (workIndex: Z) (bufferHeight: Z) (bufferIndex: Z) (count: Z) (left: Z) (right: Z)  (PreH1 : ((right - left ) > 1)) (PreH2 : (((@Zlength Z) (work0_h)) = count)) (PreH3 : (((@Zlength Z) (work0_i)) = count)) (PreH4 : (((@Zlength Z) (buffer0_h)) = count)) (PreH5 : (((@Zlength Z) (buffer0_i)) = count)) (PreH6 : (0 <= left)) (PreH7 : (left <= right)) (PreH8 : (right <= count)) (PreH9 : (count <= 100000)),
  ((( &( "middle" ) )) # Int  |->_)
  **  ((( &( "workHeight" ) )) # Ptr  |-> workHeight)
  **  ((( &( "workIndex" ) )) # Ptr  |-> workIndex)
  **  ((( &( "bufferHeight" ) )) # Ptr  |-> bufferHeight)
  **  ((( &( "bufferIndex" ) )) # Ptr  |-> bufferIndex)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  (IntArray.full workHeight count work0_h )
  **  (IntArray.full workIndex count work0_i )
  **  (IntArray.full bufferHeight count buffer0_h )
  **  (IntArray.full bufferIndex count buffer0_i )
|--
  “ ((INT_MIN) <= (left + ((right - left ) ÷ 2 ) )) ”
.

Definition sortHeightIndexRangeNLogN_safety_wit_4 :=
forall (work0_h: (@list Z)) (work0_i: (@list Z)) (buffer0_h: (@list Z)) (buffer0_i: (@list Z)) (workHeight: Z) (workIndex: Z) (bufferHeight: Z) (bufferIndex: Z) (count: Z) (left: Z) (right: Z)  (PreH1 : ((right - left ) > 1)) (PreH2 : (((@Zlength Z) (work0_h)) = count)) (PreH3 : (((@Zlength Z) (work0_i)) = count)) (PreH4 : (((@Zlength Z) (buffer0_h)) = count)) (PreH5 : (((@Zlength Z) (buffer0_i)) = count)) (PreH6 : (0 <= left)) (PreH7 : (left <= right)) (PreH8 : (right <= count)) (PreH9 : (count <= 100000)),
  ((( &( "middle" ) )) # Int  |->_)
  **  ((( &( "workHeight" ) )) # Ptr  |-> workHeight)
  **  ((( &( "workIndex" ) )) # Ptr  |-> workIndex)
  **  ((( &( "bufferHeight" ) )) # Ptr  |-> bufferHeight)
  **  ((( &( "bufferIndex" ) )) # Ptr  |-> bufferIndex)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  (IntArray.full workHeight count work0_h )
  **  (IntArray.full workIndex count work0_i )
  **  (IntArray.full bufferHeight count buffer0_h )
  **  (IntArray.full bufferIndex count buffer0_i )
|--
  “ (((right - left ) <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition sortHeightIndexRangeNLogN_safety_wit_5 :=
forall (work0_h: (@list Z)) (work0_i: (@list Z)) (buffer0_h: (@list Z)) (buffer0_i: (@list Z)) (workHeight: Z) (workIndex: Z) (bufferHeight: Z) (bufferIndex: Z) (count: Z) (left: Z) (right: Z)  (PreH1 : ((right - left ) > 1)) (PreH2 : (((@Zlength Z) (work0_h)) = count)) (PreH3 : (((@Zlength Z) (work0_i)) = count)) (PreH4 : (((@Zlength Z) (buffer0_h)) = count)) (PreH5 : (((@Zlength Z) (buffer0_i)) = count)) (PreH6 : (0 <= left)) (PreH7 : (left <= right)) (PreH8 : (right <= count)) (PreH9 : (count <= 100000)),
  ((( &( "middle" ) )) # Int  |->_)
  **  ((( &( "workHeight" ) )) # Ptr  |-> workHeight)
  **  ((( &( "workIndex" ) )) # Ptr  |-> workIndex)
  **  ((( &( "bufferHeight" ) )) # Ptr  |-> bufferHeight)
  **  ((( &( "bufferIndex" ) )) # Ptr  |-> bufferIndex)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  (IntArray.full workHeight count work0_h )
  **  (IntArray.full workIndex count work0_i )
  **  (IntArray.full bufferHeight count buffer0_h )
  **  (IntArray.full bufferIndex count buffer0_i )
|--
  “ ((right - left ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (right - left )) ”
.

Definition sortHeightIndexRangeNLogN_safety_wit_6 :=
forall (work0_h: (@list Z)) (work0_i: (@list Z)) (buffer0_h: (@list Z)) (buffer0_i: (@list Z)) (workHeight: Z) (workIndex: Z) (bufferHeight: Z) (bufferIndex: Z) (count: Z) (left: Z) (right: Z)  (PreH1 : ((right - left ) > 1)) (PreH2 : (((@Zlength Z) (work0_h)) = count)) (PreH3 : (((@Zlength Z) (work0_i)) = count)) (PreH4 : (((@Zlength Z) (buffer0_h)) = count)) (PreH5 : (((@Zlength Z) (buffer0_i)) = count)) (PreH6 : (0 <= left)) (PreH7 : (left <= right)) (PreH8 : (right <= count)) (PreH9 : (count <= 100000)),
  ((( &( "middle" ) )) # Int  |->_)
  **  ((( &( "workHeight" ) )) # Ptr  |-> workHeight)
  **  ((( &( "workIndex" ) )) # Ptr  |-> workIndex)
  **  ((( &( "bufferHeight" ) )) # Ptr  |-> bufferHeight)
  **  ((( &( "bufferIndex" ) )) # Ptr  |-> bufferIndex)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  (IntArray.full workHeight count work0_h )
  **  (IntArray.full workIndex count work0_i )
  **  (IntArray.full bufferHeight count buffer0_h )
  **  (IntArray.full bufferIndex count buffer0_i )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition sortHeightIndexRangeNLogN_safety_wit_7 :=
forall (work0_h: (@list Z)) (work0_i: (@list Z)) (workHeight: Z) (workIndex: Z) (bufferHeight: Z) (bufferIndex: Z) (count: Z) (left: Z) (right: Z) (work_mid_h: (@list Z)) (work_mid_i: (@list Z)) (work_h: (@list Z)) (work_i: (@list Z)) (buffer0_h: (@list Z)) (buffer0_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (work_h1: (@list Z)) (work_i1: (@list Z)) (middle: Z) (k: Z)  (PreH1 : (k < right)) (PreH2 : (count <= 100000)) (PreH3 : (left < middle)) (PreH4 : (middle < right)) (PreH5 : (((@Zlength Z) (work_mid_h)) = count)) (PreH6 : (((@Zlength Z) (work_mid_i)) = count)) (PreH7 : (((@Zlength Z) (work_h)) = count)) (PreH8 : (((@Zlength Z) (work_i)) = count)) (PreH9 : (((@Zlength Z) (work_h1)) = count)) (PreH10 : (((@Zlength Z) (work_i1)) = count)) (PreH11 : (((@Zlength Z) (buffer_h)) = count)) (PreH12 : (((@Zlength Z) (buffer_i)) = count)) (PreH13 : (0 <= left)) (PreH14 : (left <= k)) (PreH15 : (k <= right)) (PreH16 : (right <= count)) (PreH17 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_mid_h work_mid_i left middle )) (PreH18 : (HeightIndexRangeSortResultNLogN work_mid_h work_mid_i work_h work_i middle right )) (PreH19 : (HeightIndexRangeMergeResultNLogN work_h work_i buffer0_h buffer0_i buffer_h buffer_i left middle right )) (PreH20 : (CopyHeightIndexPrefixNLogN buffer_h buffer_i work_h work_i work_h1 work_i1 left right k )),
  (IntArray.full workIndex count ((@replace_Znth Z) (k) ((Znth k buffer_i 0)) (work_i1)) )
  **  (IntArray.full bufferIndex count buffer_i )
  **  (IntArray.full workHeight count ((@replace_Znth Z) (k) ((Znth k buffer_h 0)) (work_h1)) )
  **  (IntArray.full bufferHeight count buffer_h )
  **  ((( &( "workHeight" ) )) # Ptr  |-> workHeight)
  **  ((( &( "workIndex" ) )) # Ptr  |-> workIndex)
  **  ((( &( "bufferHeight" ) )) # Ptr  |-> bufferHeight)
  **  ((( &( "bufferIndex" ) )) # Ptr  |-> bufferIndex)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition sortHeightIndexRangeNLogN_entail_wit_1 :=
(
forall (work0_h: (@list Z)) (work0_i: (@list Z)) (buffer0_h: (@list Z)) (buffer0_i: (@list Z)) (workHeight: Z) (workIndex: Z) (bufferHeight: Z) (bufferIndex: Z) (count: Z) (left: Z) (right: Z) (work_h: (@list Z)) (work_i: (@list Z)) (work_h_2: (@list Z)) (work_i_2: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (dest_h: (@list Z)) (dest_i: (@list Z))  (PreH1 : (HeightIndexRangeMergeResultNLogN work_h_2 work_i_2 buffer_h buffer_i dest_h dest_i left (left + ((right - left ) ÷ 2 ) ) right )) (PreH2 : (HeightIndexRangeSortResultNLogN work_h work_i work_h_2 work_i_2 (left + ((right - left ) ÷ 2 ) ) right )) (PreH3 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_h work_i left (left + ((right - left ) ÷ 2 ) ) )) (PreH4 : ((right - left ) > 1)) (PreH5 : (((@Zlength Z) (work0_h)) = count)) (PreH6 : (((@Zlength Z) (work0_i)) = count)) (PreH7 : (((@Zlength Z) (buffer0_h)) = count)) (PreH8 : (((@Zlength Z) (buffer0_i)) = count)) (PreH9 : (0 <= left)) (PreH10 : (left <= right)) (PreH11 : (right <= count)) (PreH12 : (count <= 100000)),
  (IntArray.full workHeight count work_h_2 )
  **  (IntArray.full workIndex count work_i_2 )
  **  (IntArray.full bufferHeight count dest_h )
  **  (IntArray.full bufferIndex count dest_i )
|--
  EX (work_mid_h: (@list Z))  (work_mid_i: (@list Z))  (work_h_3: (@list Z))  (work_i_3: (@list Z))  (buffer0_h_2: (@list Z))  (buffer0_i_2: (@list Z))  (buffer_h_2: (@list Z))  (buffer_i_2: (@list Z))  (work_h1: (@list Z))  (work_i1: (@list Z)) ,
  “ (count <= 100000) ”
  &&  “ (left < (left + ((right - left ) ÷ 2 ) )) ”
  &&  “ ((left + ((right - left ) ÷ 2 ) ) < right) ”
  &&  “ (((@Zlength Z) (work_mid_h)) = count) ”
  &&  “ (((@Zlength Z) (work_mid_i)) = count) ”
  &&  “ (((@Zlength Z) (work_h_3)) = count) ”
  &&  “ (((@Zlength Z) (work_i_3)) = count) ”
  &&  “ (((@Zlength Z) (work_h1)) = count) ”
  &&  “ (((@Zlength Z) (work_i1)) = count) ”
  &&  “ (((@Zlength Z) (buffer_h_2)) = count) ”
  &&  “ (((@Zlength Z) (buffer_i_2)) = count) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= left) ”
  &&  “ (left <= right) ”
  &&  “ (right <= count) ”
  &&  “ (HeightIndexRangeSortResultNLogN work0_h work0_i work_mid_h work_mid_i left (left + ((right - left ) ÷ 2 ) ) ) ”
  &&  “ (HeightIndexRangeSortResultNLogN work_mid_h work_mid_i work_h_3 work_i_3 (left + ((right - left ) ÷ 2 ) ) right ) ”
  &&  “ (HeightIndexRangeMergeResultNLogN work_h_3 work_i_3 buffer0_h_2 buffer0_i_2 buffer_h_2 buffer_i_2 left (left + ((right - left ) ÷ 2 ) ) right ) ”
  &&  “ (CopyHeightIndexPrefixNLogN buffer_h_2 buffer_i_2 work_h_3 work_i_3 work_h1 work_i1 left right left ) ”
  &&  (IntArray.full workHeight count work_h1 )
  **  (IntArray.full workIndex count work_i1 )
  **  (IntArray.full bufferHeight count buffer_h_2 )
  **  (IntArray.full bufferIndex count buffer_i_2 )
) \/
(
forall (work0_h: (@list Z)) (work0_i: (@list Z)) (buffer0_h: (@list Z)) (buffer0_i: (@list Z)) (count: Z) (left: Z) (right: Z) (work_h: (@list Z)) (work_i: (@list Z)) (work_h_2: (@list Z)) (work_i_2: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (dest_h: (@list Z)) (dest_i: (@list Z))  (PreH1 : (HeightIndexRangeMergeResultNLogN work_h_2 work_i_2 buffer_h buffer_i dest_h dest_i left (left + ((right - left ) ÷ 2 ) ) right )) (PreH2 : (HeightIndexRangeSortResultNLogN work_h work_i work_h_2 work_i_2 (left + ((right - left ) ÷ 2 ) ) right )) (PreH3 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_h work_i left (left + ((right - left ) ÷ 2 ) ) )) (PreH4 : ((right - left ) > 1)) (PreH5 : (((@Zlength Z) (work0_h)) = count)) (PreH6 : (((@Zlength Z) (work0_i)) = count)) (PreH7 : (((@Zlength Z) (buffer0_h)) = count)) (PreH8 : (((@Zlength Z) (buffer0_i)) = count)) (PreH9 : (0 <= left)) (PreH10 : (left <= right)) (PreH11 : (right <= count)) (PreH12 : (count <= 100000)),
  TT && emp 
|--
  EX (buffer0_h_2: (@list Z))  (buffer0_i_2: (@list Z)) ,
  “ (left < (left + ((right - left ) ÷ 2 ) )) ”
  &&  “ ((left + ((right - left ) ÷ 2 ) ) < right) ”
  &&  “ (((@Zlength Z) (work_h_2)) = ((@Zlength Z) (work0_h))) ”
  &&  “ (((@Zlength Z) (work_i_2)) = ((@Zlength Z) (work0_h))) ”
  &&  “ (((@Zlength Z) (dest_h)) = ((@Zlength Z) (work0_h))) ”
  &&  “ (((@Zlength Z) (dest_i)) = ((@Zlength Z) (work0_h))) ”
  &&  “ (left <= left) ”
  &&  “ (HeightIndexRangeSortResultNLogN work0_h work0_i work0_h work0_h left (left + ((right - left ) ÷ 2 ) ) ) ”
  &&  “ (HeightIndexRangeSortResultNLogN work0_h work0_h work0_h work0_h (left + ((right - left ) ÷ 2 ) ) right ) ”
  &&  “ (HeightIndexRangeMergeResultNLogN work0_h work0_h buffer0_h_2 buffer0_i_2 dest_h dest_i left (left + ((right - left ) ÷ 2 ) ) right ) ”
  &&  “ (CopyHeightIndexPrefixNLogN dest_h dest_i work0_h work0_h work_h_2 work_i_2 left right left ) ”
  &&  emp
).

Definition sortHeightIndexRangeNLogN_entail_wit_2 :=
(
forall (work0_h: (@list Z)) (work0_i: (@list Z)) (workHeight: Z) (workIndex: Z) (bufferHeight: Z) (bufferIndex: Z) (count: Z) (left: Z) (right: Z) (work_mid_h: (@list Z)) (work_mid_i: (@list Z)) (work_h: (@list Z)) (work_i: (@list Z)) (buffer0_h: (@list Z)) (buffer0_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (work_h1: (@list Z)) (work_i1: (@list Z)) (middle: Z) (k: Z)  (PreH1 : (k < right)) (PreH2 : (count <= 100000)) (PreH3 : (left < middle)) (PreH4 : (middle < right)) (PreH5 : (((@Zlength Z) (work_mid_h)) = count)) (PreH6 : (((@Zlength Z) (work_mid_i)) = count)) (PreH7 : (((@Zlength Z) (work_h)) = count)) (PreH8 : (((@Zlength Z) (work_i)) = count)) (PreH9 : (((@Zlength Z) (work_h1)) = count)) (PreH10 : (((@Zlength Z) (work_i1)) = count)) (PreH11 : (((@Zlength Z) (buffer_h)) = count)) (PreH12 : (((@Zlength Z) (buffer_i)) = count)) (PreH13 : (0 <= left)) (PreH14 : (left <= k)) (PreH15 : (k <= right)) (PreH16 : (right <= count)) (PreH17 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_mid_h work_mid_i left middle )) (PreH18 : (HeightIndexRangeSortResultNLogN work_mid_h work_mid_i work_h work_i middle right )) (PreH19 : (HeightIndexRangeMergeResultNLogN work_h work_i buffer0_h buffer0_i buffer_h buffer_i left middle right )) (PreH20 : (CopyHeightIndexPrefixNLogN buffer_h buffer_i work_h work_i work_h1 work_i1 left right k )),
  (IntArray.full workIndex count ((@replace_Znth Z) (k) ((Znth k buffer_i 0)) (work_i1)) )
  **  (IntArray.full bufferIndex count buffer_i )
  **  (IntArray.full workHeight count ((@replace_Znth Z) (k) ((Znth k buffer_h 0)) (work_h1)) )
  **  (IntArray.full bufferHeight count buffer_h )
|--
  EX (work_mid_h_2: (@list Z))  (work_mid_i_2: (@list Z))  (work_h_2: (@list Z))  (work_i_2: (@list Z))  (buffer0_h_2: (@list Z))  (buffer0_i_2: (@list Z))  (buffer_h_2: (@list Z))  (buffer_i_2: (@list Z))  (work_h1_2: (@list Z))  (work_i1_2: (@list Z)) ,
  “ (count <= 100000) ”
  &&  “ (left < middle) ”
  &&  “ (middle < right) ”
  &&  “ (((@Zlength Z) (work_mid_h_2)) = count) ”
  &&  “ (((@Zlength Z) (work_mid_i_2)) = count) ”
  &&  “ (((@Zlength Z) (work_h_2)) = count) ”
  &&  “ (((@Zlength Z) (work_i_2)) = count) ”
  &&  “ (((@Zlength Z) (work_h1_2)) = count) ”
  &&  “ (((@Zlength Z) (work_i1_2)) = count) ”
  &&  “ (((@Zlength Z) (buffer_h_2)) = count) ”
  &&  “ (((@Zlength Z) (buffer_i_2)) = count) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= right) ”
  &&  “ (right <= count) ”
  &&  “ (HeightIndexRangeSortResultNLogN work0_h work0_i work_mid_h_2 work_mid_i_2 left middle ) ”
  &&  “ (HeightIndexRangeSortResultNLogN work_mid_h_2 work_mid_i_2 work_h_2 work_i_2 middle right ) ”
  &&  “ (HeightIndexRangeMergeResultNLogN work_h_2 work_i_2 buffer0_h_2 buffer0_i_2 buffer_h_2 buffer_i_2 left middle right ) ”
  &&  “ (CopyHeightIndexPrefixNLogN buffer_h_2 buffer_i_2 work_h_2 work_i_2 work_h1_2 work_i1_2 left right (k + 1 ) ) ”
  &&  (IntArray.full workHeight count work_h1_2 )
  **  (IntArray.full workIndex count work_i1_2 )
  **  (IntArray.full bufferHeight count buffer_h_2 )
  **  (IntArray.full bufferIndex count buffer_i_2 )
) \/
(
forall (work0_h: (@list Z)) (work0_i: (@list Z)) (count: Z) (left: Z) (right: Z) (work_mid_h: (@list Z)) (work_mid_i: (@list Z)) (work_h: (@list Z)) (work_i: (@list Z)) (buffer0_h: (@list Z)) (buffer0_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (work_h1: (@list Z)) (work_i1: (@list Z)) (middle: Z) (k: Z)  (PreH1 : (k < right)) (PreH2 : (count <= 100000)) (PreH3 : (left < middle)) (PreH4 : (middle < right)) (PreH5 : (((@Zlength Z) (work_mid_h)) = count)) (PreH6 : (((@Zlength Z) (work_mid_i)) = count)) (PreH7 : (((@Zlength Z) (work_h)) = count)) (PreH8 : (((@Zlength Z) (work_i)) = count)) (PreH9 : (((@Zlength Z) (work_h1)) = count)) (PreH10 : (((@Zlength Z) (work_i1)) = count)) (PreH11 : (((@Zlength Z) (buffer_h)) = count)) (PreH12 : (((@Zlength Z) (buffer_i)) = count)) (PreH13 : (0 <= left)) (PreH14 : (left <= k)) (PreH15 : (k <= right)) (PreH16 : (right <= count)) (PreH17 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_mid_h work_mid_i left middle )) (PreH18 : (HeightIndexRangeSortResultNLogN work_mid_h work_mid_i work_h work_i middle right )) (PreH19 : (HeightIndexRangeMergeResultNLogN work_h work_i buffer0_h buffer0_i buffer_h buffer_i left middle right )) (PreH20 : (CopyHeightIndexPrefixNLogN buffer_h buffer_i work_h work_i work_h1 work_i1 left right k )),
  TT && emp 
|--
  EX (buffer0_h_2: (@list Z))  (buffer0_i_2: (@list Z)) ,
  “ (((@Zlength Z) (((@replace_Znth Z) (k) ((Znth k buffer_h 0)) (work_h1)))) = ((@Zlength Z) (work_mid_h))) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (k) ((Znth k buffer_i 0)) (work_i1)))) = ((@Zlength Z) (work_mid_h))) ”
  &&  “ (left <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= right) ”
  &&  “ (HeightIndexRangeSortResultNLogN work0_h work0_i work_mid_h work_mid_h left middle ) ”
  &&  “ (HeightIndexRangeSortResultNLogN work_mid_h work_mid_h work_mid_h work_mid_h middle right ) ”
  &&  “ (HeightIndexRangeMergeResultNLogN work_mid_h work_mid_h buffer0_h_2 buffer0_i_2 buffer_h buffer_i left middle right ) ”
  &&  “ (CopyHeightIndexPrefixNLogN buffer_h buffer_i work_mid_h work_mid_h ((@replace_Znth Z) (k) ((Znth k buffer_h 0)) (work_h1)) ((@replace_Znth Z) (k) ((Znth k buffer_i 0)) (work_i1)) left right (k + 1 ) ) ”
  &&  emp
).

Definition sortHeightIndexRangeNLogN_return_wit_1 :=
(
forall (work0_h: (@list Z)) (work0_i: (@list Z)) (buffer0_h: (@list Z)) (buffer0_i: (@list Z)) (workHeight: Z) (workIndex: Z) (bufferHeight: Z) (bufferIndex: Z) (count: Z) (left: Z) (right: Z)  (PreH1 : ((right - left ) <= 1)) (PreH2 : (((@Zlength Z) (work0_h)) = count)) (PreH3 : (((@Zlength Z) (work0_i)) = count)) (PreH4 : (((@Zlength Z) (buffer0_h)) = count)) (PreH5 : (((@Zlength Z) (buffer0_i)) = count)) (PreH6 : (0 <= left)) (PreH7 : (left <= right)) (PreH8 : (right <= count)) (PreH9 : (count <= 100000)),
  (IntArray.full workHeight count work0_h )
  **  (IntArray.full workIndex count work0_i )
  **  (IntArray.full bufferHeight count buffer0_h )
  **  (IntArray.full bufferIndex count buffer0_i )
|--
  EX (work_h: (@list Z))  (work_i: (@list Z))  (buffer_h: (@list Z))  (buffer_i: (@list Z)) ,
  “ (HeightIndexRangeSortResultNLogN work0_h work0_i work_h work_i left right ) ”
  &&  (IntArray.full workHeight count work_h )
  **  (IntArray.full workIndex count work_i )
  **  (IntArray.full bufferHeight count buffer_h )
  **  (IntArray.full bufferIndex count buffer_i )
) \/
(
forall (work0_h: (@list Z)) (work0_i: (@list Z)) (buffer0_h: (@list Z)) (buffer0_i: (@list Z)) (count: Z) (left: Z) (right: Z)  (PreH1 : ((right - left ) <= 1)) (PreH2 : (((@Zlength Z) (work0_h)) = count)) (PreH3 : (((@Zlength Z) (work0_i)) = count)) (PreH4 : (((@Zlength Z) (buffer0_h)) = count)) (PreH5 : (((@Zlength Z) (buffer0_i)) = count)) (PreH6 : (0 <= left)) (PreH7 : (left <= right)) (PreH8 : (right <= count)) (PreH9 : (count <= 100000)),
  TT && emp 
|--
  “ (HeightIndexRangeSortResultNLogN work0_h work0_i work0_h work0_i left right ) ”
  &&  emp
).

Definition sortHeightIndexRangeNLogN_return_wit_1_split_goal_1 :=
forall (work0_h: (@list Z)) (work0_i: (@list Z)) (buffer0_h: (@list Z)) (buffer0_i: (@list Z)) (count: Z) (left: Z) (right: Z)  (PreH1 : ((right - left ) <= 1)) (PreH2 : (((@Zlength Z) (work0_h)) = count)) (PreH3 : (((@Zlength Z) (work0_i)) = count)) (PreH4 : (((@Zlength Z) (buffer0_h)) = count)) (PreH5 : (((@Zlength Z) (buffer0_i)) = count)) (PreH6 : (0 <= left)) (PreH7 : (left <= right)) (PreH8 : (right <= count)) (PreH9 : (count <= 100000)),
  (HeightIndexRangeSortResultNLogN work0_h work0_i work0_h work0_i left right )
.

Definition sortHeightIndexRangeNLogN_return_wit_2 :=
(
forall (work0_h: (@list Z)) (work0_i: (@list Z)) (workHeight: Z) (workIndex: Z) (bufferHeight: Z) (bufferIndex: Z) (count: Z) (left: Z) (right: Z) (work_mid_h: (@list Z)) (work_mid_i: (@list Z)) (work_h: (@list Z)) (work_i: (@list Z)) (buffer0_h: (@list Z)) (buffer0_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (work_h1: (@list Z)) (work_i1: (@list Z)) (middle: Z) (k: Z)  (PreH1 : (k >= right)) (PreH2 : (count <= 100000)) (PreH3 : (left < middle)) (PreH4 : (middle < right)) (PreH5 : (((@Zlength Z) (work_mid_h)) = count)) (PreH6 : (((@Zlength Z) (work_mid_i)) = count)) (PreH7 : (((@Zlength Z) (work_h)) = count)) (PreH8 : (((@Zlength Z) (work_i)) = count)) (PreH9 : (((@Zlength Z) (work_h1)) = count)) (PreH10 : (((@Zlength Z) (work_i1)) = count)) (PreH11 : (((@Zlength Z) (buffer_h)) = count)) (PreH12 : (((@Zlength Z) (buffer_i)) = count)) (PreH13 : (0 <= left)) (PreH14 : (left <= k)) (PreH15 : (k <= right)) (PreH16 : (right <= count)) (PreH17 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_mid_h work_mid_i left middle )) (PreH18 : (HeightIndexRangeSortResultNLogN work_mid_h work_mid_i work_h work_i middle right )) (PreH19 : (HeightIndexRangeMergeResultNLogN work_h work_i buffer0_h buffer0_i buffer_h buffer_i left middle right )) (PreH20 : (CopyHeightIndexPrefixNLogN buffer_h buffer_i work_h work_i work_h1 work_i1 left right k )),
  (IntArray.full workHeight count work_h1 )
  **  (IntArray.full workIndex count work_i1 )
  **  (IntArray.full bufferHeight count buffer_h )
  **  (IntArray.full bufferIndex count buffer_i )
|--
  EX (work_h_2: (@list Z))  (work_i_2: (@list Z))  (buffer_h_2: (@list Z))  (buffer_i_2: (@list Z)) ,
  “ (HeightIndexRangeSortResultNLogN work0_h work0_i work_h_2 work_i_2 left right ) ”
  &&  (IntArray.full workHeight count work_h_2 )
  **  (IntArray.full workIndex count work_i_2 )
  **  (IntArray.full bufferHeight count buffer_h_2 )
  **  (IntArray.full bufferIndex count buffer_i_2 )
) \/
(
forall (work0_h: (@list Z)) (work0_i: (@list Z)) (count: Z) (left: Z) (right: Z) (work_mid_h: (@list Z)) (work_mid_i: (@list Z)) (work_h: (@list Z)) (work_i: (@list Z)) (buffer0_h: (@list Z)) (buffer0_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (work_h1: (@list Z)) (work_i1: (@list Z)) (middle: Z) (k: Z)  (PreH1 : (k >= right)) (PreH2 : (count <= 100000)) (PreH3 : (left < middle)) (PreH4 : (middle < right)) (PreH5 : (((@Zlength Z) (work_mid_h)) = count)) (PreH6 : (((@Zlength Z) (work_mid_i)) = count)) (PreH7 : (((@Zlength Z) (work_h)) = count)) (PreH8 : (((@Zlength Z) (work_i)) = count)) (PreH9 : (((@Zlength Z) (work_h1)) = count)) (PreH10 : (((@Zlength Z) (work_i1)) = count)) (PreH11 : (((@Zlength Z) (buffer_h)) = count)) (PreH12 : (((@Zlength Z) (buffer_i)) = count)) (PreH13 : (0 <= left)) (PreH14 : (left <= k)) (PreH15 : (k <= right)) (PreH16 : (right <= count)) (PreH17 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_mid_h work_mid_i left middle )) (PreH18 : (HeightIndexRangeSortResultNLogN work_mid_h work_mid_i work_h work_i middle right )) (PreH19 : (HeightIndexRangeMergeResultNLogN work_h work_i buffer0_h buffer0_i buffer_h buffer_i left middle right )) (PreH20 : (CopyHeightIndexPrefixNLogN buffer_h buffer_i work_h work_i work_h1 work_i1 left right k )),
  TT && emp 
|--
  “ (HeightIndexRangeSortResultNLogN work0_h work0_i work_h1 work_i1 left right ) ”
  &&  emp
).

Definition sortHeightIndexRangeNLogN_return_wit_2_split_goal_1 :=
forall (work0_h: (@list Z)) (work0_i: (@list Z)) (count: Z) (left: Z) (right: Z) (work_mid_h: (@list Z)) (work_mid_i: (@list Z)) (work_h: (@list Z)) (work_i: (@list Z)) (buffer0_h: (@list Z)) (buffer0_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (work_h1: (@list Z)) (work_i1: (@list Z)) (middle: Z) (k: Z)  (PreH1 : (k >= right)) (PreH2 : (count <= 100000)) (PreH3 : (left < middle)) (PreH4 : (middle < right)) (PreH5 : (((@Zlength Z) (work_mid_h)) = count)) (PreH6 : (((@Zlength Z) (work_mid_i)) = count)) (PreH7 : (((@Zlength Z) (work_h)) = count)) (PreH8 : (((@Zlength Z) (work_i)) = count)) (PreH9 : (((@Zlength Z) (work_h1)) = count)) (PreH10 : (((@Zlength Z) (work_i1)) = count)) (PreH11 : (((@Zlength Z) (buffer_h)) = count)) (PreH12 : (((@Zlength Z) (buffer_i)) = count)) (PreH13 : (0 <= left)) (PreH14 : (left <= k)) (PreH15 : (k <= right)) (PreH16 : (right <= count)) (PreH17 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_mid_h work_mid_i left middle )) (PreH18 : (HeightIndexRangeSortResultNLogN work_mid_h work_mid_i work_h work_i middle right )) (PreH19 : (HeightIndexRangeMergeResultNLogN work_h work_i buffer0_h buffer0_i buffer_h buffer_i left middle right )) (PreH20 : (CopyHeightIndexPrefixNLogN buffer_h buffer_i work_h work_i work_h1 work_i1 left right k )),
  (HeightIndexRangeSortResultNLogN work0_h work0_i work_h1 work_i1 left right )
.

Definition sortHeightIndexRangeNLogN_partial_solve_wit_1_pure :=
(
forall (work0_h: (@list Z)) (work0_i: (@list Z)) (buffer0_h: (@list Z)) (buffer0_i: (@list Z)) (workHeight: Z) (workIndex: Z) (bufferHeight: Z) (bufferIndex: Z) (count: Z) (left: Z) (right: Z)  (PreH1 : ((right - left ) > 1)) (PreH2 : (((@Zlength Z) (work0_h)) = count)) (PreH3 : (((@Zlength Z) (work0_i)) = count)) (PreH4 : (((@Zlength Z) (buffer0_h)) = count)) (PreH5 : (((@Zlength Z) (buffer0_i)) = count)) (PreH6 : (0 <= left)) (PreH7 : (left <= right)) (PreH8 : (right <= count)) (PreH9 : (count <= 100000)),
  ((( &( "middle" ) )) # Int  |-> (left + ((right - left ) ÷ 2 ) ))
  **  ((( &( "workHeight" ) )) # Ptr  |-> workHeight)
  **  ((( &( "workIndex" ) )) # Ptr  |-> workIndex)
  **  ((( &( "bufferHeight" ) )) # Ptr  |-> bufferHeight)
  **  ((( &( "bufferIndex" ) )) # Ptr  |-> bufferIndex)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  (IntArray.full workHeight count work0_h )
  **  (IntArray.full workIndex count work0_i )
  **  (IntArray.full bufferHeight count buffer0_h )
  **  (IntArray.full bufferIndex count buffer0_i )
|--
  “ ((left + ((right - left ) ÷ 2 ) ) <= count) ”
  &&  “ (left <= (left + ((right - left ) ÷ 2 ) )) ”
) \/
(
forall (work0_h: (@list Z)) (work0_i: (@list Z)) (buffer0_h: (@list Z)) (buffer0_i: (@list Z)) (workHeight: Z) (workIndex: Z) (bufferHeight: Z) (bufferIndex: Z) (count: Z) (left: Z) (right: Z)  (PreH1 : (right <= INT_MAX)) (PreH2 : (left <= INT_MAX)) (PreH3 : (count <= INT_MAX)) (PreH4 : ((left + ((right - left ) ÷ 2 ) ) <= INT_MAX)) (PreH5 : (right >= INT_MIN)) (PreH6 : (left >= INT_MIN)) (PreH7 : (count >= INT_MIN)) (PreH8 : ((left + ((right - left ) ÷ 2 ) ) >= INT_MIN)) (PreH9 : ((right - left ) > 1)) (PreH10 : (((@Zlength Z) (work0_h)) = count)) (PreH11 : (((@Zlength Z) (work0_i)) = count)) (PreH12 : (((@Zlength Z) (buffer0_h)) = count)) (PreH13 : (((@Zlength Z) (buffer0_i)) = count)) (PreH14 : (0 <= left)) (PreH15 : (left <= right)) (PreH16 : (right <= count)) (PreH17 : (count <= 100000)),
  ((( &( "middle" ) )) # Int  |-> (left + ((right - left ) ÷ 2 ) ))
  **  ((( &( "workHeight" ) )) # Ptr  |-> workHeight)
  **  ((( &( "workIndex" ) )) # Ptr  |-> workIndex)
  **  ((( &( "bufferHeight" ) )) # Ptr  |-> bufferHeight)
  **  ((( &( "bufferIndex" ) )) # Ptr  |-> bufferIndex)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  (IntArray.full workHeight count work0_h )
  **  (IntArray.full workIndex count work0_i )
  **  (IntArray.full bufferHeight count buffer0_h )
  **  (IntArray.full bufferIndex count buffer0_i )
|--
  “ (left <= (left + ((right - left ) ÷ 2 ) )) ”
  &&  “ ((left + ((right - left ) ÷ 2 ) ) <= count) ”
).

Definition sortHeightIndexRangeNLogN_partial_solve_wit_1_pure_split_goal_1 :=
forall (work0_h: (@list Z)) (work0_i: (@list Z)) (buffer0_h: (@list Z)) (buffer0_i: (@list Z)) (workHeight: Z) (workIndex: Z) (bufferHeight: Z) (bufferIndex: Z) (count: Z) (left: Z) (right: Z)  (PreH1 : (right <= INT_MAX)) (PreH2 : (left <= INT_MAX)) (PreH3 : (count <= INT_MAX)) (PreH4 : ((left + ((right - left ) ÷ 2 ) ) <= INT_MAX)) (PreH5 : (right >= INT_MIN)) (PreH6 : (left >= INT_MIN)) (PreH7 : (count >= INT_MIN)) (PreH8 : ((left + ((right - left ) ÷ 2 ) ) >= INT_MIN)) (PreH9 : ((right - left ) > 1)) (PreH10 : (((@Zlength Z) (work0_h)) = count)) (PreH11 : (((@Zlength Z) (work0_i)) = count)) (PreH12 : (((@Zlength Z) (buffer0_h)) = count)) (PreH13 : (((@Zlength Z) (buffer0_i)) = count)) (PreH14 : (0 <= left)) (PreH15 : (left <= right)) (PreH16 : (right <= count)) (PreH17 : (count <= 100000)),
  ((( &( "middle" ) )) # Int  |-> (left + ((right - left ) ÷ 2 ) ))
  **  ((( &( "workHeight" ) )) # Ptr  |-> workHeight)
  **  ((( &( "workIndex" ) )) # Ptr  |-> workIndex)
  **  ((( &( "bufferHeight" ) )) # Ptr  |-> bufferHeight)
  **  ((( &( "bufferIndex" ) )) # Ptr  |-> bufferIndex)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  (IntArray.full workHeight count work0_h )
  **  (IntArray.full workIndex count work0_i )
  **  (IntArray.full bufferHeight count buffer0_h )
  **  (IntArray.full bufferIndex count buffer0_i )
|--
  “ (left <= (left + ((right - left ) ÷ 2 ) )) ”
.

Definition sortHeightIndexRangeNLogN_partial_solve_wit_1_pure_split_goal_2 :=
forall (work0_h: (@list Z)) (work0_i: (@list Z)) (buffer0_h: (@list Z)) (buffer0_i: (@list Z)) (workHeight: Z) (workIndex: Z) (bufferHeight: Z) (bufferIndex: Z) (count: Z) (left: Z) (right: Z)  (PreH1 : (right <= INT_MAX)) (PreH2 : (left <= INT_MAX)) (PreH3 : (count <= INT_MAX)) (PreH4 : ((left + ((right - left ) ÷ 2 ) ) <= INT_MAX)) (PreH5 : (right >= INT_MIN)) (PreH6 : (left >= INT_MIN)) (PreH7 : (count >= INT_MIN)) (PreH8 : ((left + ((right - left ) ÷ 2 ) ) >= INT_MIN)) (PreH9 : ((right - left ) > 1)) (PreH10 : (((@Zlength Z) (work0_h)) = count)) (PreH11 : (((@Zlength Z) (work0_i)) = count)) (PreH12 : (((@Zlength Z) (buffer0_h)) = count)) (PreH13 : (((@Zlength Z) (buffer0_i)) = count)) (PreH14 : (0 <= left)) (PreH15 : (left <= right)) (PreH16 : (right <= count)) (PreH17 : (count <= 100000)),
  ((( &( "middle" ) )) # Int  |-> (left + ((right - left ) ÷ 2 ) ))
  **  ((( &( "workHeight" ) )) # Ptr  |-> workHeight)
  **  ((( &( "workIndex" ) )) # Ptr  |-> workIndex)
  **  ((( &( "bufferHeight" ) )) # Ptr  |-> bufferHeight)
  **  ((( &( "bufferIndex" ) )) # Ptr  |-> bufferIndex)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  (IntArray.full workHeight count work0_h )
  **  (IntArray.full workIndex count work0_i )
  **  (IntArray.full bufferHeight count buffer0_h )
  **  (IntArray.full bufferIndex count buffer0_i )
|--
  “ ((left + ((right - left ) ÷ 2 ) ) <= count) ”
.

Definition sortHeightIndexRangeNLogN_partial_solve_wit_1_aux :=
forall (work0_h: (@list Z)) (work0_i: (@list Z)) (buffer0_h: (@list Z)) (buffer0_i: (@list Z)) (workHeight: Z) (workIndex: Z) (bufferHeight: Z) (bufferIndex: Z) (count: Z) (left: Z) (right: Z)  (PreH1 : ((right - left ) > 1)) (PreH2 : (((@Zlength Z) (work0_h)) = count)) (PreH3 : (((@Zlength Z) (work0_i)) = count)) (PreH4 : (((@Zlength Z) (buffer0_h)) = count)) (PreH5 : (((@Zlength Z) (buffer0_i)) = count)) (PreH6 : (0 <= left)) (PreH7 : (left <= right)) (PreH8 : (right <= count)) (PreH9 : (count <= 100000)),
  (IntArray.full workHeight count work0_h )
  **  (IntArray.full workIndex count work0_i )
  **  (IntArray.full bufferHeight count buffer0_h )
  **  (IntArray.full bufferIndex count buffer0_i )
|--
  “ (((@Zlength Z) (work0_h)) = count) ”
  &&  “ (((@Zlength Z) (work0_i)) = count) ”
  &&  “ (((@Zlength Z) (buffer0_h)) = count) ”
  &&  “ (((@Zlength Z) (buffer0_i)) = count) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= (left + ((right - left ) ÷ 2 ) )) ”
  &&  “ ((left + ((right - left ) ÷ 2 ) ) <= count) ”
  &&  “ (count <= 100000) ”
  &&  “ ((right - left ) > 1) ”
  &&  “ (((@Zlength Z) (work0_h)) = count) ”
  &&  “ (((@Zlength Z) (work0_i)) = count) ”
  &&  “ (((@Zlength Z) (buffer0_h)) = count) ”
  &&  “ (((@Zlength Z) (buffer0_i)) = count) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= right) ”
  &&  “ (right <= count) ”
  &&  “ (count <= 100000) ”
  &&  (IntArray.full workHeight count work0_h )
  **  (IntArray.full workIndex count work0_i )
  **  (IntArray.full bufferHeight count buffer0_h )
  **  (IntArray.full bufferIndex count buffer0_i )
.

Definition sortHeightIndexRangeNLogN_partial_solve_wit_1 := sortHeightIndexRangeNLogN_partial_solve_wit_1_pure -> sortHeightIndexRangeNLogN_partial_solve_wit_1_aux.

Definition sortHeightIndexRangeNLogN_partial_solve_wit_2_pure :=
(
forall (work0_h: (@list Z)) (work0_i: (@list Z)) (buffer0_h: (@list Z)) (buffer0_i: (@list Z)) (workHeight: Z) (workIndex: Z) (bufferHeight: Z) (bufferIndex: Z) (count: Z) (left: Z) (right: Z) (work_h: (@list Z)) (work_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z))  (PreH1 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_h work_i left (left + ((right - left ) ÷ 2 ) ) )) (PreH2 : ((right - left ) > 1)) (PreH3 : (((@Zlength Z) (work0_h)) = count)) (PreH4 : (((@Zlength Z) (work0_i)) = count)) (PreH5 : (((@Zlength Z) (buffer0_h)) = count)) (PreH6 : (((@Zlength Z) (buffer0_i)) = count)) (PreH7 : (0 <= left)) (PreH8 : (left <= right)) (PreH9 : (right <= count)) (PreH10 : (count <= 100000)),
  (IntArray.full workHeight count work_h )
  **  (IntArray.full workIndex count work_i )
  **  (IntArray.full bufferHeight count buffer_h )
  **  (IntArray.full bufferIndex count buffer_i )
  **  ((( &( "middle" ) )) # Int  |-> (left + ((right - left ) ÷ 2 ) ))
  **  ((( &( "workHeight" ) )) # Ptr  |-> workHeight)
  **  ((( &( "workIndex" ) )) # Ptr  |-> workIndex)
  **  ((( &( "bufferHeight" ) )) # Ptr  |-> bufferHeight)
  **  ((( &( "bufferIndex" ) )) # Ptr  |-> bufferIndex)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ ((left + ((right - left ) ÷ 2 ) ) <= right) ”
  &&  “ (0 <= (left + ((right - left ) ÷ 2 ) )) ”
  &&  “ (((@Zlength Z) (buffer_i)) = count) ”
  &&  “ (((@Zlength Z) (buffer_h)) = count) ”
  &&  “ (((@Zlength Z) (work_i)) = count) ”
  &&  “ (((@Zlength Z) (work_h)) = count) ”
) \/
(
forall (work0_h: (@list Z)) (work0_i: (@list Z)) (buffer0_h: (@list Z)) (buffer0_i: (@list Z)) (workHeight: Z) (workIndex: Z) (bufferHeight: Z) (bufferIndex: Z) (count: Z) (left: Z) (right: Z) (work_h: (@list Z)) (work_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z))  (PreH1 : (right <= INT_MAX)) (PreH2 : (left <= INT_MAX)) (PreH3 : (count <= INT_MAX)) (PreH4 : ((left + ((right - left ) ÷ 2 ) ) <= INT_MAX)) (PreH5 : (right >= INT_MIN)) (PreH6 : (left >= INT_MIN)) (PreH7 : (count >= INT_MIN)) (PreH8 : ((left + ((right - left ) ÷ 2 ) ) >= INT_MIN)) (PreH9 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_h work_i left (left + ((right - left ) ÷ 2 ) ) )) (PreH10 : ((right - left ) > 1)) (PreH11 : (((@Zlength Z) (work0_h)) = count)) (PreH12 : (((@Zlength Z) (work0_i)) = count)) (PreH13 : (((@Zlength Z) (buffer0_h)) = count)) (PreH14 : (((@Zlength Z) (buffer0_i)) = count)) (PreH15 : (0 <= left)) (PreH16 : (left <= right)) (PreH17 : (right <= count)) (PreH18 : (count <= 100000)),
  (IntArray.full workHeight count work_h )
  **  (IntArray.full workIndex count work_i )
  **  (IntArray.full bufferHeight count buffer_h )
  **  (IntArray.full bufferIndex count buffer_i )
  **  ((( &( "middle" ) )) # Int  |-> (left + ((right - left ) ÷ 2 ) ))
  **  ((( &( "workHeight" ) )) # Ptr  |-> workHeight)
  **  ((( &( "workIndex" ) )) # Ptr  |-> workIndex)
  **  ((( &( "bufferHeight" ) )) # Ptr  |-> bufferHeight)
  **  ((( &( "bufferIndex" ) )) # Ptr  |-> bufferIndex)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ (((@Zlength Z) (work_h)) = count) ”
  &&  “ (((@Zlength Z) (work_i)) = count) ”
  &&  “ (((@Zlength Z) (buffer_h)) = count) ”
  &&  “ (((@Zlength Z) (buffer_i)) = count) ”
  &&  “ (0 <= (left + ((right - left ) ÷ 2 ) )) ”
  &&  “ ((left + ((right - left ) ÷ 2 ) ) <= right) ”
).

Definition sortHeightIndexRangeNLogN_partial_solve_wit_2_pure_split_goal_1 :=
forall (work0_h: (@list Z)) (work0_i: (@list Z)) (buffer0_h: (@list Z)) (buffer0_i: (@list Z)) (workHeight: Z) (workIndex: Z) (bufferHeight: Z) (bufferIndex: Z) (count: Z) (left: Z) (right: Z) (work_h: (@list Z)) (work_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z))  (PreH1 : (right <= INT_MAX)) (PreH2 : (left <= INT_MAX)) (PreH3 : (count <= INT_MAX)) (PreH4 : ((left + ((right - left ) ÷ 2 ) ) <= INT_MAX)) (PreH5 : (right >= INT_MIN)) (PreH6 : (left >= INT_MIN)) (PreH7 : (count >= INT_MIN)) (PreH8 : ((left + ((right - left ) ÷ 2 ) ) >= INT_MIN)) (PreH9 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_h work_i left (left + ((right - left ) ÷ 2 ) ) )) (PreH10 : ((right - left ) > 1)) (PreH11 : (((@Zlength Z) (work0_h)) = count)) (PreH12 : (((@Zlength Z) (work0_i)) = count)) (PreH13 : (((@Zlength Z) (buffer0_h)) = count)) (PreH14 : (((@Zlength Z) (buffer0_i)) = count)) (PreH15 : (0 <= left)) (PreH16 : (left <= right)) (PreH17 : (right <= count)) (PreH18 : (count <= 100000)),
  (IntArray.full workHeight count work_h )
  **  (IntArray.full workIndex count work_i )
  **  (IntArray.full bufferHeight count buffer_h )
  **  (IntArray.full bufferIndex count buffer_i )
  **  ((( &( "middle" ) )) # Int  |-> (left + ((right - left ) ÷ 2 ) ))
  **  ((( &( "workHeight" ) )) # Ptr  |-> workHeight)
  **  ((( &( "workIndex" ) )) # Ptr  |-> workIndex)
  **  ((( &( "bufferHeight" ) )) # Ptr  |-> bufferHeight)
  **  ((( &( "bufferIndex" ) )) # Ptr  |-> bufferIndex)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ (((@Zlength Z) (work_h)) = count) ”
.

Definition sortHeightIndexRangeNLogN_partial_solve_wit_2_pure_split_goal_2 :=
forall (work0_h: (@list Z)) (work0_i: (@list Z)) (buffer0_h: (@list Z)) (buffer0_i: (@list Z)) (workHeight: Z) (workIndex: Z) (bufferHeight: Z) (bufferIndex: Z) (count: Z) (left: Z) (right: Z) (work_h: (@list Z)) (work_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z))  (PreH1 : (right <= INT_MAX)) (PreH2 : (left <= INT_MAX)) (PreH3 : (count <= INT_MAX)) (PreH4 : ((left + ((right - left ) ÷ 2 ) ) <= INT_MAX)) (PreH5 : (right >= INT_MIN)) (PreH6 : (left >= INT_MIN)) (PreH7 : (count >= INT_MIN)) (PreH8 : ((left + ((right - left ) ÷ 2 ) ) >= INT_MIN)) (PreH9 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_h work_i left (left + ((right - left ) ÷ 2 ) ) )) (PreH10 : ((right - left ) > 1)) (PreH11 : (((@Zlength Z) (work0_h)) = count)) (PreH12 : (((@Zlength Z) (work0_i)) = count)) (PreH13 : (((@Zlength Z) (buffer0_h)) = count)) (PreH14 : (((@Zlength Z) (buffer0_i)) = count)) (PreH15 : (0 <= left)) (PreH16 : (left <= right)) (PreH17 : (right <= count)) (PreH18 : (count <= 100000)),
  (IntArray.full workHeight count work_h )
  **  (IntArray.full workIndex count work_i )
  **  (IntArray.full bufferHeight count buffer_h )
  **  (IntArray.full bufferIndex count buffer_i )
  **  ((( &( "middle" ) )) # Int  |-> (left + ((right - left ) ÷ 2 ) ))
  **  ((( &( "workHeight" ) )) # Ptr  |-> workHeight)
  **  ((( &( "workIndex" ) )) # Ptr  |-> workIndex)
  **  ((( &( "bufferHeight" ) )) # Ptr  |-> bufferHeight)
  **  ((( &( "bufferIndex" ) )) # Ptr  |-> bufferIndex)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ (((@Zlength Z) (work_i)) = count) ”
.

Definition sortHeightIndexRangeNLogN_partial_solve_wit_2_pure_split_goal_3 :=
forall (work0_h: (@list Z)) (work0_i: (@list Z)) (buffer0_h: (@list Z)) (buffer0_i: (@list Z)) (workHeight: Z) (workIndex: Z) (bufferHeight: Z) (bufferIndex: Z) (count: Z) (left: Z) (right: Z) (work_h: (@list Z)) (work_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z))  (PreH1 : (right <= INT_MAX)) (PreH2 : (left <= INT_MAX)) (PreH3 : (count <= INT_MAX)) (PreH4 : ((left + ((right - left ) ÷ 2 ) ) <= INT_MAX)) (PreH5 : (right >= INT_MIN)) (PreH6 : (left >= INT_MIN)) (PreH7 : (count >= INT_MIN)) (PreH8 : ((left + ((right - left ) ÷ 2 ) ) >= INT_MIN)) (PreH9 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_h work_i left (left + ((right - left ) ÷ 2 ) ) )) (PreH10 : ((right - left ) > 1)) (PreH11 : (((@Zlength Z) (work0_h)) = count)) (PreH12 : (((@Zlength Z) (work0_i)) = count)) (PreH13 : (((@Zlength Z) (buffer0_h)) = count)) (PreH14 : (((@Zlength Z) (buffer0_i)) = count)) (PreH15 : (0 <= left)) (PreH16 : (left <= right)) (PreH17 : (right <= count)) (PreH18 : (count <= 100000)),
  (IntArray.full workHeight count work_h )
  **  (IntArray.full workIndex count work_i )
  **  (IntArray.full bufferHeight count buffer_h )
  **  (IntArray.full bufferIndex count buffer_i )
  **  ((( &( "middle" ) )) # Int  |-> (left + ((right - left ) ÷ 2 ) ))
  **  ((( &( "workHeight" ) )) # Ptr  |-> workHeight)
  **  ((( &( "workIndex" ) )) # Ptr  |-> workIndex)
  **  ((( &( "bufferHeight" ) )) # Ptr  |-> bufferHeight)
  **  ((( &( "bufferIndex" ) )) # Ptr  |-> bufferIndex)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ (((@Zlength Z) (buffer_h)) = count) ”
.

Definition sortHeightIndexRangeNLogN_partial_solve_wit_2_pure_split_goal_4 :=
forall (work0_h: (@list Z)) (work0_i: (@list Z)) (buffer0_h: (@list Z)) (buffer0_i: (@list Z)) (workHeight: Z) (workIndex: Z) (bufferHeight: Z) (bufferIndex: Z) (count: Z) (left: Z) (right: Z) (work_h: (@list Z)) (work_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z))  (PreH1 : (right <= INT_MAX)) (PreH2 : (left <= INT_MAX)) (PreH3 : (count <= INT_MAX)) (PreH4 : ((left + ((right - left ) ÷ 2 ) ) <= INT_MAX)) (PreH5 : (right >= INT_MIN)) (PreH6 : (left >= INT_MIN)) (PreH7 : (count >= INT_MIN)) (PreH8 : ((left + ((right - left ) ÷ 2 ) ) >= INT_MIN)) (PreH9 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_h work_i left (left + ((right - left ) ÷ 2 ) ) )) (PreH10 : ((right - left ) > 1)) (PreH11 : (((@Zlength Z) (work0_h)) = count)) (PreH12 : (((@Zlength Z) (work0_i)) = count)) (PreH13 : (((@Zlength Z) (buffer0_h)) = count)) (PreH14 : (((@Zlength Z) (buffer0_i)) = count)) (PreH15 : (0 <= left)) (PreH16 : (left <= right)) (PreH17 : (right <= count)) (PreH18 : (count <= 100000)),
  (IntArray.full workHeight count work_h )
  **  (IntArray.full workIndex count work_i )
  **  (IntArray.full bufferHeight count buffer_h )
  **  (IntArray.full bufferIndex count buffer_i )
  **  ((( &( "middle" ) )) # Int  |-> (left + ((right - left ) ÷ 2 ) ))
  **  ((( &( "workHeight" ) )) # Ptr  |-> workHeight)
  **  ((( &( "workIndex" ) )) # Ptr  |-> workIndex)
  **  ((( &( "bufferHeight" ) )) # Ptr  |-> bufferHeight)
  **  ((( &( "bufferIndex" ) )) # Ptr  |-> bufferIndex)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ (((@Zlength Z) (buffer_i)) = count) ”
.

Definition sortHeightIndexRangeNLogN_partial_solve_wit_2_pure_split_goal_5 :=
forall (work0_h: (@list Z)) (work0_i: (@list Z)) (buffer0_h: (@list Z)) (buffer0_i: (@list Z)) (workHeight: Z) (workIndex: Z) (bufferHeight: Z) (bufferIndex: Z) (count: Z) (left: Z) (right: Z) (work_h: (@list Z)) (work_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z))  (PreH1 : (right <= INT_MAX)) (PreH2 : (left <= INT_MAX)) (PreH3 : (count <= INT_MAX)) (PreH4 : ((left + ((right - left ) ÷ 2 ) ) <= INT_MAX)) (PreH5 : (right >= INT_MIN)) (PreH6 : (left >= INT_MIN)) (PreH7 : (count >= INT_MIN)) (PreH8 : ((left + ((right - left ) ÷ 2 ) ) >= INT_MIN)) (PreH9 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_h work_i left (left + ((right - left ) ÷ 2 ) ) )) (PreH10 : ((right - left ) > 1)) (PreH11 : (((@Zlength Z) (work0_h)) = count)) (PreH12 : (((@Zlength Z) (work0_i)) = count)) (PreH13 : (((@Zlength Z) (buffer0_h)) = count)) (PreH14 : (((@Zlength Z) (buffer0_i)) = count)) (PreH15 : (0 <= left)) (PreH16 : (left <= right)) (PreH17 : (right <= count)) (PreH18 : (count <= 100000)),
  (IntArray.full workHeight count work_h )
  **  (IntArray.full workIndex count work_i )
  **  (IntArray.full bufferHeight count buffer_h )
  **  (IntArray.full bufferIndex count buffer_i )
  **  ((( &( "middle" ) )) # Int  |-> (left + ((right - left ) ÷ 2 ) ))
  **  ((( &( "workHeight" ) )) # Ptr  |-> workHeight)
  **  ((( &( "workIndex" ) )) # Ptr  |-> workIndex)
  **  ((( &( "bufferHeight" ) )) # Ptr  |-> bufferHeight)
  **  ((( &( "bufferIndex" ) )) # Ptr  |-> bufferIndex)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ (0 <= (left + ((right - left ) ÷ 2 ) )) ”
.

Definition sortHeightIndexRangeNLogN_partial_solve_wit_2_pure_split_goal_6 :=
forall (work0_h: (@list Z)) (work0_i: (@list Z)) (buffer0_h: (@list Z)) (buffer0_i: (@list Z)) (workHeight: Z) (workIndex: Z) (bufferHeight: Z) (bufferIndex: Z) (count: Z) (left: Z) (right: Z) (work_h: (@list Z)) (work_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z))  (PreH1 : (right <= INT_MAX)) (PreH2 : (left <= INT_MAX)) (PreH3 : (count <= INT_MAX)) (PreH4 : ((left + ((right - left ) ÷ 2 ) ) <= INT_MAX)) (PreH5 : (right >= INT_MIN)) (PreH6 : (left >= INT_MIN)) (PreH7 : (count >= INT_MIN)) (PreH8 : ((left + ((right - left ) ÷ 2 ) ) >= INT_MIN)) (PreH9 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_h work_i left (left + ((right - left ) ÷ 2 ) ) )) (PreH10 : ((right - left ) > 1)) (PreH11 : (((@Zlength Z) (work0_h)) = count)) (PreH12 : (((@Zlength Z) (work0_i)) = count)) (PreH13 : (((@Zlength Z) (buffer0_h)) = count)) (PreH14 : (((@Zlength Z) (buffer0_i)) = count)) (PreH15 : (0 <= left)) (PreH16 : (left <= right)) (PreH17 : (right <= count)) (PreH18 : (count <= 100000)),
  (IntArray.full workHeight count work_h )
  **  (IntArray.full workIndex count work_i )
  **  (IntArray.full bufferHeight count buffer_h )
  **  (IntArray.full bufferIndex count buffer_i )
  **  ((( &( "middle" ) )) # Int  |-> (left + ((right - left ) ÷ 2 ) ))
  **  ((( &( "workHeight" ) )) # Ptr  |-> workHeight)
  **  ((( &( "workIndex" ) )) # Ptr  |-> workIndex)
  **  ((( &( "bufferHeight" ) )) # Ptr  |-> bufferHeight)
  **  ((( &( "bufferIndex" ) )) # Ptr  |-> bufferIndex)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ ((left + ((right - left ) ÷ 2 ) ) <= right) ”
.

Definition sortHeightIndexRangeNLogN_partial_solve_wit_2_aux :=
forall (work0_h: (@list Z)) (work0_i: (@list Z)) (buffer0_h: (@list Z)) (buffer0_i: (@list Z)) (workHeight: Z) (workIndex: Z) (bufferHeight: Z) (bufferIndex: Z) (count: Z) (left: Z) (right: Z) (work_h: (@list Z)) (work_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z))  (PreH1 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_h work_i left (left + ((right - left ) ÷ 2 ) ) )) (PreH2 : ((right - left ) > 1)) (PreH3 : (((@Zlength Z) (work0_h)) = count)) (PreH4 : (((@Zlength Z) (work0_i)) = count)) (PreH5 : (((@Zlength Z) (buffer0_h)) = count)) (PreH6 : (((@Zlength Z) (buffer0_i)) = count)) (PreH7 : (0 <= left)) (PreH8 : (left <= right)) (PreH9 : (right <= count)) (PreH10 : (count <= 100000)),
  (IntArray.full workHeight count work_h )
  **  (IntArray.full workIndex count work_i )
  **  (IntArray.full bufferHeight count buffer_h )
  **  (IntArray.full bufferIndex count buffer_i )
|--
  “ (((@Zlength Z) (work_h)) = count) ”
  &&  “ (((@Zlength Z) (work_i)) = count) ”
  &&  “ (((@Zlength Z) (buffer_h)) = count) ”
  &&  “ (((@Zlength Z) (buffer_i)) = count) ”
  &&  “ (0 <= (left + ((right - left ) ÷ 2 ) )) ”
  &&  “ ((left + ((right - left ) ÷ 2 ) ) <= right) ”
  &&  “ (right <= count) ”
  &&  “ (count <= 100000) ”
  &&  “ (HeightIndexRangeSortResultNLogN work0_h work0_i work_h work_i left (left + ((right - left ) ÷ 2 ) ) ) ”
  &&  “ ((right - left ) > 1) ”
  &&  “ (((@Zlength Z) (work0_h)) = count) ”
  &&  “ (((@Zlength Z) (work0_i)) = count) ”
  &&  “ (((@Zlength Z) (buffer0_h)) = count) ”
  &&  “ (((@Zlength Z) (buffer0_i)) = count) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= right) ”
  &&  “ (right <= count) ”
  &&  “ (count <= 100000) ”
  &&  (IntArray.full workHeight count work_h )
  **  (IntArray.full workIndex count work_i )
  **  (IntArray.full bufferHeight count buffer_h )
  **  (IntArray.full bufferIndex count buffer_i )
.

Definition sortHeightIndexRangeNLogN_partial_solve_wit_2 := sortHeightIndexRangeNLogN_partial_solve_wit_2_pure -> sortHeightIndexRangeNLogN_partial_solve_wit_2_aux.

Definition sortHeightIndexRangeNLogN_partial_solve_wit_3_pure :=
(
forall (work0_h: (@list Z)) (work0_i: (@list Z)) (buffer0_h: (@list Z)) (buffer0_i: (@list Z)) (workHeight: Z) (workIndex: Z) (bufferHeight: Z) (bufferIndex: Z) (count: Z) (left: Z) (right: Z) (work_h: (@list Z)) (work_i: (@list Z)) (work_h_2: (@list Z)) (work_i_2: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z))  (PreH1 : (HeightIndexRangeSortResultNLogN work_h work_i work_h_2 work_i_2 (left + ((right - left ) ÷ 2 ) ) right )) (PreH2 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_h work_i left (left + ((right - left ) ÷ 2 ) ) )) (PreH3 : ((right - left ) > 1)) (PreH4 : (((@Zlength Z) (work0_h)) = count)) (PreH5 : (((@Zlength Z) (work0_i)) = count)) (PreH6 : (((@Zlength Z) (buffer0_h)) = count)) (PreH7 : (((@Zlength Z) (buffer0_i)) = count)) (PreH8 : (0 <= left)) (PreH9 : (left <= right)) (PreH10 : (right <= count)) (PreH11 : (count <= 100000)),
  (IntArray.full workHeight count work_h_2 )
  **  (IntArray.full workIndex count work_i_2 )
  **  (IntArray.full bufferHeight count buffer_h )
  **  (IntArray.full bufferIndex count buffer_i )
  **  ((( &( "middle" ) )) # Int  |-> (left + ((right - left ) ÷ 2 ) ))
  **  ((( &( "workHeight" ) )) # Ptr  |-> workHeight)
  **  ((( &( "workIndex" ) )) # Ptr  |-> workIndex)
  **  ((( &( "bufferHeight" ) )) # Ptr  |-> bufferHeight)
  **  ((( &( "bufferIndex" ) )) # Ptr  |-> bufferIndex)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ (HeightIndexRangeDescendingNLogN work_h_2 (left + ((right - left ) ÷ 2 ) ) right ) ”
  &&  “ (HeightIndexRangeDescendingNLogN work_h_2 left (left + ((right - left ) ÷ 2 ) ) ) ”
  &&  “ ((left + ((right - left ) ÷ 2 ) ) <= right) ”
  &&  “ (left <= (left + ((right - left ) ÷ 2 ) )) ”
  &&  “ (((@Zlength Z) (buffer_i)) = count) ”
  &&  “ (((@Zlength Z) (buffer_h)) = count) ”
  &&  “ (((@Zlength Z) (work_i_2)) = count) ”
  &&  “ (((@Zlength Z) (work_h_2)) = count) ”
) \/
(
forall (work0_h: (@list Z)) (work0_i: (@list Z)) (buffer0_h: (@list Z)) (buffer0_i: (@list Z)) (workHeight: Z) (workIndex: Z) (bufferHeight: Z) (bufferIndex: Z) (count: Z) (left: Z) (right: Z) (work_h: (@list Z)) (work_i: (@list Z)) (work_h_2: (@list Z)) (work_i_2: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z))  (PreH1 : (right <= INT_MAX)) (PreH2 : (left <= INT_MAX)) (PreH3 : (count <= INT_MAX)) (PreH4 : ((left + ((right - left ) ÷ 2 ) ) <= INT_MAX)) (PreH5 : (right >= INT_MIN)) (PreH6 : (left >= INT_MIN)) (PreH7 : (count >= INT_MIN)) (PreH8 : ((left + ((right - left ) ÷ 2 ) ) >= INT_MIN)) (PreH9 : (HeightIndexRangeSortResultNLogN work_h work_i work_h_2 work_i_2 (left + ((right - left ) ÷ 2 ) ) right )) (PreH10 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_h work_i left (left + ((right - left ) ÷ 2 ) ) )) (PreH11 : ((right - left ) > 1)) (PreH12 : (((@Zlength Z) (work0_h)) = count)) (PreH13 : (((@Zlength Z) (work0_i)) = count)) (PreH14 : (((@Zlength Z) (buffer0_h)) = count)) (PreH15 : (((@Zlength Z) (buffer0_i)) = count)) (PreH16 : (0 <= left)) (PreH17 : (left <= right)) (PreH18 : (right <= count)) (PreH19 : (count <= 100000)),
  (IntArray.full workHeight count work_h_2 )
  **  (IntArray.full workIndex count work_i_2 )
  **  (IntArray.full bufferHeight count buffer_h )
  **  (IntArray.full bufferIndex count buffer_i )
  **  ((( &( "middle" ) )) # Int  |-> (left + ((right - left ) ÷ 2 ) ))
  **  ((( &( "workHeight" ) )) # Ptr  |-> workHeight)
  **  ((( &( "workIndex" ) )) # Ptr  |-> workIndex)
  **  ((( &( "bufferHeight" ) )) # Ptr  |-> bufferHeight)
  **  ((( &( "bufferIndex" ) )) # Ptr  |-> bufferIndex)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ (((@Zlength Z) (work_h_2)) = count) ”
  &&  “ (((@Zlength Z) (work_i_2)) = count) ”
  &&  “ (((@Zlength Z) (buffer_h)) = count) ”
  &&  “ (((@Zlength Z) (buffer_i)) = count) ”
  &&  “ (left <= (left + ((right - left ) ÷ 2 ) )) ”
  &&  “ ((left + ((right - left ) ÷ 2 ) ) <= right) ”
  &&  “ (HeightIndexRangeDescendingNLogN work_h_2 left (left + ((right - left ) ÷ 2 ) ) ) ”
  &&  “ (HeightIndexRangeDescendingNLogN work_h_2 (left + ((right - left ) ÷ 2 ) ) right ) ”
).

Definition sortHeightIndexRangeNLogN_partial_solve_wit_3_pure_split_goal_1 :=
forall (work0_h: (@list Z)) (work0_i: (@list Z)) (buffer0_h: (@list Z)) (buffer0_i: (@list Z)) (workHeight: Z) (workIndex: Z) (bufferHeight: Z) (bufferIndex: Z) (count: Z) (left: Z) (right: Z) (work_h: (@list Z)) (work_i: (@list Z)) (work_h_2: (@list Z)) (work_i_2: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z))  (PreH1 : (right <= INT_MAX)) (PreH2 : (left <= INT_MAX)) (PreH3 : (count <= INT_MAX)) (PreH4 : ((left + ((right - left ) ÷ 2 ) ) <= INT_MAX)) (PreH5 : (right >= INT_MIN)) (PreH6 : (left >= INT_MIN)) (PreH7 : (count >= INT_MIN)) (PreH8 : ((left + ((right - left ) ÷ 2 ) ) >= INT_MIN)) (PreH9 : (HeightIndexRangeSortResultNLogN work_h work_i work_h_2 work_i_2 (left + ((right - left ) ÷ 2 ) ) right )) (PreH10 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_h work_i left (left + ((right - left ) ÷ 2 ) ) )) (PreH11 : ((right - left ) > 1)) (PreH12 : (((@Zlength Z) (work0_h)) = count)) (PreH13 : (((@Zlength Z) (work0_i)) = count)) (PreH14 : (((@Zlength Z) (buffer0_h)) = count)) (PreH15 : (((@Zlength Z) (buffer0_i)) = count)) (PreH16 : (0 <= left)) (PreH17 : (left <= right)) (PreH18 : (right <= count)) (PreH19 : (count <= 100000)),
  (IntArray.full workHeight count work_h_2 )
  **  (IntArray.full workIndex count work_i_2 )
  **  (IntArray.full bufferHeight count buffer_h )
  **  (IntArray.full bufferIndex count buffer_i )
  **  ((( &( "middle" ) )) # Int  |-> (left + ((right - left ) ÷ 2 ) ))
  **  ((( &( "workHeight" ) )) # Ptr  |-> workHeight)
  **  ((( &( "workIndex" ) )) # Ptr  |-> workIndex)
  **  ((( &( "bufferHeight" ) )) # Ptr  |-> bufferHeight)
  **  ((( &( "bufferIndex" ) )) # Ptr  |-> bufferIndex)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ (((@Zlength Z) (work_h_2)) = count) ”
.

Definition sortHeightIndexRangeNLogN_partial_solve_wit_3_pure_split_goal_2 :=
forall (work0_h: (@list Z)) (work0_i: (@list Z)) (buffer0_h: (@list Z)) (buffer0_i: (@list Z)) (workHeight: Z) (workIndex: Z) (bufferHeight: Z) (bufferIndex: Z) (count: Z) (left: Z) (right: Z) (work_h: (@list Z)) (work_i: (@list Z)) (work_h_2: (@list Z)) (work_i_2: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z))  (PreH1 : (right <= INT_MAX)) (PreH2 : (left <= INT_MAX)) (PreH3 : (count <= INT_MAX)) (PreH4 : ((left + ((right - left ) ÷ 2 ) ) <= INT_MAX)) (PreH5 : (right >= INT_MIN)) (PreH6 : (left >= INT_MIN)) (PreH7 : (count >= INT_MIN)) (PreH8 : ((left + ((right - left ) ÷ 2 ) ) >= INT_MIN)) (PreH9 : (HeightIndexRangeSortResultNLogN work_h work_i work_h_2 work_i_2 (left + ((right - left ) ÷ 2 ) ) right )) (PreH10 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_h work_i left (left + ((right - left ) ÷ 2 ) ) )) (PreH11 : ((right - left ) > 1)) (PreH12 : (((@Zlength Z) (work0_h)) = count)) (PreH13 : (((@Zlength Z) (work0_i)) = count)) (PreH14 : (((@Zlength Z) (buffer0_h)) = count)) (PreH15 : (((@Zlength Z) (buffer0_i)) = count)) (PreH16 : (0 <= left)) (PreH17 : (left <= right)) (PreH18 : (right <= count)) (PreH19 : (count <= 100000)),
  (IntArray.full workHeight count work_h_2 )
  **  (IntArray.full workIndex count work_i_2 )
  **  (IntArray.full bufferHeight count buffer_h )
  **  (IntArray.full bufferIndex count buffer_i )
  **  ((( &( "middle" ) )) # Int  |-> (left + ((right - left ) ÷ 2 ) ))
  **  ((( &( "workHeight" ) )) # Ptr  |-> workHeight)
  **  ((( &( "workIndex" ) )) # Ptr  |-> workIndex)
  **  ((( &( "bufferHeight" ) )) # Ptr  |-> bufferHeight)
  **  ((( &( "bufferIndex" ) )) # Ptr  |-> bufferIndex)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ (((@Zlength Z) (work_i_2)) = count) ”
.

Definition sortHeightIndexRangeNLogN_partial_solve_wit_3_pure_split_goal_3 :=
forall (work0_h: (@list Z)) (work0_i: (@list Z)) (buffer0_h: (@list Z)) (buffer0_i: (@list Z)) (workHeight: Z) (workIndex: Z) (bufferHeight: Z) (bufferIndex: Z) (count: Z) (left: Z) (right: Z) (work_h: (@list Z)) (work_i: (@list Z)) (work_h_2: (@list Z)) (work_i_2: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z))  (PreH1 : (right <= INT_MAX)) (PreH2 : (left <= INT_MAX)) (PreH3 : (count <= INT_MAX)) (PreH4 : ((left + ((right - left ) ÷ 2 ) ) <= INT_MAX)) (PreH5 : (right >= INT_MIN)) (PreH6 : (left >= INT_MIN)) (PreH7 : (count >= INT_MIN)) (PreH8 : ((left + ((right - left ) ÷ 2 ) ) >= INT_MIN)) (PreH9 : (HeightIndexRangeSortResultNLogN work_h work_i work_h_2 work_i_2 (left + ((right - left ) ÷ 2 ) ) right )) (PreH10 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_h work_i left (left + ((right - left ) ÷ 2 ) ) )) (PreH11 : ((right - left ) > 1)) (PreH12 : (((@Zlength Z) (work0_h)) = count)) (PreH13 : (((@Zlength Z) (work0_i)) = count)) (PreH14 : (((@Zlength Z) (buffer0_h)) = count)) (PreH15 : (((@Zlength Z) (buffer0_i)) = count)) (PreH16 : (0 <= left)) (PreH17 : (left <= right)) (PreH18 : (right <= count)) (PreH19 : (count <= 100000)),
  (IntArray.full workHeight count work_h_2 )
  **  (IntArray.full workIndex count work_i_2 )
  **  (IntArray.full bufferHeight count buffer_h )
  **  (IntArray.full bufferIndex count buffer_i )
  **  ((( &( "middle" ) )) # Int  |-> (left + ((right - left ) ÷ 2 ) ))
  **  ((( &( "workHeight" ) )) # Ptr  |-> workHeight)
  **  ((( &( "workIndex" ) )) # Ptr  |-> workIndex)
  **  ((( &( "bufferHeight" ) )) # Ptr  |-> bufferHeight)
  **  ((( &( "bufferIndex" ) )) # Ptr  |-> bufferIndex)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ (((@Zlength Z) (buffer_h)) = count) ”
.

Definition sortHeightIndexRangeNLogN_partial_solve_wit_3_pure_split_goal_4 :=
forall (work0_h: (@list Z)) (work0_i: (@list Z)) (buffer0_h: (@list Z)) (buffer0_i: (@list Z)) (workHeight: Z) (workIndex: Z) (bufferHeight: Z) (bufferIndex: Z) (count: Z) (left: Z) (right: Z) (work_h: (@list Z)) (work_i: (@list Z)) (work_h_2: (@list Z)) (work_i_2: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z))  (PreH1 : (right <= INT_MAX)) (PreH2 : (left <= INT_MAX)) (PreH3 : (count <= INT_MAX)) (PreH4 : ((left + ((right - left ) ÷ 2 ) ) <= INT_MAX)) (PreH5 : (right >= INT_MIN)) (PreH6 : (left >= INT_MIN)) (PreH7 : (count >= INT_MIN)) (PreH8 : ((left + ((right - left ) ÷ 2 ) ) >= INT_MIN)) (PreH9 : (HeightIndexRangeSortResultNLogN work_h work_i work_h_2 work_i_2 (left + ((right - left ) ÷ 2 ) ) right )) (PreH10 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_h work_i left (left + ((right - left ) ÷ 2 ) ) )) (PreH11 : ((right - left ) > 1)) (PreH12 : (((@Zlength Z) (work0_h)) = count)) (PreH13 : (((@Zlength Z) (work0_i)) = count)) (PreH14 : (((@Zlength Z) (buffer0_h)) = count)) (PreH15 : (((@Zlength Z) (buffer0_i)) = count)) (PreH16 : (0 <= left)) (PreH17 : (left <= right)) (PreH18 : (right <= count)) (PreH19 : (count <= 100000)),
  (IntArray.full workHeight count work_h_2 )
  **  (IntArray.full workIndex count work_i_2 )
  **  (IntArray.full bufferHeight count buffer_h )
  **  (IntArray.full bufferIndex count buffer_i )
  **  ((( &( "middle" ) )) # Int  |-> (left + ((right - left ) ÷ 2 ) ))
  **  ((( &( "workHeight" ) )) # Ptr  |-> workHeight)
  **  ((( &( "workIndex" ) )) # Ptr  |-> workIndex)
  **  ((( &( "bufferHeight" ) )) # Ptr  |-> bufferHeight)
  **  ((( &( "bufferIndex" ) )) # Ptr  |-> bufferIndex)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ (((@Zlength Z) (buffer_i)) = count) ”
.

Definition sortHeightIndexRangeNLogN_partial_solve_wit_3_pure_split_goal_5 :=
forall (work0_h: (@list Z)) (work0_i: (@list Z)) (buffer0_h: (@list Z)) (buffer0_i: (@list Z)) (workHeight: Z) (workIndex: Z) (bufferHeight: Z) (bufferIndex: Z) (count: Z) (left: Z) (right: Z) (work_h: (@list Z)) (work_i: (@list Z)) (work_h_2: (@list Z)) (work_i_2: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z))  (PreH1 : (right <= INT_MAX)) (PreH2 : (left <= INT_MAX)) (PreH3 : (count <= INT_MAX)) (PreH4 : ((left + ((right - left ) ÷ 2 ) ) <= INT_MAX)) (PreH5 : (right >= INT_MIN)) (PreH6 : (left >= INT_MIN)) (PreH7 : (count >= INT_MIN)) (PreH8 : ((left + ((right - left ) ÷ 2 ) ) >= INT_MIN)) (PreH9 : (HeightIndexRangeSortResultNLogN work_h work_i work_h_2 work_i_2 (left + ((right - left ) ÷ 2 ) ) right )) (PreH10 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_h work_i left (left + ((right - left ) ÷ 2 ) ) )) (PreH11 : ((right - left ) > 1)) (PreH12 : (((@Zlength Z) (work0_h)) = count)) (PreH13 : (((@Zlength Z) (work0_i)) = count)) (PreH14 : (((@Zlength Z) (buffer0_h)) = count)) (PreH15 : (((@Zlength Z) (buffer0_i)) = count)) (PreH16 : (0 <= left)) (PreH17 : (left <= right)) (PreH18 : (right <= count)) (PreH19 : (count <= 100000)),
  (IntArray.full workHeight count work_h_2 )
  **  (IntArray.full workIndex count work_i_2 )
  **  (IntArray.full bufferHeight count buffer_h )
  **  (IntArray.full bufferIndex count buffer_i )
  **  ((( &( "middle" ) )) # Int  |-> (left + ((right - left ) ÷ 2 ) ))
  **  ((( &( "workHeight" ) )) # Ptr  |-> workHeight)
  **  ((( &( "workIndex" ) )) # Ptr  |-> workIndex)
  **  ((( &( "bufferHeight" ) )) # Ptr  |-> bufferHeight)
  **  ((( &( "bufferIndex" ) )) # Ptr  |-> bufferIndex)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ (left <= (left + ((right - left ) ÷ 2 ) )) ”
.

Definition sortHeightIndexRangeNLogN_partial_solve_wit_3_pure_split_goal_6 :=
forall (work0_h: (@list Z)) (work0_i: (@list Z)) (buffer0_h: (@list Z)) (buffer0_i: (@list Z)) (workHeight: Z) (workIndex: Z) (bufferHeight: Z) (bufferIndex: Z) (count: Z) (left: Z) (right: Z) (work_h: (@list Z)) (work_i: (@list Z)) (work_h_2: (@list Z)) (work_i_2: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z))  (PreH1 : (right <= INT_MAX)) (PreH2 : (left <= INT_MAX)) (PreH3 : (count <= INT_MAX)) (PreH4 : ((left + ((right - left ) ÷ 2 ) ) <= INT_MAX)) (PreH5 : (right >= INT_MIN)) (PreH6 : (left >= INT_MIN)) (PreH7 : (count >= INT_MIN)) (PreH8 : ((left + ((right - left ) ÷ 2 ) ) >= INT_MIN)) (PreH9 : (HeightIndexRangeSortResultNLogN work_h work_i work_h_2 work_i_2 (left + ((right - left ) ÷ 2 ) ) right )) (PreH10 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_h work_i left (left + ((right - left ) ÷ 2 ) ) )) (PreH11 : ((right - left ) > 1)) (PreH12 : (((@Zlength Z) (work0_h)) = count)) (PreH13 : (((@Zlength Z) (work0_i)) = count)) (PreH14 : (((@Zlength Z) (buffer0_h)) = count)) (PreH15 : (((@Zlength Z) (buffer0_i)) = count)) (PreH16 : (0 <= left)) (PreH17 : (left <= right)) (PreH18 : (right <= count)) (PreH19 : (count <= 100000)),
  (IntArray.full workHeight count work_h_2 )
  **  (IntArray.full workIndex count work_i_2 )
  **  (IntArray.full bufferHeight count buffer_h )
  **  (IntArray.full bufferIndex count buffer_i )
  **  ((( &( "middle" ) )) # Int  |-> (left + ((right - left ) ÷ 2 ) ))
  **  ((( &( "workHeight" ) )) # Ptr  |-> workHeight)
  **  ((( &( "workIndex" ) )) # Ptr  |-> workIndex)
  **  ((( &( "bufferHeight" ) )) # Ptr  |-> bufferHeight)
  **  ((( &( "bufferIndex" ) )) # Ptr  |-> bufferIndex)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ ((left + ((right - left ) ÷ 2 ) ) <= right) ”
.

Definition sortHeightIndexRangeNLogN_partial_solve_wit_3_pure_split_goal_7 :=
forall (work0_h: (@list Z)) (work0_i: (@list Z)) (buffer0_h: (@list Z)) (buffer0_i: (@list Z)) (workHeight: Z) (workIndex: Z) (bufferHeight: Z) (bufferIndex: Z) (count: Z) (left: Z) (right: Z) (work_h: (@list Z)) (work_i: (@list Z)) (work_h_2: (@list Z)) (work_i_2: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z))  (PreH1 : (right <= INT_MAX)) (PreH2 : (left <= INT_MAX)) (PreH3 : (count <= INT_MAX)) (PreH4 : ((left + ((right - left ) ÷ 2 ) ) <= INT_MAX)) (PreH5 : (right >= INT_MIN)) (PreH6 : (left >= INT_MIN)) (PreH7 : (count >= INT_MIN)) (PreH8 : ((left + ((right - left ) ÷ 2 ) ) >= INT_MIN)) (PreH9 : (HeightIndexRangeSortResultNLogN work_h work_i work_h_2 work_i_2 (left + ((right - left ) ÷ 2 ) ) right )) (PreH10 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_h work_i left (left + ((right - left ) ÷ 2 ) ) )) (PreH11 : ((right - left ) > 1)) (PreH12 : (((@Zlength Z) (work0_h)) = count)) (PreH13 : (((@Zlength Z) (work0_i)) = count)) (PreH14 : (((@Zlength Z) (buffer0_h)) = count)) (PreH15 : (((@Zlength Z) (buffer0_i)) = count)) (PreH16 : (0 <= left)) (PreH17 : (left <= right)) (PreH18 : (right <= count)) (PreH19 : (count <= 100000)),
  (IntArray.full workHeight count work_h_2 )
  **  (IntArray.full workIndex count work_i_2 )
  **  (IntArray.full bufferHeight count buffer_h )
  **  (IntArray.full bufferIndex count buffer_i )
  **  ((( &( "middle" ) )) # Int  |-> (left + ((right - left ) ÷ 2 ) ))
  **  ((( &( "workHeight" ) )) # Ptr  |-> workHeight)
  **  ((( &( "workIndex" ) )) # Ptr  |-> workIndex)
  **  ((( &( "bufferHeight" ) )) # Ptr  |-> bufferHeight)
  **  ((( &( "bufferIndex" ) )) # Ptr  |-> bufferIndex)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ (HeightIndexRangeDescendingNLogN work_h_2 left (left + ((right - left ) ÷ 2 ) ) ) ”
.

Definition sortHeightIndexRangeNLogN_partial_solve_wit_3_pure_split_goal_8 :=
forall (work0_h: (@list Z)) (work0_i: (@list Z)) (buffer0_h: (@list Z)) (buffer0_i: (@list Z)) (workHeight: Z) (workIndex: Z) (bufferHeight: Z) (bufferIndex: Z) (count: Z) (left: Z) (right: Z) (work_h: (@list Z)) (work_i: (@list Z)) (work_h_2: (@list Z)) (work_i_2: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z))  (PreH1 : (right <= INT_MAX)) (PreH2 : (left <= INT_MAX)) (PreH3 : (count <= INT_MAX)) (PreH4 : ((left + ((right - left ) ÷ 2 ) ) <= INT_MAX)) (PreH5 : (right >= INT_MIN)) (PreH6 : (left >= INT_MIN)) (PreH7 : (count >= INT_MIN)) (PreH8 : ((left + ((right - left ) ÷ 2 ) ) >= INT_MIN)) (PreH9 : (HeightIndexRangeSortResultNLogN work_h work_i work_h_2 work_i_2 (left + ((right - left ) ÷ 2 ) ) right )) (PreH10 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_h work_i left (left + ((right - left ) ÷ 2 ) ) )) (PreH11 : ((right - left ) > 1)) (PreH12 : (((@Zlength Z) (work0_h)) = count)) (PreH13 : (((@Zlength Z) (work0_i)) = count)) (PreH14 : (((@Zlength Z) (buffer0_h)) = count)) (PreH15 : (((@Zlength Z) (buffer0_i)) = count)) (PreH16 : (0 <= left)) (PreH17 : (left <= right)) (PreH18 : (right <= count)) (PreH19 : (count <= 100000)),
  (IntArray.full workHeight count work_h_2 )
  **  (IntArray.full workIndex count work_i_2 )
  **  (IntArray.full bufferHeight count buffer_h )
  **  (IntArray.full bufferIndex count buffer_i )
  **  ((( &( "middle" ) )) # Int  |-> (left + ((right - left ) ÷ 2 ) ))
  **  ((( &( "workHeight" ) )) # Ptr  |-> workHeight)
  **  ((( &( "workIndex" ) )) # Ptr  |-> workIndex)
  **  ((( &( "bufferHeight" ) )) # Ptr  |-> bufferHeight)
  **  ((( &( "bufferIndex" ) )) # Ptr  |-> bufferIndex)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ (HeightIndexRangeDescendingNLogN work_h_2 (left + ((right - left ) ÷ 2 ) ) right ) ”
.

Definition sortHeightIndexRangeNLogN_partial_solve_wit_3_aux :=
forall (work0_h: (@list Z)) (work0_i: (@list Z)) (buffer0_h: (@list Z)) (buffer0_i: (@list Z)) (workHeight: Z) (workIndex: Z) (bufferHeight: Z) (bufferIndex: Z) (count: Z) (left: Z) (right: Z) (work_h: (@list Z)) (work_i: (@list Z)) (work_h_2: (@list Z)) (work_i_2: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z))  (PreH1 : (HeightIndexRangeSortResultNLogN work_h work_i work_h_2 work_i_2 (left + ((right - left ) ÷ 2 ) ) right )) (PreH2 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_h work_i left (left + ((right - left ) ÷ 2 ) ) )) (PreH3 : ((right - left ) > 1)) (PreH4 : (((@Zlength Z) (work0_h)) = count)) (PreH5 : (((@Zlength Z) (work0_i)) = count)) (PreH6 : (((@Zlength Z) (buffer0_h)) = count)) (PreH7 : (((@Zlength Z) (buffer0_i)) = count)) (PreH8 : (0 <= left)) (PreH9 : (left <= right)) (PreH10 : (right <= count)) (PreH11 : (count <= 100000)),
  (IntArray.full workHeight count work_h_2 )
  **  (IntArray.full workIndex count work_i_2 )
  **  (IntArray.full bufferHeight count buffer_h )
  **  (IntArray.full bufferIndex count buffer_i )
|--
  “ (((@Zlength Z) (work_h_2)) = count) ”
  &&  “ (((@Zlength Z) (work_i_2)) = count) ”
  &&  “ (((@Zlength Z) (buffer_h)) = count) ”
  &&  “ (((@Zlength Z) (buffer_i)) = count) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= (left + ((right - left ) ÷ 2 ) )) ”
  &&  “ ((left + ((right - left ) ÷ 2 ) ) <= right) ”
  &&  “ (right <= count) ”
  &&  “ (HeightIndexRangeDescendingNLogN work_h_2 left (left + ((right - left ) ÷ 2 ) ) ) ”
  &&  “ (HeightIndexRangeDescendingNLogN work_h_2 (left + ((right - left ) ÷ 2 ) ) right ) ”
  &&  “ (HeightIndexRangeSortResultNLogN work_h work_i work_h_2 work_i_2 (left + ((right - left ) ÷ 2 ) ) right ) ”
  &&  “ (HeightIndexRangeSortResultNLogN work0_h work0_i work_h work_i left (left + ((right - left ) ÷ 2 ) ) ) ”
  &&  “ ((right - left ) > 1) ”
  &&  “ (((@Zlength Z) (work0_h)) = count) ”
  &&  “ (((@Zlength Z) (work0_i)) = count) ”
  &&  “ (((@Zlength Z) (buffer0_h)) = count) ”
  &&  “ (((@Zlength Z) (buffer0_i)) = count) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= right) ”
  &&  “ (right <= count) ”
  &&  “ (count <= 100000) ”
  &&  (IntArray.full workHeight count work_h_2 )
  **  (IntArray.full workIndex count work_i_2 )
  **  (IntArray.full bufferHeight count buffer_h )
  **  (IntArray.full bufferIndex count buffer_i )
.

Definition sortHeightIndexRangeNLogN_partial_solve_wit_3 := sortHeightIndexRangeNLogN_partial_solve_wit_3_pure -> sortHeightIndexRangeNLogN_partial_solve_wit_3_aux.

Definition sortHeightIndexRangeNLogN_partial_solve_wit_4 :=
forall (work0_h: (@list Z)) (work0_i: (@list Z)) (workHeight: Z) (workIndex: Z) (bufferHeight: Z) (bufferIndex: Z) (count: Z) (left: Z) (right: Z) (work_mid_h: (@list Z)) (work_mid_i: (@list Z)) (work_h: (@list Z)) (work_i: (@list Z)) (buffer0_h: (@list Z)) (buffer0_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (work_h1: (@list Z)) (work_i1: (@list Z)) (middle: Z) (k: Z)  (PreH1 : (k < right)) (PreH2 : (count <= 100000)) (PreH3 : (left < middle)) (PreH4 : (middle < right)) (PreH5 : (((@Zlength Z) (work_mid_h)) = count)) (PreH6 : (((@Zlength Z) (work_mid_i)) = count)) (PreH7 : (((@Zlength Z) (work_h)) = count)) (PreH8 : (((@Zlength Z) (work_i)) = count)) (PreH9 : (((@Zlength Z) (work_h1)) = count)) (PreH10 : (((@Zlength Z) (work_i1)) = count)) (PreH11 : (((@Zlength Z) (buffer_h)) = count)) (PreH12 : (((@Zlength Z) (buffer_i)) = count)) (PreH13 : (0 <= left)) (PreH14 : (left <= k)) (PreH15 : (k <= right)) (PreH16 : (right <= count)) (PreH17 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_mid_h work_mid_i left middle )) (PreH18 : (HeightIndexRangeSortResultNLogN work_mid_h work_mid_i work_h work_i middle right )) (PreH19 : (HeightIndexRangeMergeResultNLogN work_h work_i buffer0_h buffer0_i buffer_h buffer_i left middle right )) (PreH20 : (CopyHeightIndexPrefixNLogN buffer_h buffer_i work_h work_i work_h1 work_i1 left right k )),
  (IntArray.full workHeight count work_h1 )
  **  (IntArray.full workIndex count work_i1 )
  **  (IntArray.full bufferHeight count buffer_h )
  **  (IntArray.full bufferIndex count buffer_i )
|--
  “ (k < right) ”
  &&  “ (count <= 100000) ”
  &&  “ (left < middle) ”
  &&  “ (middle < right) ”
  &&  “ (((@Zlength Z) (work_mid_h)) = count) ”
  &&  “ (((@Zlength Z) (work_mid_i)) = count) ”
  &&  “ (((@Zlength Z) (work_h)) = count) ”
  &&  “ (((@Zlength Z) (work_i)) = count) ”
  &&  “ (((@Zlength Z) (work_h1)) = count) ”
  &&  “ (((@Zlength Z) (work_i1)) = count) ”
  &&  “ (((@Zlength Z) (buffer_h)) = count) ”
  &&  “ (((@Zlength Z) (buffer_i)) = count) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= k) ”
  &&  “ (k <= right) ”
  &&  “ (right <= count) ”
  &&  “ (HeightIndexRangeSortResultNLogN work0_h work0_i work_mid_h work_mid_i left middle ) ”
  &&  “ (HeightIndexRangeSortResultNLogN work_mid_h work_mid_i work_h work_i middle right ) ”
  &&  “ (HeightIndexRangeMergeResultNLogN work_h work_i buffer0_h buffer0_i buffer_h buffer_i left middle right ) ”
  &&  “ (CopyHeightIndexPrefixNLogN buffer_h buffer_i work_h work_i work_h1 work_i1 left right k ) ”
  &&  (((bufferHeight + (k * sizeof(INT)))) # Int  |-> (Znth k buffer_h 0))
  **  (IntArray.missing_i bufferHeight k 0 count buffer_h )
  **  (IntArray.full workHeight count work_h1 )
  **  (IntArray.full workIndex count work_i1 )
  **  (IntArray.full bufferIndex count buffer_i )
.

Definition sortHeightIndexRangeNLogN_partial_solve_wit_5 :=
forall (work0_h: (@list Z)) (work0_i: (@list Z)) (workHeight: Z) (workIndex: Z) (bufferHeight: Z) (bufferIndex: Z) (count: Z) (left: Z) (right: Z) (work_mid_h: (@list Z)) (work_mid_i: (@list Z)) (work_h: (@list Z)) (work_i: (@list Z)) (buffer0_h: (@list Z)) (buffer0_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (work_h1: (@list Z)) (work_i1: (@list Z)) (middle: Z) (k: Z)  (PreH1 : (k < right)) (PreH2 : (count <= 100000)) (PreH3 : (left < middle)) (PreH4 : (middle < right)) (PreH5 : (((@Zlength Z) (work_mid_h)) = count)) (PreH6 : (((@Zlength Z) (work_mid_i)) = count)) (PreH7 : (((@Zlength Z) (work_h)) = count)) (PreH8 : (((@Zlength Z) (work_i)) = count)) (PreH9 : (((@Zlength Z) (work_h1)) = count)) (PreH10 : (((@Zlength Z) (work_i1)) = count)) (PreH11 : (((@Zlength Z) (buffer_h)) = count)) (PreH12 : (((@Zlength Z) (buffer_i)) = count)) (PreH13 : (0 <= left)) (PreH14 : (left <= k)) (PreH15 : (k <= right)) (PreH16 : (right <= count)) (PreH17 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_mid_h work_mid_i left middle )) (PreH18 : (HeightIndexRangeSortResultNLogN work_mid_h work_mid_i work_h work_i middle right )) (PreH19 : (HeightIndexRangeMergeResultNLogN work_h work_i buffer0_h buffer0_i buffer_h buffer_i left middle right )) (PreH20 : (CopyHeightIndexPrefixNLogN buffer_h buffer_i work_h work_i work_h1 work_i1 left right k )),
  (IntArray.full bufferHeight count buffer_h )
  **  (IntArray.full workHeight count work_h1 )
  **  (IntArray.full workIndex count work_i1 )
  **  (IntArray.full bufferIndex count buffer_i )
|--
  “ (k < right) ”
  &&  “ (count <= 100000) ”
  &&  “ (left < middle) ”
  &&  “ (middle < right) ”
  &&  “ (((@Zlength Z) (work_mid_h)) = count) ”
  &&  “ (((@Zlength Z) (work_mid_i)) = count) ”
  &&  “ (((@Zlength Z) (work_h)) = count) ”
  &&  “ (((@Zlength Z) (work_i)) = count) ”
  &&  “ (((@Zlength Z) (work_h1)) = count) ”
  &&  “ (((@Zlength Z) (work_i1)) = count) ”
  &&  “ (((@Zlength Z) (buffer_h)) = count) ”
  &&  “ (((@Zlength Z) (buffer_i)) = count) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= k) ”
  &&  “ (k <= right) ”
  &&  “ (right <= count) ”
  &&  “ (HeightIndexRangeSortResultNLogN work0_h work0_i work_mid_h work_mid_i left middle ) ”
  &&  “ (HeightIndexRangeSortResultNLogN work_mid_h work_mid_i work_h work_i middle right ) ”
  &&  “ (HeightIndexRangeMergeResultNLogN work_h work_i buffer0_h buffer0_i buffer_h buffer_i left middle right ) ”
  &&  “ (CopyHeightIndexPrefixNLogN buffer_h buffer_i work_h work_i work_h1 work_i1 left right k ) ”
  &&  (((workHeight + (k * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i workHeight k 0 count work_h1 )
  **  (IntArray.full bufferHeight count buffer_h )
  **  (IntArray.full workIndex count work_i1 )
  **  (IntArray.full bufferIndex count buffer_i )
.

Definition sortHeightIndexRangeNLogN_partial_solve_wit_6 :=
forall (work0_h: (@list Z)) (work0_i: (@list Z)) (workHeight: Z) (workIndex: Z) (bufferHeight: Z) (bufferIndex: Z) (count: Z) (left: Z) (right: Z) (work_mid_h: (@list Z)) (work_mid_i: (@list Z)) (work_h: (@list Z)) (work_i: (@list Z)) (buffer0_h: (@list Z)) (buffer0_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (work_h1: (@list Z)) (work_i1: (@list Z)) (middle: Z) (k: Z)  (PreH1 : (k < right)) (PreH2 : (count <= 100000)) (PreH3 : (left < middle)) (PreH4 : (middle < right)) (PreH5 : (((@Zlength Z) (work_mid_h)) = count)) (PreH6 : (((@Zlength Z) (work_mid_i)) = count)) (PreH7 : (((@Zlength Z) (work_h)) = count)) (PreH8 : (((@Zlength Z) (work_i)) = count)) (PreH9 : (((@Zlength Z) (work_h1)) = count)) (PreH10 : (((@Zlength Z) (work_i1)) = count)) (PreH11 : (((@Zlength Z) (buffer_h)) = count)) (PreH12 : (((@Zlength Z) (buffer_i)) = count)) (PreH13 : (0 <= left)) (PreH14 : (left <= k)) (PreH15 : (k <= right)) (PreH16 : (right <= count)) (PreH17 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_mid_h work_mid_i left middle )) (PreH18 : (HeightIndexRangeSortResultNLogN work_mid_h work_mid_i work_h work_i middle right )) (PreH19 : (HeightIndexRangeMergeResultNLogN work_h work_i buffer0_h buffer0_i buffer_h buffer_i left middle right )) (PreH20 : (CopyHeightIndexPrefixNLogN buffer_h buffer_i work_h work_i work_h1 work_i1 left right k )),
  (IntArray.full workHeight count ((@replace_Znth Z) (k) ((Znth k buffer_h 0)) (work_h1)) )
  **  (IntArray.full bufferHeight count buffer_h )
  **  (IntArray.full workIndex count work_i1 )
  **  (IntArray.full bufferIndex count buffer_i )
|--
  “ (k < right) ”
  &&  “ (count <= 100000) ”
  &&  “ (left < middle) ”
  &&  “ (middle < right) ”
  &&  “ (((@Zlength Z) (work_mid_h)) = count) ”
  &&  “ (((@Zlength Z) (work_mid_i)) = count) ”
  &&  “ (((@Zlength Z) (work_h)) = count) ”
  &&  “ (((@Zlength Z) (work_i)) = count) ”
  &&  “ (((@Zlength Z) (work_h1)) = count) ”
  &&  “ (((@Zlength Z) (work_i1)) = count) ”
  &&  “ (((@Zlength Z) (buffer_h)) = count) ”
  &&  “ (((@Zlength Z) (buffer_i)) = count) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= k) ”
  &&  “ (k <= right) ”
  &&  “ (right <= count) ”
  &&  “ (HeightIndexRangeSortResultNLogN work0_h work0_i work_mid_h work_mid_i left middle ) ”
  &&  “ (HeightIndexRangeSortResultNLogN work_mid_h work_mid_i work_h work_i middle right ) ”
  &&  “ (HeightIndexRangeMergeResultNLogN work_h work_i buffer0_h buffer0_i buffer_h buffer_i left middle right ) ”
  &&  “ (CopyHeightIndexPrefixNLogN buffer_h buffer_i work_h work_i work_h1 work_i1 left right k ) ”
  &&  (((bufferIndex + (k * sizeof(INT)))) # Int  |-> (Znth k buffer_i 0))
  **  (IntArray.missing_i bufferIndex k 0 count buffer_i )
  **  (IntArray.full workHeight count ((@replace_Znth Z) (k) ((Znth k buffer_h 0)) (work_h1)) )
  **  (IntArray.full bufferHeight count buffer_h )
  **  (IntArray.full workIndex count work_i1 )
.

Definition sortHeightIndexRangeNLogN_partial_solve_wit_7 :=
forall (work0_h: (@list Z)) (work0_i: (@list Z)) (workHeight: Z) (workIndex: Z) (bufferHeight: Z) (bufferIndex: Z) (count: Z) (left: Z) (right: Z) (work_mid_h: (@list Z)) (work_mid_i: (@list Z)) (work_h: (@list Z)) (work_i: (@list Z)) (buffer0_h: (@list Z)) (buffer0_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (work_h1: (@list Z)) (work_i1: (@list Z)) (middle: Z) (k: Z)  (PreH1 : (k < right)) (PreH2 : (count <= 100000)) (PreH3 : (left < middle)) (PreH4 : (middle < right)) (PreH5 : (((@Zlength Z) (work_mid_h)) = count)) (PreH6 : (((@Zlength Z) (work_mid_i)) = count)) (PreH7 : (((@Zlength Z) (work_h)) = count)) (PreH8 : (((@Zlength Z) (work_i)) = count)) (PreH9 : (((@Zlength Z) (work_h1)) = count)) (PreH10 : (((@Zlength Z) (work_i1)) = count)) (PreH11 : (((@Zlength Z) (buffer_h)) = count)) (PreH12 : (((@Zlength Z) (buffer_i)) = count)) (PreH13 : (0 <= left)) (PreH14 : (left <= k)) (PreH15 : (k <= right)) (PreH16 : (right <= count)) (PreH17 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_mid_h work_mid_i left middle )) (PreH18 : (HeightIndexRangeSortResultNLogN work_mid_h work_mid_i work_h work_i middle right )) (PreH19 : (HeightIndexRangeMergeResultNLogN work_h work_i buffer0_h buffer0_i buffer_h buffer_i left middle right )) (PreH20 : (CopyHeightIndexPrefixNLogN buffer_h buffer_i work_h work_i work_h1 work_i1 left right k )),
  (IntArray.full bufferIndex count buffer_i )
  **  (IntArray.full workHeight count ((@replace_Znth Z) (k) ((Znth k buffer_h 0)) (work_h1)) )
  **  (IntArray.full bufferHeight count buffer_h )
  **  (IntArray.full workIndex count work_i1 )
|--
  “ (k < right) ”
  &&  “ (count <= 100000) ”
  &&  “ (left < middle) ”
  &&  “ (middle < right) ”
  &&  “ (((@Zlength Z) (work_mid_h)) = count) ”
  &&  “ (((@Zlength Z) (work_mid_i)) = count) ”
  &&  “ (((@Zlength Z) (work_h)) = count) ”
  &&  “ (((@Zlength Z) (work_i)) = count) ”
  &&  “ (((@Zlength Z) (work_h1)) = count) ”
  &&  “ (((@Zlength Z) (work_i1)) = count) ”
  &&  “ (((@Zlength Z) (buffer_h)) = count) ”
  &&  “ (((@Zlength Z) (buffer_i)) = count) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= k) ”
  &&  “ (k <= right) ”
  &&  “ (right <= count) ”
  &&  “ (HeightIndexRangeSortResultNLogN work0_h work0_i work_mid_h work_mid_i left middle ) ”
  &&  “ (HeightIndexRangeSortResultNLogN work_mid_h work_mid_i work_h work_i middle right ) ”
  &&  “ (HeightIndexRangeMergeResultNLogN work_h work_i buffer0_h buffer0_i buffer_h buffer_i left middle right ) ”
  &&  “ (CopyHeightIndexPrefixNLogN buffer_h buffer_i work_h work_i work_h1 work_i1 left right k ) ”
  &&  (((workIndex + (k * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i workIndex k 0 count work_i1 )
  **  (IntArray.full bufferIndex count buffer_i )
  **  (IntArray.full workHeight count ((@replace_Znth Z) (k) ((Znth k buffer_h 0)) (work_h1)) )
  **  (IntArray.full bufferHeight count buffer_h )
.

(*----- Function maxAreaNLogN -----*)

Definition maxAreaNLogN_safety_wit_1 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z)  (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Z) (l)) = heightSize)) (PreH4 : ((@Forall Z) (Z.le (0)) l )) (PreH5 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "k" ) )) # Int  |->_)
  **  (IntArray.undef_full ( &( "bufferIndex" ) ) 100000 )
  **  (IntArray.undef_full ( &( "bufferHeight" ) ) 100000 )
  **  (IntArray.undef_full ( &( "workIndex" ) ) 100000 )
  **  (IntArray.undef_full ( &( "workHeight" ) ) 100000 )
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  (IntArray.full height heightSize l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maxAreaNLogN_safety_wit_2 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (work_h: (@list Z)) (work_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z)  (PreH1 : (k < heightSize)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = heightSize)) (PreH5 : (0 <= k)) (PreH6 : (k <= heightSize)) (PreH7 : (((@Zlength Z) (work_h)) = k)) (PreH8 : (((@Zlength Z) (work_i)) = k)) (PreH9 : (((@Zlength Z) (buffer_h)) = k)) (PreH10 : (((@Zlength Z) (buffer_i)) = k)) (PreH11 : (WorkspacePrefixNLogN l work_h work_i k )) (PreH12 : (WorkspacePrefixNLogN l buffer_h buffer_i k )) (PreH13 : ((@Forall Z) (Z.le (0)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full ( &( "bufferIndex" ) ) (k + 1 ) ((@app Z) (buffer_i) (((@cons Z) (k) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) (k + 1 ) heightSize )
  **  (IntArray.full ( &( "bufferHeight" ) ) (k + 1 ) ((@app Z) (buffer_h) (((@cons Z) ((Znth k l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) (k + 1 ) heightSize )
  **  (IntArray.full ( &( "workIndex" ) ) (k + 1 ) ((@app Z) (work_i) (((@cons Z) (k) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) (k + 1 ) heightSize )
  **  (IntArray.full ( &( "workHeight" ) ) (k + 1 ) ((@app Z) (work_h) (((@cons Z) ((Znth k l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) (k + 1 ) heightSize )
  **  (IntArray.full height heightSize l )
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition maxAreaNLogN_safety_wit_3 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (work0_h: (@list Z)) (work0_i: (@list Z)) (buffer0_h: (@list Z)) (buffer0_i: (@list Z))  (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Z) (l)) = heightSize)) (PreH4 : (((@Zlength Z) (work0_h)) = heightSize)) (PreH5 : (((@Zlength Z) (work0_i)) = heightSize)) (PreH6 : (((@Zlength Z) (buffer0_h)) = heightSize)) (PreH7 : (((@Zlength Z) (buffer0_i)) = heightSize)) (PreH8 : (WorkspacePrefixNLogN l work0_h work0_i heightSize )) (PreH9 : (WorkspacePrefixNLogN l buffer0_h buffer0_i heightSize )) (PreH10 : ((@Forall Z) (Z.le (0)) l )) (PreH11 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  (IntArray.full height heightSize l )
  **  (IntArray.full (( &( "workHeight" ) ) + (0 * sizeof(INT))) heightSize work0_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full (( &( "workIndex" ) ) + (0 * sizeof(INT))) heightSize work0_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full (( &( "bufferHeight" ) ) + (0 * sizeof(INT))) heightSize buffer0_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full (( &( "bufferIndex" ) ) + (0 * sizeof(INT))) heightSize buffer0_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maxAreaNLogN_safety_wit_4 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (work0_h: (@list Z)) (work0_i: (@list Z)) (buffer0_h: (@list Z)) (buffer0_i: (@list Z))  (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Z) (l)) = heightSize)) (PreH4 : (((@Zlength Z) (work0_h)) = heightSize)) (PreH5 : (((@Zlength Z) (work0_i)) = heightSize)) (PreH6 : (((@Zlength Z) (buffer0_h)) = heightSize)) (PreH7 : (((@Zlength Z) (buffer0_i)) = heightSize)) (PreH8 : (WorkspacePrefixNLogN l work0_h work0_i heightSize )) (PreH9 : (WorkspacePrefixNLogN l buffer0_h buffer0_i heightSize )) (PreH10 : ((@Forall Z) (Z.le (0)) l )) (PreH11 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  (IntArray.full height heightSize l )
  **  (IntArray.full (( &( "workHeight" ) ) + (0 * sizeof(INT))) heightSize work0_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full (( &( "workIndex" ) ) + (0 * sizeof(INT))) heightSize work0_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full (( &( "bufferHeight" ) ) + (0 * sizeof(INT))) heightSize buffer0_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full (( &( "bufferIndex" ) ) + (0 * sizeof(INT))) heightSize buffer0_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maxAreaNLogN_safety_wit_5 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (work0_h: (@list Z)) (work0_i: (@list Z)) (buffer0_h: (@list Z)) (buffer0_i: (@list Z))  (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Z) (l)) = heightSize)) (PreH4 : (((@Zlength Z) (work0_h)) = heightSize)) (PreH5 : (((@Zlength Z) (work0_i)) = heightSize)) (PreH6 : (((@Zlength Z) (buffer0_h)) = heightSize)) (PreH7 : (((@Zlength Z) (buffer0_i)) = heightSize)) (PreH8 : (WorkspacePrefixNLogN l work0_h work0_i heightSize )) (PreH9 : (WorkspacePrefixNLogN l buffer0_h buffer0_i heightSize )) (PreH10 : ((@Forall Z) (Z.le (0)) l )) (PreH11 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  (IntArray.full height heightSize l )
  **  (IntArray.full (( &( "workHeight" ) ) + (0 * sizeof(INT))) heightSize work0_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full (( &( "workIndex" ) ) + (0 * sizeof(INT))) heightSize work0_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full (( &( "bufferHeight" ) ) + (0 * sizeof(INT))) heightSize buffer0_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full (( &( "bufferIndex" ) ) + (0 * sizeof(INT))) heightSize buffer0_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maxAreaNLogN_safety_wit_6 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (work0_h: (@list Z)) (work0_i: (@list Z)) (buffer0_h: (@list Z)) (buffer0_i: (@list Z))  (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Z) (l)) = heightSize)) (PreH4 : (((@Zlength Z) (work0_h)) = heightSize)) (PreH5 : (((@Zlength Z) (work0_i)) = heightSize)) (PreH6 : (((@Zlength Z) (buffer0_h)) = heightSize)) (PreH7 : (((@Zlength Z) (buffer0_i)) = heightSize)) (PreH8 : (WorkspacePrefixNLogN l work0_h work0_i heightSize )) (PreH9 : (WorkspacePrefixNLogN l buffer0_h buffer0_i heightSize )) (PreH10 : ((@Forall Z) (Z.le (0)) l )) (PreH11 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  (IntArray.full height heightSize l )
  **  (IntArray.full (( &( "workHeight" ) ) + (0 * sizeof(INT))) heightSize work0_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full (( &( "workIndex" ) ) + (0 * sizeof(INT))) heightSize work0_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full (( &( "bufferHeight" ) ) + (0 * sizeof(INT))) heightSize buffer0_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full (( &( "bufferIndex" ) ) + (0 * sizeof(INT))) heightSize buffer0_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maxAreaNLogN_safety_wit_7 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (work0_h: (@list Z)) (work0_i: (@list Z)) (buffer0_h: (@list Z)) (buffer0_i: (@list Z))  (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Z) (l)) = heightSize)) (PreH4 : (((@Zlength Z) (work0_h)) = heightSize)) (PreH5 : (((@Zlength Z) (work0_i)) = heightSize)) (PreH6 : (((@Zlength Z) (buffer0_h)) = heightSize)) (PreH7 : (((@Zlength Z) (buffer0_i)) = heightSize)) (PreH8 : (WorkspacePrefixNLogN l work0_h work0_i heightSize )) (PreH9 : (WorkspacePrefixNLogN l buffer0_h buffer0_i heightSize )) (PreH10 : ((@Forall Z) (Z.le (0)) l )) (PreH11 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  (IntArray.full height heightSize l )
  **  (IntArray.full (( &( "workHeight" ) ) + (0 * sizeof(INT))) heightSize work0_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full (( &( "workIndex" ) ) + (0 * sizeof(INT))) heightSize work0_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full (( &( "bufferHeight" ) ) + (0 * sizeof(INT))) heightSize buffer0_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full (( &( "bufferIndex" ) ) + (0 * sizeof(INT))) heightSize buffer0_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maxAreaNLogN_safety_wit_8 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z))  (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Z) (l)) = heightSize)) (PreH4 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH5 : ((@Forall Z) (Z.le (0)) l )) (PreH6 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "minimumIndex" ) )) # Int  |->_)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maxAreaNLogN_safety_wit_9 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z))  (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Z) (l)) = heightSize)) (PreH4 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH5 : ((@Forall Z) (Z.le (0)) l )) (PreH6 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "maximumIndex" ) )) # Int  |->_)
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  ((( &( "minimumIndex" ) )) # Int  |-> (Znth 0 sorted_i 0))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maxAreaNLogN_safety_wit_10 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z))  (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Z) (l)) = heightSize)) (PreH4 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH5 : ((@Forall Z) (Z.le (0)) l )) (PreH6 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "maximumArea" ) )) # Int  |->_)
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  ((( &( "maximumIndex" ) )) # Int  |-> (Znth 0 sorted_i 0))
  **  ((( &( "minimumIndex" ) )) # Int  |-> (Znth 0 sorted_i 0))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maxAreaNLogN_safety_wit_11 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z))  (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Z) (l)) = heightSize)) (PreH4 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH5 : ((@Forall Z) (Z.le (0)) l )) (PreH6 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "maximumArea" ) )) # Int  |-> 0)
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  ((( &( "maximumIndex" ) )) # Int  |-> (Znth 0 sorted_i 0))
  **  ((( &( "minimumIndex" ) )) # Int  |-> (Znth 0 sorted_i 0))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maxAreaNLogN_safety_wit_12 :=
(
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (minimumIndex: Z) (maximumIndex: Z) (maximumArea: Z)  (PreH1 : (k < heightSize)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = heightSize)) (PreH5 : (1 <= k)) (PreH6 : (k <= heightSize)) (PreH7 : (0 <= minimumIndex)) (PreH8 : (minimumIndex <= maximumIndex)) (PreH9 : (maximumIndex < heightSize)) (PreH10 : (0 <= maximumArea)) (PreH11 : (maximumArea <= 999990000)) (PreH12 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH13 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH14 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH15 : ((@Forall Z) (Z.le (0)) l )) (PreH16 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "distanceToMinimum" ) )) # Int  |->_)
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  ((( &( "currentHeight" ) )) # Int  |-> (Znth k sorted_h 0))
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  ((( &( "index" ) )) # Int  |-> (Znth k sorted_i 0))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
  **  (IntArray.full height heightSize l )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ (((Znth k sorted_i 0) - minimumIndex ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth k sorted_i 0) - minimumIndex )) ”
) \/
(
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (minimumIndex: Z) (maximumIndex: Z) (maximumArea: Z)  (PreH1 : (k < heightSize)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = heightSize)) (PreH5 : (1 <= k)) (PreH6 : (k <= heightSize)) (PreH7 : (0 <= minimumIndex)) (PreH8 : (minimumIndex <= maximumIndex)) (PreH9 : (maximumIndex < heightSize)) (PreH10 : (0 <= maximumArea)) (PreH11 : (maximumArea <= 999990000)) (PreH12 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH13 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH14 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH15 : ((@Forall Z) (Z.le (0)) l )) (PreH16 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "distanceToMinimum" ) )) # Int  |->_)
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  ((( &( "currentHeight" ) )) # Int  |-> (Znth k sorted_h 0))
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  ((( &( "index" ) )) # Int  |-> (Znth k sorted_i 0))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
  **  (IntArray.full height heightSize l )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ (((Znth k sorted_i 0) - minimumIndex ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth k sorted_i 0) - minimumIndex )) ”
).

Definition maxAreaNLogN_safety_wit_12_split_goal_1 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (minimumIndex: Z) (maximumIndex: Z) (maximumArea: Z)  (PreH1 : (k < heightSize)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = heightSize)) (PreH5 : (1 <= k)) (PreH6 : (k <= heightSize)) (PreH7 : (0 <= minimumIndex)) (PreH8 : (minimumIndex <= maximumIndex)) (PreH9 : (maximumIndex < heightSize)) (PreH10 : (0 <= maximumArea)) (PreH11 : (maximumArea <= 999990000)) (PreH12 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH13 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH14 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH15 : ((@Forall Z) (Z.le (0)) l )) (PreH16 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "distanceToMinimum" ) )) # Int  |->_)
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  ((( &( "currentHeight" ) )) # Int  |-> (Znth k sorted_h 0))
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  ((( &( "index" ) )) # Int  |-> (Znth k sorted_i 0))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
  **  (IntArray.full height heightSize l )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ (((Znth k sorted_i 0) - minimumIndex ) <= INT_MAX) ”
.

Definition maxAreaNLogN_safety_wit_12_split_goal_2 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (minimumIndex: Z) (maximumIndex: Z) (maximumArea: Z)  (PreH1 : (k < heightSize)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = heightSize)) (PreH5 : (1 <= k)) (PreH6 : (k <= heightSize)) (PreH7 : (0 <= minimumIndex)) (PreH8 : (minimumIndex <= maximumIndex)) (PreH9 : (maximumIndex < heightSize)) (PreH10 : (0 <= maximumArea)) (PreH11 : (maximumArea <= 999990000)) (PreH12 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH13 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH14 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH15 : ((@Forall Z) (Z.le (0)) l )) (PreH16 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "distanceToMinimum" ) )) # Int  |->_)
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  ((( &( "currentHeight" ) )) # Int  |-> (Znth k sorted_h 0))
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  ((( &( "index" ) )) # Int  |-> (Znth k sorted_i 0))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
  **  (IntArray.full height heightSize l )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ ((INT_MIN) <= ((Znth k sorted_i 0) - minimumIndex )) ”
.

Definition maxAreaNLogN_safety_wit_13 :=
(
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (minimumIndex: Z) (maximumIndex: Z) (maximumArea: Z)  (PreH1 : (k < heightSize)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = heightSize)) (PreH5 : (1 <= k)) (PreH6 : (k <= heightSize)) (PreH7 : (0 <= minimumIndex)) (PreH8 : (minimumIndex <= maximumIndex)) (PreH9 : (maximumIndex < heightSize)) (PreH10 : (0 <= maximumArea)) (PreH11 : (maximumArea <= 999990000)) (PreH12 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH13 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH14 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH15 : ((@Forall Z) (Z.le (0)) l )) (PreH16 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "distanceToMaximum" ) )) # Int  |->_)
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> ((Znth k sorted_i 0) - minimumIndex ))
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  ((( &( "currentHeight" ) )) # Int  |-> (Znth k sorted_h 0))
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  ((( &( "index" ) )) # Int  |-> (Znth k sorted_i 0))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
  **  (IntArray.full height heightSize l )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ ((maximumIndex - (Znth k sorted_i 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (maximumIndex - (Znth k sorted_i 0) )) ”
) \/
(
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (minimumIndex: Z) (maximumIndex: Z) (maximumArea: Z)  (PreH1 : (k < heightSize)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = heightSize)) (PreH5 : (1 <= k)) (PreH6 : (k <= heightSize)) (PreH7 : (0 <= minimumIndex)) (PreH8 : (minimumIndex <= maximumIndex)) (PreH9 : (maximumIndex < heightSize)) (PreH10 : (0 <= maximumArea)) (PreH11 : (maximumArea <= 999990000)) (PreH12 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH13 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH14 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH15 : ((@Forall Z) (Z.le (0)) l )) (PreH16 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "distanceToMaximum" ) )) # Int  |->_)
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> ((Znth k sorted_i 0) - minimumIndex ))
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  ((( &( "currentHeight" ) )) # Int  |-> (Znth k sorted_h 0))
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  ((( &( "index" ) )) # Int  |-> (Znth k sorted_i 0))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
  **  (IntArray.full height heightSize l )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ ((maximumIndex - (Znth k sorted_i 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (maximumIndex - (Znth k sorted_i 0) )) ”
).

Definition maxAreaNLogN_safety_wit_13_split_goal_1 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (minimumIndex: Z) (maximumIndex: Z) (maximumArea: Z)  (PreH1 : (k < heightSize)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = heightSize)) (PreH5 : (1 <= k)) (PreH6 : (k <= heightSize)) (PreH7 : (0 <= minimumIndex)) (PreH8 : (minimumIndex <= maximumIndex)) (PreH9 : (maximumIndex < heightSize)) (PreH10 : (0 <= maximumArea)) (PreH11 : (maximumArea <= 999990000)) (PreH12 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH13 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH14 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH15 : ((@Forall Z) (Z.le (0)) l )) (PreH16 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "distanceToMaximum" ) )) # Int  |->_)
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> ((Znth k sorted_i 0) - minimumIndex ))
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  ((( &( "currentHeight" ) )) # Int  |-> (Znth k sorted_h 0))
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  ((( &( "index" ) )) # Int  |-> (Znth k sorted_i 0))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
  **  (IntArray.full height heightSize l )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ ((maximumIndex - (Znth k sorted_i 0) ) <= INT_MAX) ”
.

Definition maxAreaNLogN_safety_wit_13_split_goal_2 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (minimumIndex: Z) (maximumIndex: Z) (maximumArea: Z)  (PreH1 : (k < heightSize)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = heightSize)) (PreH5 : (1 <= k)) (PreH6 : (k <= heightSize)) (PreH7 : (0 <= minimumIndex)) (PreH8 : (minimumIndex <= maximumIndex)) (PreH9 : (maximumIndex < heightSize)) (PreH10 : (0 <= maximumArea)) (PreH11 : (maximumArea <= 999990000)) (PreH12 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH13 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH14 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH15 : ((@Forall Z) (Z.le (0)) l )) (PreH16 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "distanceToMaximum" ) )) # Int  |->_)
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> ((Znth k sorted_i 0) - minimumIndex ))
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  ((( &( "currentHeight" ) )) # Int  |-> (Znth k sorted_h 0))
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  ((( &( "index" ) )) # Int  |-> (Znth k sorted_i 0))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
  **  (IntArray.full height heightSize l )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ ((INT_MIN) <= (maximumIndex - (Znth k sorted_i 0) )) ”
.

Definition maxAreaNLogN_safety_wit_14 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (minimumIndex: Z) (maximumIndex: Z) (maximumArea: Z)  (PreH1 : (k < heightSize)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = heightSize)) (PreH5 : (1 <= k)) (PreH6 : (k <= heightSize)) (PreH7 : (0 <= minimumIndex)) (PreH8 : (minimumIndex <= maximumIndex)) (PreH9 : (maximumIndex < heightSize)) (PreH10 : (0 <= maximumArea)) (PreH11 : (maximumArea <= 999990000)) (PreH12 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH13 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH14 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH15 : ((@Forall Z) (Z.le (0)) l )) (PreH16 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "distanceToMaximum" ) )) # Int  |-> (maximumIndex - (Znth k sorted_i 0) ))
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> ((Znth k sorted_i 0) - minimumIndex ))
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  ((( &( "currentHeight" ) )) # Int  |-> (Znth k sorted_h 0))
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  ((( &( "index" ) )) # Int  |-> (Znth k sorted_i 0))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
  **  (IntArray.full height heightSize l )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maxAreaNLogN_safety_wit_15 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (minimumIndex: Z) (maximumIndex: Z) (maximumArea: Z)  (PreH1 : (((Znth k sorted_i 0) - minimumIndex ) < 0)) (PreH2 : (k < heightSize)) (PreH3 : (2 <= heightSize)) (PreH4 : (heightSize <= 100000)) (PreH5 : (((@Zlength Z) (l)) = heightSize)) (PreH6 : (1 <= k)) (PreH7 : (k <= heightSize)) (PreH8 : (0 <= minimumIndex)) (PreH9 : (minimumIndex <= maximumIndex)) (PreH10 : (maximumIndex < heightSize)) (PreH11 : (0 <= maximumArea)) (PreH12 : (maximumArea <= 999990000)) (PreH13 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH14 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH15 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH16 : ((@Forall Z) (Z.le (0)) l )) (PreH17 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "distanceToMaximum" ) )) # Int  |-> (maximumIndex - (Znth k sorted_i 0) ))
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> ((Znth k sorted_i 0) - minimumIndex ))
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  ((( &( "currentHeight" ) )) # Int  |-> (Znth k sorted_h 0))
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  ((( &( "index" ) )) # Int  |-> (Znth k sorted_i 0))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
  **  (IntArray.full height heightSize l )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ (((Znth k sorted_i 0) - minimumIndex ) <> (INT_MIN)) ”
.

Definition maxAreaNLogN_safety_wit_16 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (minimumIndex: Z) (maximumIndex: Z) (maximumArea: Z)  (PreH1 : (((Znth k sorted_i 0) - minimumIndex ) < 0)) (PreH2 : (k < heightSize)) (PreH3 : (2 <= heightSize)) (PreH4 : (heightSize <= 100000)) (PreH5 : (((@Zlength Z) (l)) = heightSize)) (PreH6 : (1 <= k)) (PreH7 : (k <= heightSize)) (PreH8 : (0 <= minimumIndex)) (PreH9 : (minimumIndex <= maximumIndex)) (PreH10 : (maximumIndex < heightSize)) (PreH11 : (0 <= maximumArea)) (PreH12 : (maximumArea <= 999990000)) (PreH13 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH14 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH15 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH16 : ((@Forall Z) (Z.le (0)) l )) (PreH17 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "distanceToMaximum" ) )) # Int  |-> (maximumIndex - (Znth k sorted_i 0) ))
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> (-((Znth k sorted_i 0) - minimumIndex )))
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  ((( &( "currentHeight" ) )) # Int  |-> (Znth k sorted_h 0))
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  ((( &( "index" ) )) # Int  |-> (Znth k sorted_i 0))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
  **  (IntArray.full height heightSize l )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maxAreaNLogN_safety_wit_17 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (minimumIndex: Z) (maximumIndex: Z) (maximumArea: Z)  (PreH1 : (((Znth k sorted_i 0) - minimumIndex ) >= 0)) (PreH2 : (k < heightSize)) (PreH3 : (2 <= heightSize)) (PreH4 : (heightSize <= 100000)) (PreH5 : (((@Zlength Z) (l)) = heightSize)) (PreH6 : (1 <= k)) (PreH7 : (k <= heightSize)) (PreH8 : (0 <= minimumIndex)) (PreH9 : (minimumIndex <= maximumIndex)) (PreH10 : (maximumIndex < heightSize)) (PreH11 : (0 <= maximumArea)) (PreH12 : (maximumArea <= 999990000)) (PreH13 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH14 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH15 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH16 : ((@Forall Z) (Z.le (0)) l )) (PreH17 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "distanceToMaximum" ) )) # Int  |-> (maximumIndex - (Znth k sorted_i 0) ))
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> ((Znth k sorted_i 0) - minimumIndex ))
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  ((( &( "currentHeight" ) )) # Int  |-> (Znth k sorted_h 0))
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  ((( &( "index" ) )) # Int  |-> (Znth k sorted_i 0))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
  **  (IntArray.full height heightSize l )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maxAreaNLogN_safety_wit_18 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (minimumIndex: Z) (maximumIndex: Z) (maximumArea: Z)  (PreH1 : ((maximumIndex - (Znth k sorted_i 0) ) < 0)) (PreH2 : (((Znth k sorted_i 0) - minimumIndex ) < 0)) (PreH3 : (k < heightSize)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k <= heightSize)) (PreH9 : (0 <= minimumIndex)) (PreH10 : (minimumIndex <= maximumIndex)) (PreH11 : (maximumIndex < heightSize)) (PreH12 : (0 <= maximumArea)) (PreH13 : (maximumArea <= 999990000)) (PreH14 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH15 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH16 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH17 : ((@Forall Z) (Z.le (0)) l )) (PreH18 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "distanceToMaximum" ) )) # Int  |-> (maximumIndex - (Znth k sorted_i 0) ))
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> (-((Znth k sorted_i 0) - minimumIndex )))
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  ((( &( "currentHeight" ) )) # Int  |-> (Znth k sorted_h 0))
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  ((( &( "index" ) )) # Int  |-> (Znth k sorted_i 0))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
  **  (IntArray.full height heightSize l )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ False ”
.

Definition maxAreaNLogN_safety_wit_19 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (minimumIndex: Z) (maximumIndex: Z) (maximumArea: Z)  (PreH1 : ((maximumIndex - (Znth k sorted_i 0) ) < 0)) (PreH2 : (((Znth k sorted_i 0) - minimumIndex ) >= 0)) (PreH3 : (k < heightSize)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k <= heightSize)) (PreH9 : (0 <= minimumIndex)) (PreH10 : (minimumIndex <= maximumIndex)) (PreH11 : (maximumIndex < heightSize)) (PreH12 : (0 <= maximumArea)) (PreH13 : (maximumArea <= 999990000)) (PreH14 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH15 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH16 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH17 : ((@Forall Z) (Z.le (0)) l )) (PreH18 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "distanceToMaximum" ) )) # Int  |-> (maximumIndex - (Znth k sorted_i 0) ))
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> ((Znth k sorted_i 0) - minimumIndex ))
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  ((( &( "currentHeight" ) )) # Int  |-> (Znth k sorted_h 0))
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  ((( &( "index" ) )) # Int  |-> (Znth k sorted_i 0))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
  **  (IntArray.full height heightSize l )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ ((maximumIndex - (Znth k sorted_i 0) ) <> (INT_MIN)) ”
.

Definition maxAreaNLogN_safety_wit_20 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (minimumIndex: Z) (maximumIndex: Z) (maximumArea: Z)  (PreH1 : ((-((Znth k sorted_i 0) - minimumIndex )) > (maximumIndex - (Znth k sorted_i 0) ))) (PreH2 : ((maximumIndex - (Znth k sorted_i 0) ) >= 0)) (PreH3 : (((Znth k sorted_i 0) - minimumIndex ) < 0)) (PreH4 : (k < heightSize)) (PreH5 : (2 <= heightSize)) (PreH6 : (heightSize <= 100000)) (PreH7 : (((@Zlength Z) (l)) = heightSize)) (PreH8 : (1 <= k)) (PreH9 : (k <= heightSize)) (PreH10 : (0 <= minimumIndex)) (PreH11 : (minimumIndex <= maximumIndex)) (PreH12 : (maximumIndex < heightSize)) (PreH13 : (0 <= maximumArea)) (PreH14 : (maximumArea <= 999990000)) (PreH15 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH16 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH17 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH18 : ((@Forall Z) (Z.le (0)) l )) (PreH19 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "width" ) )) # Int  |->_)
  **  ((( &( "distanceToMaximum" ) )) # Int  |-> (maximumIndex - (Znth k sorted_i 0) ))
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> (-((Znth k sorted_i 0) - minimumIndex )))
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  ((( &( "currentHeight" ) )) # Int  |-> (Znth k sorted_h 0))
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  ((( &( "index" ) )) # Int  |-> (Znth k sorted_i 0))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
  **  (IntArray.full height heightSize l )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ False ”
.

Definition maxAreaNLogN_safety_wit_21 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Z) (l)) = heightSize)) (PreH4 : (1 <= k)) (PreH5 : (k < heightSize)) (PreH6 : (index = (Znth k sorted_i 0))) (PreH7 : (currentHeight = (Znth k sorted_h 0))) (PreH8 : (currentHeight = (Znth index l 0))) (PreH9 : (0 <= index)) (PreH10 : (index < heightSize)) (PreH11 : (0 <= minimumIndex)) (PreH12 : (minimumIndex <= maximumIndex)) (PreH13 : (maximumIndex < heightSize)) (PreH14 : (0 <= currentHeight)) (PreH15 : (currentHeight <= 10000)) (PreH16 : (0 <= distanceToMinimum)) (PreH17 : (distanceToMinimum <= 99999)) (PreH18 : (0 <= distanceToMaximum)) (PreH19 : (distanceToMaximum <= 99999)) (PreH20 : (distanceToMinimum = (minimumIndex - index ))) (PreH21 : (distanceToMaximum = (maximumIndex - index ))) (PreH22 : (distanceToMinimum <= width)) (PreH23 : (distanceToMaximum <= width)) (PreH24 : (width = distanceToMaximum)) (PreH25 : (0 <= width)) (PreH26 : (width <= 99999)) (PreH27 : (0 <= maximumArea)) (PreH28 : (maximumArea <= 999990000)) (PreH29 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH30 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH31 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH32 : ((@Forall Z) (Z.le (0)) l )) (PreH33 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "area" ) )) # Int  |->_)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum)
  **  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ ((width * currentHeight ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (width * currentHeight )) ”
.

Definition maxAreaNLogN_safety_wit_22 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Z) (l)) = heightSize)) (PreH4 : (1 <= k)) (PreH5 : (k < heightSize)) (PreH6 : (index = (Znth k sorted_i 0))) (PreH7 : (currentHeight = (Znth k sorted_h 0))) (PreH8 : (currentHeight = (Znth index l 0))) (PreH9 : (0 <= index)) (PreH10 : (index < heightSize)) (PreH11 : (0 <= minimumIndex)) (PreH12 : (minimumIndex <= maximumIndex)) (PreH13 : (maximumIndex < heightSize)) (PreH14 : (0 <= currentHeight)) (PreH15 : (currentHeight <= 10000)) (PreH16 : (0 <= distanceToMinimum)) (PreH17 : (distanceToMinimum <= 99999)) (PreH18 : (0 <= distanceToMaximum)) (PreH19 : (distanceToMaximum <= 99999)) (PreH20 : (distanceToMinimum = (minimumIndex - index ))) (PreH21 : (distanceToMaximum = (maximumIndex - index ))) (PreH22 : (distanceToMinimum <= width)) (PreH23 : (distanceToMaximum <= width)) (PreH24 : (width = distanceToMinimum)) (PreH25 : (0 <= width)) (PreH26 : (width <= 99999)) (PreH27 : (0 <= maximumArea)) (PreH28 : (maximumArea <= 999990000)) (PreH29 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH30 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH31 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH32 : ((@Forall Z) (Z.le (0)) l )) (PreH33 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "area" ) )) # Int  |->_)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum)
  **  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ ((width * currentHeight ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (width * currentHeight )) ”
.

Definition maxAreaNLogN_safety_wit_23 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Z) (l)) = heightSize)) (PreH4 : (1 <= k)) (PreH5 : (k < heightSize)) (PreH6 : (index = (Znth k sorted_i 0))) (PreH7 : (currentHeight = (Znth k sorted_h 0))) (PreH8 : (currentHeight = (Znth index l 0))) (PreH9 : (0 <= index)) (PreH10 : (index < heightSize)) (PreH11 : (0 <= minimumIndex)) (PreH12 : (minimumIndex <= maximumIndex)) (PreH13 : (maximumIndex < heightSize)) (PreH14 : (0 <= currentHeight)) (PreH15 : (currentHeight <= 10000)) (PreH16 : (0 <= distanceToMinimum)) (PreH17 : (distanceToMinimum <= 99999)) (PreH18 : (0 <= distanceToMaximum)) (PreH19 : (distanceToMaximum <= 99999)) (PreH20 : (distanceToMinimum = (minimumIndex - index ))) (PreH21 : (distanceToMaximum = (index - maximumIndex ))) (PreH22 : (distanceToMinimum <= width)) (PreH23 : (distanceToMaximum <= width)) (PreH24 : (width = distanceToMaximum)) (PreH25 : (0 <= width)) (PreH26 : (width <= 99999)) (PreH27 : (0 <= maximumArea)) (PreH28 : (maximumArea <= 999990000)) (PreH29 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH30 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH31 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH32 : ((@Forall Z) (Z.le (0)) l )) (PreH33 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "area" ) )) # Int  |->_)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum)
  **  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ ((width * currentHeight ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (width * currentHeight )) ”
.

Definition maxAreaNLogN_safety_wit_24 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Z) (l)) = heightSize)) (PreH4 : (1 <= k)) (PreH5 : (k < heightSize)) (PreH6 : (index = (Znth k sorted_i 0))) (PreH7 : (currentHeight = (Znth k sorted_h 0))) (PreH8 : (currentHeight = (Znth index l 0))) (PreH9 : (0 <= index)) (PreH10 : (index < heightSize)) (PreH11 : (0 <= minimumIndex)) (PreH12 : (minimumIndex <= maximumIndex)) (PreH13 : (maximumIndex < heightSize)) (PreH14 : (0 <= currentHeight)) (PreH15 : (currentHeight <= 10000)) (PreH16 : (0 <= distanceToMinimum)) (PreH17 : (distanceToMinimum <= 99999)) (PreH18 : (0 <= distanceToMaximum)) (PreH19 : (distanceToMaximum <= 99999)) (PreH20 : (distanceToMinimum = (minimumIndex - index ))) (PreH21 : (distanceToMaximum = (index - maximumIndex ))) (PreH22 : (distanceToMinimum <= width)) (PreH23 : (distanceToMaximum <= width)) (PreH24 : (width = distanceToMinimum)) (PreH25 : (0 <= width)) (PreH26 : (width <= 99999)) (PreH27 : (0 <= maximumArea)) (PreH28 : (maximumArea <= 999990000)) (PreH29 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH30 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH31 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH32 : ((@Forall Z) (Z.le (0)) l )) (PreH33 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "area" ) )) # Int  |->_)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum)
  **  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ ((width * currentHeight ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (width * currentHeight )) ”
.

Definition maxAreaNLogN_safety_wit_25 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Z) (l)) = heightSize)) (PreH4 : (1 <= k)) (PreH5 : (k < heightSize)) (PreH6 : (index = (Znth k sorted_i 0))) (PreH7 : (currentHeight = (Znth k sorted_h 0))) (PreH8 : (currentHeight = (Znth index l 0))) (PreH9 : (0 <= index)) (PreH10 : (index < heightSize)) (PreH11 : (0 <= minimumIndex)) (PreH12 : (minimumIndex <= maximumIndex)) (PreH13 : (maximumIndex < heightSize)) (PreH14 : (0 <= currentHeight)) (PreH15 : (currentHeight <= 10000)) (PreH16 : (0 <= distanceToMinimum)) (PreH17 : (distanceToMinimum <= 99999)) (PreH18 : (0 <= distanceToMaximum)) (PreH19 : (distanceToMaximum <= 99999)) (PreH20 : (distanceToMinimum = (index - minimumIndex ))) (PreH21 : (distanceToMaximum = (maximumIndex - index ))) (PreH22 : (distanceToMinimum <= width)) (PreH23 : (distanceToMaximum <= width)) (PreH24 : (width = distanceToMaximum)) (PreH25 : (0 <= width)) (PreH26 : (width <= 99999)) (PreH27 : (0 <= maximumArea)) (PreH28 : (maximumArea <= 999990000)) (PreH29 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH30 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH31 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH32 : ((@Forall Z) (Z.le (0)) l )) (PreH33 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "area" ) )) # Int  |->_)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum)
  **  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ ((width * currentHeight ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (width * currentHeight )) ”
.

Definition maxAreaNLogN_safety_wit_26 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Z) (l)) = heightSize)) (PreH4 : (1 <= k)) (PreH5 : (k < heightSize)) (PreH6 : (index = (Znth k sorted_i 0))) (PreH7 : (currentHeight = (Znth k sorted_h 0))) (PreH8 : (currentHeight = (Znth index l 0))) (PreH9 : (0 <= index)) (PreH10 : (index < heightSize)) (PreH11 : (0 <= minimumIndex)) (PreH12 : (minimumIndex <= maximumIndex)) (PreH13 : (maximumIndex < heightSize)) (PreH14 : (0 <= currentHeight)) (PreH15 : (currentHeight <= 10000)) (PreH16 : (0 <= distanceToMinimum)) (PreH17 : (distanceToMinimum <= 99999)) (PreH18 : (0 <= distanceToMaximum)) (PreH19 : (distanceToMaximum <= 99999)) (PreH20 : (distanceToMinimum = (index - minimumIndex ))) (PreH21 : (distanceToMaximum = (maximumIndex - index ))) (PreH22 : (distanceToMinimum <= width)) (PreH23 : (distanceToMaximum <= width)) (PreH24 : (width = distanceToMinimum)) (PreH25 : (0 <= width)) (PreH26 : (width <= 99999)) (PreH27 : (0 <= maximumArea)) (PreH28 : (maximumArea <= 999990000)) (PreH29 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH30 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH31 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH32 : ((@Forall Z) (Z.le (0)) l )) (PreH33 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "area" ) )) # Int  |->_)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum)
  **  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ ((width * currentHeight ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (width * currentHeight )) ”
.

Definition maxAreaNLogN_safety_wit_27 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Z) (l)) = heightSize)) (PreH4 : (1 <= k)) (PreH5 : (k < heightSize)) (PreH6 : (index = (Znth k sorted_i 0))) (PreH7 : (currentHeight = (Znth k sorted_h 0))) (PreH8 : (currentHeight = (Znth index l 0))) (PreH9 : (0 <= index)) (PreH10 : (index < heightSize)) (PreH11 : (0 <= minimumIndex)) (PreH12 : (minimumIndex <= maximumIndex)) (PreH13 : (maximumIndex < heightSize)) (PreH14 : (0 <= currentHeight)) (PreH15 : (currentHeight <= 10000)) (PreH16 : (0 <= distanceToMinimum)) (PreH17 : (distanceToMinimum <= 99999)) (PreH18 : (0 <= distanceToMaximum)) (PreH19 : (distanceToMaximum <= 99999)) (PreH20 : (distanceToMinimum = (index - minimumIndex ))) (PreH21 : (distanceToMaximum = (index - maximumIndex ))) (PreH22 : (distanceToMinimum <= width)) (PreH23 : (distanceToMaximum <= width)) (PreH24 : (width = distanceToMaximum)) (PreH25 : (0 <= width)) (PreH26 : (width <= 99999)) (PreH27 : (0 <= maximumArea)) (PreH28 : (maximumArea <= 999990000)) (PreH29 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH30 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH31 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH32 : ((@Forall Z) (Z.le (0)) l )) (PreH33 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "area" ) )) # Int  |->_)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum)
  **  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ ((width * currentHeight ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (width * currentHeight )) ”
.

Definition maxAreaNLogN_safety_wit_28 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Z) (l)) = heightSize)) (PreH4 : (1 <= k)) (PreH5 : (k < heightSize)) (PreH6 : (index = (Znth k sorted_i 0))) (PreH7 : (currentHeight = (Znth k sorted_h 0))) (PreH8 : (currentHeight = (Znth index l 0))) (PreH9 : (0 <= index)) (PreH10 : (index < heightSize)) (PreH11 : (0 <= minimumIndex)) (PreH12 : (minimumIndex <= maximumIndex)) (PreH13 : (maximumIndex < heightSize)) (PreH14 : (0 <= currentHeight)) (PreH15 : (currentHeight <= 10000)) (PreH16 : (0 <= distanceToMinimum)) (PreH17 : (distanceToMinimum <= 99999)) (PreH18 : (0 <= distanceToMaximum)) (PreH19 : (distanceToMaximum <= 99999)) (PreH20 : (distanceToMinimum = (index - minimumIndex ))) (PreH21 : (distanceToMaximum = (index - maximumIndex ))) (PreH22 : (distanceToMinimum <= width)) (PreH23 : (distanceToMaximum <= width)) (PreH24 : (width = distanceToMinimum)) (PreH25 : (0 <= width)) (PreH26 : (width <= 99999)) (PreH27 : (0 <= maximumArea)) (PreH28 : (maximumArea <= 999990000)) (PreH29 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH30 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH31 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH32 : ((@Forall Z) (Z.le (0)) l )) (PreH33 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "area" ) )) # Int  |->_)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum)
  **  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ ((width * currentHeight ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (width * currentHeight )) ”
.

Definition maxAreaNLogN_safety_wit_29 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index < minimumIndex)) (PreH2 : ((width * currentHeight ) > maximumArea)) (PreH3 : (2 <= heightSize)) (PreH4 : (heightSize <= 100000)) (PreH5 : (((@Zlength Z) (l)) = heightSize)) (PreH6 : (1 <= k)) (PreH7 : (k < heightSize)) (PreH8 : (index = (Znth k sorted_i 0))) (PreH9 : (currentHeight = (Znth k sorted_h 0))) (PreH10 : (currentHeight = (Znth index l 0))) (PreH11 : (0 <= index)) (PreH12 : (index < heightSize)) (PreH13 : (0 <= minimumIndex)) (PreH14 : (minimumIndex <= maximumIndex)) (PreH15 : (maximumIndex < heightSize)) (PreH16 : (0 <= currentHeight)) (PreH17 : (currentHeight <= 10000)) (PreH18 : (0 <= distanceToMinimum)) (PreH19 : (distanceToMinimum <= 99999)) (PreH20 : (0 <= distanceToMaximum)) (PreH21 : (distanceToMaximum <= 99999)) (PreH22 : (distanceToMinimum = (minimumIndex - index ))) (PreH23 : (distanceToMaximum = (index - maximumIndex ))) (PreH24 : (distanceToMinimum <= width)) (PreH25 : (distanceToMaximum <= width)) (PreH26 : (width = distanceToMaximum)) (PreH27 : (0 <= width)) (PreH28 : (width <= 99999)) (PreH29 : (0 <= maximumArea)) (PreH30 : (maximumArea <= 999990000)) (PreH31 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH32 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH33 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH34 : ((@Forall Z) (Z.le (0)) l )) (PreH35 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "area" ) )) # Int  |-> (width * currentHeight ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum)
  **  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "maximumArea" ) )) # Int  |-> (width * currentHeight ))
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ False ”
.

Definition maxAreaNLogN_safety_wit_30 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index < minimumIndex)) (PreH2 : ((width * currentHeight ) > maximumArea)) (PreH3 : (2 <= heightSize)) (PreH4 : (heightSize <= 100000)) (PreH5 : (((@Zlength Z) (l)) = heightSize)) (PreH6 : (1 <= k)) (PreH7 : (k < heightSize)) (PreH8 : (index = (Znth k sorted_i 0))) (PreH9 : (currentHeight = (Znth k sorted_h 0))) (PreH10 : (currentHeight = (Znth index l 0))) (PreH11 : (0 <= index)) (PreH12 : (index < heightSize)) (PreH13 : (0 <= minimumIndex)) (PreH14 : (minimumIndex <= maximumIndex)) (PreH15 : (maximumIndex < heightSize)) (PreH16 : (0 <= currentHeight)) (PreH17 : (currentHeight <= 10000)) (PreH18 : (0 <= distanceToMinimum)) (PreH19 : (distanceToMinimum <= 99999)) (PreH20 : (0 <= distanceToMaximum)) (PreH21 : (distanceToMaximum <= 99999)) (PreH22 : (distanceToMinimum = (minimumIndex - index ))) (PreH23 : (distanceToMaximum = (index - maximumIndex ))) (PreH24 : (distanceToMinimum <= width)) (PreH25 : (distanceToMaximum <= width)) (PreH26 : (width = distanceToMinimum)) (PreH27 : (0 <= width)) (PreH28 : (width <= 99999)) (PreH29 : (0 <= maximumArea)) (PreH30 : (maximumArea <= 999990000)) (PreH31 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH32 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH33 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH34 : ((@Forall Z) (Z.le (0)) l )) (PreH35 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "area" ) )) # Int  |-> (width * currentHeight ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum)
  **  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "maximumArea" ) )) # Int  |-> (width * currentHeight ))
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ False ”
.

Definition maxAreaNLogN_safety_wit_31 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index < minimumIndex)) (PreH2 : ((width * currentHeight ) > maximumArea)) (PreH3 : (2 <= heightSize)) (PreH4 : (heightSize <= 100000)) (PreH5 : (((@Zlength Z) (l)) = heightSize)) (PreH6 : (1 <= k)) (PreH7 : (k < heightSize)) (PreH8 : (index = (Znth k sorted_i 0))) (PreH9 : (currentHeight = (Znth k sorted_h 0))) (PreH10 : (currentHeight = (Znth index l 0))) (PreH11 : (0 <= index)) (PreH12 : (index < heightSize)) (PreH13 : (0 <= minimumIndex)) (PreH14 : (minimumIndex <= maximumIndex)) (PreH15 : (maximumIndex < heightSize)) (PreH16 : (0 <= currentHeight)) (PreH17 : (currentHeight <= 10000)) (PreH18 : (0 <= distanceToMinimum)) (PreH19 : (distanceToMinimum <= 99999)) (PreH20 : (0 <= distanceToMaximum)) (PreH21 : (distanceToMaximum <= 99999)) (PreH22 : (distanceToMinimum = (index - minimumIndex ))) (PreH23 : (distanceToMaximum = (maximumIndex - index ))) (PreH24 : (distanceToMinimum <= width)) (PreH25 : (distanceToMaximum <= width)) (PreH26 : (width = distanceToMaximum)) (PreH27 : (0 <= width)) (PreH28 : (width <= 99999)) (PreH29 : (0 <= maximumArea)) (PreH30 : (maximumArea <= 999990000)) (PreH31 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH32 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH33 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH34 : ((@Forall Z) (Z.le (0)) l )) (PreH35 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "area" ) )) # Int  |-> (width * currentHeight ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum)
  **  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "maximumArea" ) )) # Int  |-> (width * currentHeight ))
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ False ”
.

Definition maxAreaNLogN_safety_wit_32 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index < minimumIndex)) (PreH2 : ((width * currentHeight ) > maximumArea)) (PreH3 : (2 <= heightSize)) (PreH4 : (heightSize <= 100000)) (PreH5 : (((@Zlength Z) (l)) = heightSize)) (PreH6 : (1 <= k)) (PreH7 : (k < heightSize)) (PreH8 : (index = (Znth k sorted_i 0))) (PreH9 : (currentHeight = (Znth k sorted_h 0))) (PreH10 : (currentHeight = (Znth index l 0))) (PreH11 : (0 <= index)) (PreH12 : (index < heightSize)) (PreH13 : (0 <= minimumIndex)) (PreH14 : (minimumIndex <= maximumIndex)) (PreH15 : (maximumIndex < heightSize)) (PreH16 : (0 <= currentHeight)) (PreH17 : (currentHeight <= 10000)) (PreH18 : (0 <= distanceToMinimum)) (PreH19 : (distanceToMinimum <= 99999)) (PreH20 : (0 <= distanceToMaximum)) (PreH21 : (distanceToMaximum <= 99999)) (PreH22 : (distanceToMinimum = (index - minimumIndex ))) (PreH23 : (distanceToMaximum = (maximumIndex - index ))) (PreH24 : (distanceToMinimum <= width)) (PreH25 : (distanceToMaximum <= width)) (PreH26 : (width = distanceToMinimum)) (PreH27 : (0 <= width)) (PreH28 : (width <= 99999)) (PreH29 : (0 <= maximumArea)) (PreH30 : (maximumArea <= 999990000)) (PreH31 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH32 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH33 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH34 : ((@Forall Z) (Z.le (0)) l )) (PreH35 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "area" ) )) # Int  |-> (width * currentHeight ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum)
  **  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "maximumArea" ) )) # Int  |-> (width * currentHeight ))
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ False ”
.

Definition maxAreaNLogN_safety_wit_33 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index < minimumIndex)) (PreH2 : ((width * currentHeight ) > maximumArea)) (PreH3 : (2 <= heightSize)) (PreH4 : (heightSize <= 100000)) (PreH5 : (((@Zlength Z) (l)) = heightSize)) (PreH6 : (1 <= k)) (PreH7 : (k < heightSize)) (PreH8 : (index = (Znth k sorted_i 0))) (PreH9 : (currentHeight = (Znth k sorted_h 0))) (PreH10 : (currentHeight = (Znth index l 0))) (PreH11 : (0 <= index)) (PreH12 : (index < heightSize)) (PreH13 : (0 <= minimumIndex)) (PreH14 : (minimumIndex <= maximumIndex)) (PreH15 : (maximumIndex < heightSize)) (PreH16 : (0 <= currentHeight)) (PreH17 : (currentHeight <= 10000)) (PreH18 : (0 <= distanceToMinimum)) (PreH19 : (distanceToMinimum <= 99999)) (PreH20 : (0 <= distanceToMaximum)) (PreH21 : (distanceToMaximum <= 99999)) (PreH22 : (distanceToMinimum = (index - minimumIndex ))) (PreH23 : (distanceToMaximum = (index - maximumIndex ))) (PreH24 : (distanceToMinimum <= width)) (PreH25 : (distanceToMaximum <= width)) (PreH26 : (width = distanceToMaximum)) (PreH27 : (0 <= width)) (PreH28 : (width <= 99999)) (PreH29 : (0 <= maximumArea)) (PreH30 : (maximumArea <= 999990000)) (PreH31 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH32 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH33 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH34 : ((@Forall Z) (Z.le (0)) l )) (PreH35 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "area" ) )) # Int  |-> (width * currentHeight ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum)
  **  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "maximumArea" ) )) # Int  |-> (width * currentHeight ))
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ False ”
.

Definition maxAreaNLogN_safety_wit_34 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index < minimumIndex)) (PreH2 : ((width * currentHeight ) > maximumArea)) (PreH3 : (2 <= heightSize)) (PreH4 : (heightSize <= 100000)) (PreH5 : (((@Zlength Z) (l)) = heightSize)) (PreH6 : (1 <= k)) (PreH7 : (k < heightSize)) (PreH8 : (index = (Znth k sorted_i 0))) (PreH9 : (currentHeight = (Znth k sorted_h 0))) (PreH10 : (currentHeight = (Znth index l 0))) (PreH11 : (0 <= index)) (PreH12 : (index < heightSize)) (PreH13 : (0 <= minimumIndex)) (PreH14 : (minimumIndex <= maximumIndex)) (PreH15 : (maximumIndex < heightSize)) (PreH16 : (0 <= currentHeight)) (PreH17 : (currentHeight <= 10000)) (PreH18 : (0 <= distanceToMinimum)) (PreH19 : (distanceToMinimum <= 99999)) (PreH20 : (0 <= distanceToMaximum)) (PreH21 : (distanceToMaximum <= 99999)) (PreH22 : (distanceToMinimum = (index - minimumIndex ))) (PreH23 : (distanceToMaximum = (index - maximumIndex ))) (PreH24 : (distanceToMinimum <= width)) (PreH25 : (distanceToMaximum <= width)) (PreH26 : (width = distanceToMinimum)) (PreH27 : (0 <= width)) (PreH28 : (width <= 99999)) (PreH29 : (0 <= maximumArea)) (PreH30 : (maximumArea <= 999990000)) (PreH31 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH32 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH33 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH34 : ((@Forall Z) (Z.le (0)) l )) (PreH35 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "area" ) )) # Int  |-> (width * currentHeight ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum)
  **  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "maximumArea" ) )) # Int  |-> (width * currentHeight ))
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ False ”
.

Definition maxAreaNLogN_safety_wit_35 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index < minimumIndex)) (PreH2 : ((width * currentHeight ) <= maximumArea)) (PreH3 : (2 <= heightSize)) (PreH4 : (heightSize <= 100000)) (PreH5 : (((@Zlength Z) (l)) = heightSize)) (PreH6 : (1 <= k)) (PreH7 : (k < heightSize)) (PreH8 : (index = (Znth k sorted_i 0))) (PreH9 : (currentHeight = (Znth k sorted_h 0))) (PreH10 : (currentHeight = (Znth index l 0))) (PreH11 : (0 <= index)) (PreH12 : (index < heightSize)) (PreH13 : (0 <= minimumIndex)) (PreH14 : (minimumIndex <= maximumIndex)) (PreH15 : (maximumIndex < heightSize)) (PreH16 : (0 <= currentHeight)) (PreH17 : (currentHeight <= 10000)) (PreH18 : (0 <= distanceToMinimum)) (PreH19 : (distanceToMinimum <= 99999)) (PreH20 : (0 <= distanceToMaximum)) (PreH21 : (distanceToMaximum <= 99999)) (PreH22 : (distanceToMinimum = (minimumIndex - index ))) (PreH23 : (distanceToMaximum = (index - maximumIndex ))) (PreH24 : (distanceToMinimum <= width)) (PreH25 : (distanceToMaximum <= width)) (PreH26 : (width = distanceToMaximum)) (PreH27 : (0 <= width)) (PreH28 : (width <= 99999)) (PreH29 : (0 <= maximumArea)) (PreH30 : (maximumArea <= 999990000)) (PreH31 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH32 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH33 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH34 : ((@Forall Z) (Z.le (0)) l )) (PreH35 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "area" ) )) # Int  |-> (width * currentHeight ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum)
  **  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ False ”
.

Definition maxAreaNLogN_safety_wit_36 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index < minimumIndex)) (PreH2 : ((width * currentHeight ) <= maximumArea)) (PreH3 : (2 <= heightSize)) (PreH4 : (heightSize <= 100000)) (PreH5 : (((@Zlength Z) (l)) = heightSize)) (PreH6 : (1 <= k)) (PreH7 : (k < heightSize)) (PreH8 : (index = (Znth k sorted_i 0))) (PreH9 : (currentHeight = (Znth k sorted_h 0))) (PreH10 : (currentHeight = (Znth index l 0))) (PreH11 : (0 <= index)) (PreH12 : (index < heightSize)) (PreH13 : (0 <= minimumIndex)) (PreH14 : (minimumIndex <= maximumIndex)) (PreH15 : (maximumIndex < heightSize)) (PreH16 : (0 <= currentHeight)) (PreH17 : (currentHeight <= 10000)) (PreH18 : (0 <= distanceToMinimum)) (PreH19 : (distanceToMinimum <= 99999)) (PreH20 : (0 <= distanceToMaximum)) (PreH21 : (distanceToMaximum <= 99999)) (PreH22 : (distanceToMinimum = (minimumIndex - index ))) (PreH23 : (distanceToMaximum = (index - maximumIndex ))) (PreH24 : (distanceToMinimum <= width)) (PreH25 : (distanceToMaximum <= width)) (PreH26 : (width = distanceToMinimum)) (PreH27 : (0 <= width)) (PreH28 : (width <= 99999)) (PreH29 : (0 <= maximumArea)) (PreH30 : (maximumArea <= 999990000)) (PreH31 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH32 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH33 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH34 : ((@Forall Z) (Z.le (0)) l )) (PreH35 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "area" ) )) # Int  |-> (width * currentHeight ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum)
  **  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ False ”
.

Definition maxAreaNLogN_safety_wit_37 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index < minimumIndex)) (PreH2 : ((width * currentHeight ) <= maximumArea)) (PreH3 : (2 <= heightSize)) (PreH4 : (heightSize <= 100000)) (PreH5 : (((@Zlength Z) (l)) = heightSize)) (PreH6 : (1 <= k)) (PreH7 : (k < heightSize)) (PreH8 : (index = (Znth k sorted_i 0))) (PreH9 : (currentHeight = (Znth k sorted_h 0))) (PreH10 : (currentHeight = (Znth index l 0))) (PreH11 : (0 <= index)) (PreH12 : (index < heightSize)) (PreH13 : (0 <= minimumIndex)) (PreH14 : (minimumIndex <= maximumIndex)) (PreH15 : (maximumIndex < heightSize)) (PreH16 : (0 <= currentHeight)) (PreH17 : (currentHeight <= 10000)) (PreH18 : (0 <= distanceToMinimum)) (PreH19 : (distanceToMinimum <= 99999)) (PreH20 : (0 <= distanceToMaximum)) (PreH21 : (distanceToMaximum <= 99999)) (PreH22 : (distanceToMinimum = (index - minimumIndex ))) (PreH23 : (distanceToMaximum = (maximumIndex - index ))) (PreH24 : (distanceToMinimum <= width)) (PreH25 : (distanceToMaximum <= width)) (PreH26 : (width = distanceToMaximum)) (PreH27 : (0 <= width)) (PreH28 : (width <= 99999)) (PreH29 : (0 <= maximumArea)) (PreH30 : (maximumArea <= 999990000)) (PreH31 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH32 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH33 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH34 : ((@Forall Z) (Z.le (0)) l )) (PreH35 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "area" ) )) # Int  |-> (width * currentHeight ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum)
  **  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ False ”
.

Definition maxAreaNLogN_safety_wit_38 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index < minimumIndex)) (PreH2 : ((width * currentHeight ) <= maximumArea)) (PreH3 : (2 <= heightSize)) (PreH4 : (heightSize <= 100000)) (PreH5 : (((@Zlength Z) (l)) = heightSize)) (PreH6 : (1 <= k)) (PreH7 : (k < heightSize)) (PreH8 : (index = (Znth k sorted_i 0))) (PreH9 : (currentHeight = (Znth k sorted_h 0))) (PreH10 : (currentHeight = (Znth index l 0))) (PreH11 : (0 <= index)) (PreH12 : (index < heightSize)) (PreH13 : (0 <= minimumIndex)) (PreH14 : (minimumIndex <= maximumIndex)) (PreH15 : (maximumIndex < heightSize)) (PreH16 : (0 <= currentHeight)) (PreH17 : (currentHeight <= 10000)) (PreH18 : (0 <= distanceToMinimum)) (PreH19 : (distanceToMinimum <= 99999)) (PreH20 : (0 <= distanceToMaximum)) (PreH21 : (distanceToMaximum <= 99999)) (PreH22 : (distanceToMinimum = (index - minimumIndex ))) (PreH23 : (distanceToMaximum = (maximumIndex - index ))) (PreH24 : (distanceToMinimum <= width)) (PreH25 : (distanceToMaximum <= width)) (PreH26 : (width = distanceToMinimum)) (PreH27 : (0 <= width)) (PreH28 : (width <= 99999)) (PreH29 : (0 <= maximumArea)) (PreH30 : (maximumArea <= 999990000)) (PreH31 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH32 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH33 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH34 : ((@Forall Z) (Z.le (0)) l )) (PreH35 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "area" ) )) # Int  |-> (width * currentHeight ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum)
  **  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ False ”
.

Definition maxAreaNLogN_safety_wit_39 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index < minimumIndex)) (PreH2 : ((width * currentHeight ) <= maximumArea)) (PreH3 : (2 <= heightSize)) (PreH4 : (heightSize <= 100000)) (PreH5 : (((@Zlength Z) (l)) = heightSize)) (PreH6 : (1 <= k)) (PreH7 : (k < heightSize)) (PreH8 : (index = (Znth k sorted_i 0))) (PreH9 : (currentHeight = (Znth k sorted_h 0))) (PreH10 : (currentHeight = (Znth index l 0))) (PreH11 : (0 <= index)) (PreH12 : (index < heightSize)) (PreH13 : (0 <= minimumIndex)) (PreH14 : (minimumIndex <= maximumIndex)) (PreH15 : (maximumIndex < heightSize)) (PreH16 : (0 <= currentHeight)) (PreH17 : (currentHeight <= 10000)) (PreH18 : (0 <= distanceToMinimum)) (PreH19 : (distanceToMinimum <= 99999)) (PreH20 : (0 <= distanceToMaximum)) (PreH21 : (distanceToMaximum <= 99999)) (PreH22 : (distanceToMinimum = (index - minimumIndex ))) (PreH23 : (distanceToMaximum = (index - maximumIndex ))) (PreH24 : (distanceToMinimum <= width)) (PreH25 : (distanceToMaximum <= width)) (PreH26 : (width = distanceToMaximum)) (PreH27 : (0 <= width)) (PreH28 : (width <= 99999)) (PreH29 : (0 <= maximumArea)) (PreH30 : (maximumArea <= 999990000)) (PreH31 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH32 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH33 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH34 : ((@Forall Z) (Z.le (0)) l )) (PreH35 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "area" ) )) # Int  |-> (width * currentHeight ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum)
  **  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ False ”
.

Definition maxAreaNLogN_safety_wit_40 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index < minimumIndex)) (PreH2 : ((width * currentHeight ) <= maximumArea)) (PreH3 : (2 <= heightSize)) (PreH4 : (heightSize <= 100000)) (PreH5 : (((@Zlength Z) (l)) = heightSize)) (PreH6 : (1 <= k)) (PreH7 : (k < heightSize)) (PreH8 : (index = (Znth k sorted_i 0))) (PreH9 : (currentHeight = (Znth k sorted_h 0))) (PreH10 : (currentHeight = (Znth index l 0))) (PreH11 : (0 <= index)) (PreH12 : (index < heightSize)) (PreH13 : (0 <= minimumIndex)) (PreH14 : (minimumIndex <= maximumIndex)) (PreH15 : (maximumIndex < heightSize)) (PreH16 : (0 <= currentHeight)) (PreH17 : (currentHeight <= 10000)) (PreH18 : (0 <= distanceToMinimum)) (PreH19 : (distanceToMinimum <= 99999)) (PreH20 : (0 <= distanceToMaximum)) (PreH21 : (distanceToMaximum <= 99999)) (PreH22 : (distanceToMinimum = (index - minimumIndex ))) (PreH23 : (distanceToMaximum = (index - maximumIndex ))) (PreH24 : (distanceToMinimum <= width)) (PreH25 : (distanceToMaximum <= width)) (PreH26 : (width = distanceToMinimum)) (PreH27 : (0 <= width)) (PreH28 : (width <= 99999)) (PreH29 : (0 <= maximumArea)) (PreH30 : (maximumArea <= 999990000)) (PreH31 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH32 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH33 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH34 : ((@Forall Z) (Z.le (0)) l )) (PreH35 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "area" ) )) # Int  |-> (width * currentHeight ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum)
  **  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ False ”
.

Definition maxAreaNLogN_safety_wit_41 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index > maximumIndex)) (PreH2 : (distanceToMaximum = distanceToMaximum)) (PreH3 : (distanceToMinimum <= INT_MAX)) (PreH4 : (maximumIndex <= INT_MAX)) (PreH5 : (minimumIndex <= INT_MAX)) (PreH6 : (currentHeight <= INT_MAX)) (PreH7 : (index <= INT_MAX)) (PreH8 : (k <= INT_MAX)) (PreH9 : (heightSize <= INT_MAX)) (PreH10 : ((width * currentHeight ) <= INT_MAX)) (PreH11 : (distanceToMinimum >= INT_MIN)) (PreH12 : (maximumIndex >= INT_MIN)) (PreH13 : (minimumIndex >= INT_MIN)) (PreH14 : (currentHeight >= INT_MIN)) (PreH15 : (index >= INT_MIN)) (PreH16 : (k >= INT_MIN)) (PreH17 : (heightSize >= INT_MIN)) (PreH18 : ((width * currentHeight ) >= INT_MIN)) (PreH19 : (index < minimumIndex)) (PreH20 : ((width * currentHeight ) > maximumArea)) (PreH21 : (2 <= heightSize)) (PreH22 : (heightSize <= 100000)) (PreH23 : (((@Zlength Z) (l)) = heightSize)) (PreH24 : (1 <= k)) (PreH25 : (k < heightSize)) (PreH26 : (index = (Znth k sorted_i 0))) (PreH27 : (currentHeight = (Znth k sorted_h 0))) (PreH28 : (currentHeight = (Znth index l 0))) (PreH29 : (0 <= index)) (PreH30 : (index < heightSize)) (PreH31 : (0 <= minimumIndex)) (PreH32 : (minimumIndex <= maximumIndex)) (PreH33 : (maximumIndex < heightSize)) (PreH34 : (0 <= currentHeight)) (PreH35 : (currentHeight <= 10000)) (PreH36 : (0 <= distanceToMinimum)) (PreH37 : (distanceToMinimum <= 99999)) (PreH38 : (0 <= distanceToMaximum)) (PreH39 : (distanceToMaximum <= 99999)) (PreH40 : (distanceToMinimum = (minimumIndex - index ))) (PreH41 : (distanceToMaximum = (maximumIndex - index ))) (PreH42 : (distanceToMinimum <= width)) (PreH43 : (distanceToMaximum <= width)) (PreH44 : (width = distanceToMaximum)) (PreH45 : (0 <= width)) (PreH46 : (width <= 99999)) (PreH47 : (0 <= maximumArea)) (PreH48 : (maximumArea <= 999990000)) (PreH49 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH50 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH51 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH52 : ((@Forall Z) (Z.le (0)) l )) (PreH53 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum)
  **  ((( &( "width" ) )) # Int  |-> distanceToMaximum)
  **  ((( &( "area" ) )) # Int  |-> (width * currentHeight ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight)
  **  ((( &( "minimumIndex" ) )) # Int  |-> index)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum)
  **  ((( &( "maximumArea" ) )) # Int  |-> (width * currentHeight ))
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ False ”
.

Definition maxAreaNLogN_safety_wit_42 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index > maximumIndex)) (PreH2 : (distanceToMaximum = distanceToMaximum)) (PreH3 : (distanceToMinimum <= INT_MAX)) (PreH4 : (maximumIndex <= INT_MAX)) (PreH5 : (minimumIndex <= INT_MAX)) (PreH6 : (currentHeight <= INT_MAX)) (PreH7 : (index <= INT_MAX)) (PreH8 : (k <= INT_MAX)) (PreH9 : (heightSize <= INT_MAX)) (PreH10 : ((width * currentHeight ) <= INT_MAX)) (PreH11 : (distanceToMinimum >= INT_MIN)) (PreH12 : (maximumIndex >= INT_MIN)) (PreH13 : (minimumIndex >= INT_MIN)) (PreH14 : (currentHeight >= INT_MIN)) (PreH15 : (index >= INT_MIN)) (PreH16 : (k >= INT_MIN)) (PreH17 : (heightSize >= INT_MIN)) (PreH18 : ((width * currentHeight ) >= INT_MIN)) (PreH19 : (index < minimumIndex)) (PreH20 : ((width * currentHeight ) > maximumArea)) (PreH21 : (2 <= heightSize)) (PreH22 : (heightSize <= 100000)) (PreH23 : (((@Zlength Z) (l)) = heightSize)) (PreH24 : (1 <= k)) (PreH25 : (k < heightSize)) (PreH26 : (index = (Znth k sorted_i 0))) (PreH27 : (currentHeight = (Znth k sorted_h 0))) (PreH28 : (currentHeight = (Znth index l 0))) (PreH29 : (0 <= index)) (PreH30 : (index < heightSize)) (PreH31 : (0 <= minimumIndex)) (PreH32 : (minimumIndex <= maximumIndex)) (PreH33 : (maximumIndex < heightSize)) (PreH34 : (0 <= currentHeight)) (PreH35 : (currentHeight <= 10000)) (PreH36 : (0 <= distanceToMinimum)) (PreH37 : (distanceToMinimum <= 99999)) (PreH38 : (0 <= distanceToMaximum)) (PreH39 : (distanceToMaximum <= 99999)) (PreH40 : (distanceToMinimum = (minimumIndex - index ))) (PreH41 : (distanceToMaximum = (maximumIndex - index ))) (PreH42 : (distanceToMinimum <= width)) (PreH43 : (distanceToMaximum <= width)) (PreH44 : (width = distanceToMinimum)) (PreH45 : (0 <= width)) (PreH46 : (width <= 99999)) (PreH47 : (0 <= maximumArea)) (PreH48 : (maximumArea <= 999990000)) (PreH49 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH50 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH51 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH52 : ((@Forall Z) (Z.le (0)) l )) (PreH53 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum)
  **  ((( &( "width" ) )) # Int  |-> distanceToMaximum)
  **  ((( &( "area" ) )) # Int  |-> (width * currentHeight ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight)
  **  ((( &( "minimumIndex" ) )) # Int  |-> index)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum)
  **  ((( &( "maximumArea" ) )) # Int  |-> (width * currentHeight ))
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ False ”
.

Definition maxAreaNLogN_safety_wit_43 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index > maximumIndex)) (PreH2 : (distanceToMaximum = distanceToMaximum)) (PreH3 : (maximumArea <= INT_MAX)) (PreH4 : (distanceToMinimum <= INT_MAX)) (PreH5 : (maximumIndex <= INT_MAX)) (PreH6 : (minimumIndex <= INT_MAX)) (PreH7 : (currentHeight <= INT_MAX)) (PreH8 : (index <= INT_MAX)) (PreH9 : (k <= INT_MAX)) (PreH10 : (heightSize <= INT_MAX)) (PreH11 : ((width * currentHeight ) <= INT_MAX)) (PreH12 : (maximumArea >= INT_MIN)) (PreH13 : (distanceToMinimum >= INT_MIN)) (PreH14 : (maximumIndex >= INT_MIN)) (PreH15 : (minimumIndex >= INT_MIN)) (PreH16 : (currentHeight >= INT_MIN)) (PreH17 : (index >= INT_MIN)) (PreH18 : (k >= INT_MIN)) (PreH19 : (heightSize >= INT_MIN)) (PreH20 : ((width * currentHeight ) >= INT_MIN)) (PreH21 : (index < minimumIndex)) (PreH22 : ((width * currentHeight ) <= maximumArea)) (PreH23 : (2 <= heightSize)) (PreH24 : (heightSize <= 100000)) (PreH25 : (((@Zlength Z) (l)) = heightSize)) (PreH26 : (1 <= k)) (PreH27 : (k < heightSize)) (PreH28 : (index = (Znth k sorted_i 0))) (PreH29 : (currentHeight = (Znth k sorted_h 0))) (PreH30 : (currentHeight = (Znth index l 0))) (PreH31 : (0 <= index)) (PreH32 : (index < heightSize)) (PreH33 : (0 <= minimumIndex)) (PreH34 : (minimumIndex <= maximumIndex)) (PreH35 : (maximumIndex < heightSize)) (PreH36 : (0 <= currentHeight)) (PreH37 : (currentHeight <= 10000)) (PreH38 : (0 <= distanceToMinimum)) (PreH39 : (distanceToMinimum <= 99999)) (PreH40 : (0 <= distanceToMaximum)) (PreH41 : (distanceToMaximum <= 99999)) (PreH42 : (distanceToMinimum = (minimumIndex - index ))) (PreH43 : (distanceToMaximum = (maximumIndex - index ))) (PreH44 : (distanceToMinimum <= width)) (PreH45 : (distanceToMaximum <= width)) (PreH46 : (width = distanceToMaximum)) (PreH47 : (0 <= width)) (PreH48 : (width <= 99999)) (PreH49 : (0 <= maximumArea)) (PreH50 : (maximumArea <= 999990000)) (PreH51 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH52 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH53 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH54 : ((@Forall Z) (Z.le (0)) l )) (PreH55 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum)
  **  ((( &( "width" ) )) # Int  |-> distanceToMaximum)
  **  ((( &( "area" ) )) # Int  |-> (width * currentHeight ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight)
  **  ((( &( "minimumIndex" ) )) # Int  |-> index)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ False ”
.

Definition maxAreaNLogN_safety_wit_44 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index > maximumIndex)) (PreH2 : (distanceToMaximum = distanceToMaximum)) (PreH3 : (maximumArea <= INT_MAX)) (PreH4 : (distanceToMinimum <= INT_MAX)) (PreH5 : (maximumIndex <= INT_MAX)) (PreH6 : (minimumIndex <= INT_MAX)) (PreH7 : (currentHeight <= INT_MAX)) (PreH8 : (index <= INT_MAX)) (PreH9 : (k <= INT_MAX)) (PreH10 : (heightSize <= INT_MAX)) (PreH11 : ((width * currentHeight ) <= INT_MAX)) (PreH12 : (maximumArea >= INT_MIN)) (PreH13 : (distanceToMinimum >= INT_MIN)) (PreH14 : (maximumIndex >= INT_MIN)) (PreH15 : (minimumIndex >= INT_MIN)) (PreH16 : (currentHeight >= INT_MIN)) (PreH17 : (index >= INT_MIN)) (PreH18 : (k >= INT_MIN)) (PreH19 : (heightSize >= INT_MIN)) (PreH20 : ((width * currentHeight ) >= INT_MIN)) (PreH21 : (index < minimumIndex)) (PreH22 : ((width * currentHeight ) <= maximumArea)) (PreH23 : (2 <= heightSize)) (PreH24 : (heightSize <= 100000)) (PreH25 : (((@Zlength Z) (l)) = heightSize)) (PreH26 : (1 <= k)) (PreH27 : (k < heightSize)) (PreH28 : (index = (Znth k sorted_i 0))) (PreH29 : (currentHeight = (Znth k sorted_h 0))) (PreH30 : (currentHeight = (Znth index l 0))) (PreH31 : (0 <= index)) (PreH32 : (index < heightSize)) (PreH33 : (0 <= minimumIndex)) (PreH34 : (minimumIndex <= maximumIndex)) (PreH35 : (maximumIndex < heightSize)) (PreH36 : (0 <= currentHeight)) (PreH37 : (currentHeight <= 10000)) (PreH38 : (0 <= distanceToMinimum)) (PreH39 : (distanceToMinimum <= 99999)) (PreH40 : (0 <= distanceToMaximum)) (PreH41 : (distanceToMaximum <= 99999)) (PreH42 : (distanceToMinimum = (minimumIndex - index ))) (PreH43 : (distanceToMaximum = (maximumIndex - index ))) (PreH44 : (distanceToMinimum <= width)) (PreH45 : (distanceToMaximum <= width)) (PreH46 : (width = distanceToMinimum)) (PreH47 : (0 <= width)) (PreH48 : (width <= 99999)) (PreH49 : (0 <= maximumArea)) (PreH50 : (maximumArea <= 999990000)) (PreH51 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH52 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH53 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH54 : ((@Forall Z) (Z.le (0)) l )) (PreH55 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum)
  **  ((( &( "width" ) )) # Int  |-> distanceToMaximum)
  **  ((( &( "area" ) )) # Int  |-> (width * currentHeight ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight)
  **  ((( &( "minimumIndex" ) )) # Int  |-> index)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ False ”
.

Definition maxAreaNLogN_safety_wit_45 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index > maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index ))) (PreH24 : (distanceToMaximum = (maximumIndex - index ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "area" ) )) # Int  |-> (width * currentHeight ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum)
  **  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "maximumArea" ) )) # Int  |-> (width * currentHeight ))
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ False ”
.

Definition maxAreaNLogN_safety_wit_46 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index > maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index ))) (PreH24 : (distanceToMaximum = (maximumIndex - index ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "area" ) )) # Int  |-> (width * currentHeight ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum)
  **  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "maximumArea" ) )) # Int  |-> (width * currentHeight ))
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ False ”
.

Definition maxAreaNLogN_safety_wit_47 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index > maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index ))) (PreH24 : (distanceToMaximum = (index - maximumIndex ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "area" ) )) # Int  |-> (width * currentHeight ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum)
  **  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "maximumArea" ) )) # Int  |-> (width * currentHeight ))
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ False ”
.

Definition maxAreaNLogN_safety_wit_48 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index > maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index ))) (PreH24 : (distanceToMaximum = (index - maximumIndex ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "area" ) )) # Int  |-> (width * currentHeight ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum)
  **  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "maximumArea" ) )) # Int  |-> (width * currentHeight ))
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ False ”
.

Definition maxAreaNLogN_safety_wit_49 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index > maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex ))) (PreH24 : (distanceToMaximum = (maximumIndex - index ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "area" ) )) # Int  |-> (width * currentHeight ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum)
  **  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "maximumArea" ) )) # Int  |-> (width * currentHeight ))
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ False ”
.

Definition maxAreaNLogN_safety_wit_50 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index > maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex ))) (PreH24 : (distanceToMaximum = (maximumIndex - index ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "area" ) )) # Int  |-> (width * currentHeight ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum)
  **  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "maximumArea" ) )) # Int  |-> (width * currentHeight ))
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ False ”
.

Definition maxAreaNLogN_safety_wit_51 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index > maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index ))) (PreH24 : (distanceToMaximum = (maximumIndex - index ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "area" ) )) # Int  |-> (width * currentHeight ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum)
  **  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ False ”
.

Definition maxAreaNLogN_safety_wit_52 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index > maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index ))) (PreH24 : (distanceToMaximum = (maximumIndex - index ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "area" ) )) # Int  |-> (width * currentHeight ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum)
  **  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ False ”
.

Definition maxAreaNLogN_safety_wit_53 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index > maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index ))) (PreH24 : (distanceToMaximum = (index - maximumIndex ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "area" ) )) # Int  |-> (width * currentHeight ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum)
  **  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ False ”
.

Definition maxAreaNLogN_safety_wit_54 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index > maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index ))) (PreH24 : (distanceToMaximum = (index - maximumIndex ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "area" ) )) # Int  |-> (width * currentHeight ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum)
  **  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ False ”
.

Definition maxAreaNLogN_safety_wit_55 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index > maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex ))) (PreH24 : (distanceToMaximum = (maximumIndex - index ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "area" ) )) # Int  |-> (width * currentHeight ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum)
  **  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ False ”
.

Definition maxAreaNLogN_safety_wit_56 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index > maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex ))) (PreH24 : (distanceToMaximum = (maximumIndex - index ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "area" ) )) # Int  |-> (width * currentHeight ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum)
  **  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ False ”
.

Definition maxAreaNLogN_safety_wit_57 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (distanceToMinimum = distanceToMinimum)) (PreH2 : (distanceToMaximum <= INT_MAX)) (PreH3 : (maximumIndex <= INT_MAX)) (PreH4 : (minimumIndex <= INT_MAX)) (PreH5 : (currentHeight <= INT_MAX)) (PreH6 : (index <= INT_MAX)) (PreH7 : (k <= INT_MAX)) (PreH8 : (heightSize <= INT_MAX)) (PreH9 : ((width * currentHeight ) <= INT_MAX)) (PreH10 : (distanceToMaximum >= INT_MIN)) (PreH11 : (maximumIndex >= INT_MIN)) (PreH12 : (minimumIndex >= INT_MIN)) (PreH13 : (currentHeight >= INT_MIN)) (PreH14 : (index >= INT_MIN)) (PreH15 : (k >= INT_MIN)) (PreH16 : (heightSize >= INT_MIN)) (PreH17 : ((width * currentHeight ) >= INT_MIN)) (PreH18 : (index > maximumIndex)) (PreH19 : (index >= minimumIndex)) (PreH20 : ((width * currentHeight ) > maximumArea)) (PreH21 : (2 <= heightSize)) (PreH22 : (heightSize <= 100000)) (PreH23 : (((@Zlength Z) (l)) = heightSize)) (PreH24 : (1 <= k)) (PreH25 : (k < heightSize)) (PreH26 : (index = (Znth k sorted_i 0))) (PreH27 : (currentHeight = (Znth k sorted_h 0))) (PreH28 : (currentHeight = (Znth index l 0))) (PreH29 : (0 <= index)) (PreH30 : (index < heightSize)) (PreH31 : (0 <= minimumIndex)) (PreH32 : (minimumIndex <= maximumIndex)) (PreH33 : (maximumIndex < heightSize)) (PreH34 : (0 <= currentHeight)) (PreH35 : (currentHeight <= 10000)) (PreH36 : (0 <= distanceToMinimum)) (PreH37 : (distanceToMinimum <= 99999)) (PreH38 : (0 <= distanceToMaximum)) (PreH39 : (distanceToMaximum <= 99999)) (PreH40 : (distanceToMinimum = (index - minimumIndex ))) (PreH41 : (distanceToMaximum = (index - maximumIndex ))) (PreH42 : (distanceToMinimum <= width)) (PreH43 : (distanceToMaximum <= width)) (PreH44 : (width = distanceToMaximum)) (PreH45 : (0 <= width)) (PreH46 : (width <= 99999)) (PreH47 : (0 <= maximumArea)) (PreH48 : (maximumArea <= 999990000)) (PreH49 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH50 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH51 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH52 : ((@Forall Z) (Z.le (0)) l )) (PreH53 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> index)
  **  ((( &( "maximumArea" ) )) # Int  |-> (width * currentHeight ))
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition maxAreaNLogN_safety_wit_58 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (distanceToMinimum = distanceToMinimum)) (PreH2 : (distanceToMaximum <= INT_MAX)) (PreH3 : (maximumIndex <= INT_MAX)) (PreH4 : (minimumIndex <= INT_MAX)) (PreH5 : (currentHeight <= INT_MAX)) (PreH6 : (index <= INT_MAX)) (PreH7 : (k <= INT_MAX)) (PreH8 : (heightSize <= INT_MAX)) (PreH9 : ((width * currentHeight ) <= INT_MAX)) (PreH10 : (distanceToMaximum >= INT_MIN)) (PreH11 : (maximumIndex >= INT_MIN)) (PreH12 : (minimumIndex >= INT_MIN)) (PreH13 : (currentHeight >= INT_MIN)) (PreH14 : (index >= INT_MIN)) (PreH15 : (k >= INT_MIN)) (PreH16 : (heightSize >= INT_MIN)) (PreH17 : ((width * currentHeight ) >= INT_MIN)) (PreH18 : (index > maximumIndex)) (PreH19 : (index >= minimumIndex)) (PreH20 : ((width * currentHeight ) > maximumArea)) (PreH21 : (2 <= heightSize)) (PreH22 : (heightSize <= 100000)) (PreH23 : (((@Zlength Z) (l)) = heightSize)) (PreH24 : (1 <= k)) (PreH25 : (k < heightSize)) (PreH26 : (index = (Znth k sorted_i 0))) (PreH27 : (currentHeight = (Znth k sorted_h 0))) (PreH28 : (currentHeight = (Znth index l 0))) (PreH29 : (0 <= index)) (PreH30 : (index < heightSize)) (PreH31 : (0 <= minimumIndex)) (PreH32 : (minimumIndex <= maximumIndex)) (PreH33 : (maximumIndex < heightSize)) (PreH34 : (0 <= currentHeight)) (PreH35 : (currentHeight <= 10000)) (PreH36 : (0 <= distanceToMinimum)) (PreH37 : (distanceToMinimum <= 99999)) (PreH38 : (0 <= distanceToMaximum)) (PreH39 : (distanceToMaximum <= 99999)) (PreH40 : (distanceToMinimum = (index - minimumIndex ))) (PreH41 : (distanceToMaximum = (index - maximumIndex ))) (PreH42 : (distanceToMinimum <= width)) (PreH43 : (distanceToMaximum <= width)) (PreH44 : (width = distanceToMinimum)) (PreH45 : (0 <= width)) (PreH46 : (width <= 99999)) (PreH47 : (0 <= maximumArea)) (PreH48 : (maximumArea <= 999990000)) (PreH49 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH50 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH51 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH52 : ((@Forall Z) (Z.le (0)) l )) (PreH53 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> index)
  **  ((( &( "maximumArea" ) )) # Int  |-> (width * currentHeight ))
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition maxAreaNLogN_safety_wit_59 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (distanceToMinimum = distanceToMinimum)) (PreH2 : (maximumArea <= INT_MAX)) (PreH3 : (distanceToMaximum <= INT_MAX)) (PreH4 : (maximumIndex <= INT_MAX)) (PreH5 : (minimumIndex <= INT_MAX)) (PreH6 : (currentHeight <= INT_MAX)) (PreH7 : (index <= INT_MAX)) (PreH8 : (k <= INT_MAX)) (PreH9 : (heightSize <= INT_MAX)) (PreH10 : ((width * currentHeight ) <= INT_MAX)) (PreH11 : (maximumArea >= INT_MIN)) (PreH12 : (distanceToMaximum >= INT_MIN)) (PreH13 : (maximumIndex >= INT_MIN)) (PreH14 : (minimumIndex >= INT_MIN)) (PreH15 : (currentHeight >= INT_MIN)) (PreH16 : (index >= INT_MIN)) (PreH17 : (k >= INT_MIN)) (PreH18 : (heightSize >= INT_MIN)) (PreH19 : ((width * currentHeight ) >= INT_MIN)) (PreH20 : (index > maximumIndex)) (PreH21 : (index >= minimumIndex)) (PreH22 : ((width * currentHeight ) <= maximumArea)) (PreH23 : (2 <= heightSize)) (PreH24 : (heightSize <= 100000)) (PreH25 : (((@Zlength Z) (l)) = heightSize)) (PreH26 : (1 <= k)) (PreH27 : (k < heightSize)) (PreH28 : (index = (Znth k sorted_i 0))) (PreH29 : (currentHeight = (Znth k sorted_h 0))) (PreH30 : (currentHeight = (Znth index l 0))) (PreH31 : (0 <= index)) (PreH32 : (index < heightSize)) (PreH33 : (0 <= minimumIndex)) (PreH34 : (minimumIndex <= maximumIndex)) (PreH35 : (maximumIndex < heightSize)) (PreH36 : (0 <= currentHeight)) (PreH37 : (currentHeight <= 10000)) (PreH38 : (0 <= distanceToMinimum)) (PreH39 : (distanceToMinimum <= 99999)) (PreH40 : (0 <= distanceToMaximum)) (PreH41 : (distanceToMaximum <= 99999)) (PreH42 : (distanceToMinimum = (index - minimumIndex ))) (PreH43 : (distanceToMaximum = (index - maximumIndex ))) (PreH44 : (distanceToMinimum <= width)) (PreH45 : (distanceToMaximum <= width)) (PreH46 : (width = distanceToMaximum)) (PreH47 : (0 <= width)) (PreH48 : (width <= 99999)) (PreH49 : (0 <= maximumArea)) (PreH50 : (maximumArea <= 999990000)) (PreH51 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH52 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH53 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH54 : ((@Forall Z) (Z.le (0)) l )) (PreH55 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> index)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition maxAreaNLogN_safety_wit_60 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (distanceToMinimum = distanceToMinimum)) (PreH2 : (maximumArea <= INT_MAX)) (PreH3 : (distanceToMaximum <= INT_MAX)) (PreH4 : (maximumIndex <= INT_MAX)) (PreH5 : (minimumIndex <= INT_MAX)) (PreH6 : (currentHeight <= INT_MAX)) (PreH7 : (index <= INT_MAX)) (PreH8 : (k <= INT_MAX)) (PreH9 : (heightSize <= INT_MAX)) (PreH10 : ((width * currentHeight ) <= INT_MAX)) (PreH11 : (maximumArea >= INT_MIN)) (PreH12 : (distanceToMaximum >= INT_MIN)) (PreH13 : (maximumIndex >= INT_MIN)) (PreH14 : (minimumIndex >= INT_MIN)) (PreH15 : (currentHeight >= INT_MIN)) (PreH16 : (index >= INT_MIN)) (PreH17 : (k >= INT_MIN)) (PreH18 : (heightSize >= INT_MIN)) (PreH19 : ((width * currentHeight ) >= INT_MIN)) (PreH20 : (index > maximumIndex)) (PreH21 : (index >= minimumIndex)) (PreH22 : ((width * currentHeight ) <= maximumArea)) (PreH23 : (2 <= heightSize)) (PreH24 : (heightSize <= 100000)) (PreH25 : (((@Zlength Z) (l)) = heightSize)) (PreH26 : (1 <= k)) (PreH27 : (k < heightSize)) (PreH28 : (index = (Znth k sorted_i 0))) (PreH29 : (currentHeight = (Znth k sorted_h 0))) (PreH30 : (currentHeight = (Znth index l 0))) (PreH31 : (0 <= index)) (PreH32 : (index < heightSize)) (PreH33 : (0 <= minimumIndex)) (PreH34 : (minimumIndex <= maximumIndex)) (PreH35 : (maximumIndex < heightSize)) (PreH36 : (0 <= currentHeight)) (PreH37 : (currentHeight <= 10000)) (PreH38 : (0 <= distanceToMinimum)) (PreH39 : (distanceToMinimum <= 99999)) (PreH40 : (0 <= distanceToMaximum)) (PreH41 : (distanceToMaximum <= 99999)) (PreH42 : (distanceToMinimum = (index - minimumIndex ))) (PreH43 : (distanceToMaximum = (index - maximumIndex ))) (PreH44 : (distanceToMinimum <= width)) (PreH45 : (distanceToMaximum <= width)) (PreH46 : (width = distanceToMinimum)) (PreH47 : (0 <= width)) (PreH48 : (width <= 99999)) (PreH49 : (0 <= maximumArea)) (PreH50 : (maximumArea <= 999990000)) (PreH51 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH52 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH53 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH54 : ((@Forall Z) (Z.le (0)) l )) (PreH55 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> index)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition maxAreaNLogN_safety_wit_61 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (distanceToMaximum = distanceToMaximum)) (PreH3 : (distanceToMinimum <= INT_MAX)) (PreH4 : (maximumIndex <= INT_MAX)) (PreH5 : (minimumIndex <= INT_MAX)) (PreH6 : (currentHeight <= INT_MAX)) (PreH7 : (index <= INT_MAX)) (PreH8 : (k <= INT_MAX)) (PreH9 : (heightSize <= INT_MAX)) (PreH10 : ((width * currentHeight ) <= INT_MAX)) (PreH11 : (distanceToMinimum >= INT_MIN)) (PreH12 : (maximumIndex >= INT_MIN)) (PreH13 : (minimumIndex >= INT_MIN)) (PreH14 : (currentHeight >= INT_MIN)) (PreH15 : (index >= INT_MIN)) (PreH16 : (k >= INT_MIN)) (PreH17 : (heightSize >= INT_MIN)) (PreH18 : ((width * currentHeight ) >= INT_MIN)) (PreH19 : (index < minimumIndex)) (PreH20 : ((width * currentHeight ) > maximumArea)) (PreH21 : (2 <= heightSize)) (PreH22 : (heightSize <= 100000)) (PreH23 : (((@Zlength Z) (l)) = heightSize)) (PreH24 : (1 <= k)) (PreH25 : (k < heightSize)) (PreH26 : (index = (Znth k sorted_i 0))) (PreH27 : (currentHeight = (Znth k sorted_h 0))) (PreH28 : (currentHeight = (Znth index l 0))) (PreH29 : (0 <= index)) (PreH30 : (index < heightSize)) (PreH31 : (0 <= minimumIndex)) (PreH32 : (minimumIndex <= maximumIndex)) (PreH33 : (maximumIndex < heightSize)) (PreH34 : (0 <= currentHeight)) (PreH35 : (currentHeight <= 10000)) (PreH36 : (0 <= distanceToMinimum)) (PreH37 : (distanceToMinimum <= 99999)) (PreH38 : (0 <= distanceToMaximum)) (PreH39 : (distanceToMaximum <= 99999)) (PreH40 : (distanceToMinimum = (minimumIndex - index ))) (PreH41 : (distanceToMaximum = (maximumIndex - index ))) (PreH42 : (distanceToMinimum <= width)) (PreH43 : (distanceToMaximum <= width)) (PreH44 : (width = distanceToMaximum)) (PreH45 : (0 <= width)) (PreH46 : (width <= 99999)) (PreH47 : (0 <= maximumArea)) (PreH48 : (maximumArea <= 999990000)) (PreH49 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH50 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH51 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH52 : ((@Forall Z) (Z.le (0)) l )) (PreH53 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "minimumIndex" ) )) # Int  |-> index)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "maximumArea" ) )) # Int  |-> (width * currentHeight ))
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition maxAreaNLogN_safety_wit_62 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (distanceToMaximum = distanceToMaximum)) (PreH3 : (distanceToMinimum <= INT_MAX)) (PreH4 : (maximumIndex <= INT_MAX)) (PreH5 : (minimumIndex <= INT_MAX)) (PreH6 : (currentHeight <= INT_MAX)) (PreH7 : (index <= INT_MAX)) (PreH8 : (k <= INT_MAX)) (PreH9 : (heightSize <= INT_MAX)) (PreH10 : ((width * currentHeight ) <= INT_MAX)) (PreH11 : (distanceToMinimum >= INT_MIN)) (PreH12 : (maximumIndex >= INT_MIN)) (PreH13 : (minimumIndex >= INT_MIN)) (PreH14 : (currentHeight >= INT_MIN)) (PreH15 : (index >= INT_MIN)) (PreH16 : (k >= INT_MIN)) (PreH17 : (heightSize >= INT_MIN)) (PreH18 : ((width * currentHeight ) >= INT_MIN)) (PreH19 : (index < minimumIndex)) (PreH20 : ((width * currentHeight ) > maximumArea)) (PreH21 : (2 <= heightSize)) (PreH22 : (heightSize <= 100000)) (PreH23 : (((@Zlength Z) (l)) = heightSize)) (PreH24 : (1 <= k)) (PreH25 : (k < heightSize)) (PreH26 : (index = (Znth k sorted_i 0))) (PreH27 : (currentHeight = (Znth k sorted_h 0))) (PreH28 : (currentHeight = (Znth index l 0))) (PreH29 : (0 <= index)) (PreH30 : (index < heightSize)) (PreH31 : (0 <= minimumIndex)) (PreH32 : (minimumIndex <= maximumIndex)) (PreH33 : (maximumIndex < heightSize)) (PreH34 : (0 <= currentHeight)) (PreH35 : (currentHeight <= 10000)) (PreH36 : (0 <= distanceToMinimum)) (PreH37 : (distanceToMinimum <= 99999)) (PreH38 : (0 <= distanceToMaximum)) (PreH39 : (distanceToMaximum <= 99999)) (PreH40 : (distanceToMinimum = (minimumIndex - index ))) (PreH41 : (distanceToMaximum = (maximumIndex - index ))) (PreH42 : (distanceToMinimum <= width)) (PreH43 : (distanceToMaximum <= width)) (PreH44 : (width = distanceToMinimum)) (PreH45 : (0 <= width)) (PreH46 : (width <= 99999)) (PreH47 : (0 <= maximumArea)) (PreH48 : (maximumArea <= 999990000)) (PreH49 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH50 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH51 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH52 : ((@Forall Z) (Z.le (0)) l )) (PreH53 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "minimumIndex" ) )) # Int  |-> index)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "maximumArea" ) )) # Int  |-> (width * currentHeight ))
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition maxAreaNLogN_safety_wit_63 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (distanceToMaximum = distanceToMaximum)) (PreH3 : (maximumArea <= INT_MAX)) (PreH4 : (distanceToMinimum <= INT_MAX)) (PreH5 : (maximumIndex <= INT_MAX)) (PreH6 : (minimumIndex <= INT_MAX)) (PreH7 : (currentHeight <= INT_MAX)) (PreH8 : (index <= INT_MAX)) (PreH9 : (k <= INT_MAX)) (PreH10 : (heightSize <= INT_MAX)) (PreH11 : ((width * currentHeight ) <= INT_MAX)) (PreH12 : (maximumArea >= INT_MIN)) (PreH13 : (distanceToMinimum >= INT_MIN)) (PreH14 : (maximumIndex >= INT_MIN)) (PreH15 : (minimumIndex >= INT_MIN)) (PreH16 : (currentHeight >= INT_MIN)) (PreH17 : (index >= INT_MIN)) (PreH18 : (k >= INT_MIN)) (PreH19 : (heightSize >= INT_MIN)) (PreH20 : ((width * currentHeight ) >= INT_MIN)) (PreH21 : (index < minimumIndex)) (PreH22 : ((width * currentHeight ) <= maximumArea)) (PreH23 : (2 <= heightSize)) (PreH24 : (heightSize <= 100000)) (PreH25 : (((@Zlength Z) (l)) = heightSize)) (PreH26 : (1 <= k)) (PreH27 : (k < heightSize)) (PreH28 : (index = (Znth k sorted_i 0))) (PreH29 : (currentHeight = (Znth k sorted_h 0))) (PreH30 : (currentHeight = (Znth index l 0))) (PreH31 : (0 <= index)) (PreH32 : (index < heightSize)) (PreH33 : (0 <= minimumIndex)) (PreH34 : (minimumIndex <= maximumIndex)) (PreH35 : (maximumIndex < heightSize)) (PreH36 : (0 <= currentHeight)) (PreH37 : (currentHeight <= 10000)) (PreH38 : (0 <= distanceToMinimum)) (PreH39 : (distanceToMinimum <= 99999)) (PreH40 : (0 <= distanceToMaximum)) (PreH41 : (distanceToMaximum <= 99999)) (PreH42 : (distanceToMinimum = (minimumIndex - index ))) (PreH43 : (distanceToMaximum = (maximumIndex - index ))) (PreH44 : (distanceToMinimum <= width)) (PreH45 : (distanceToMaximum <= width)) (PreH46 : (width = distanceToMaximum)) (PreH47 : (0 <= width)) (PreH48 : (width <= 99999)) (PreH49 : (0 <= maximumArea)) (PreH50 : (maximumArea <= 999990000)) (PreH51 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH52 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH53 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH54 : ((@Forall Z) (Z.le (0)) l )) (PreH55 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "minimumIndex" ) )) # Int  |-> index)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition maxAreaNLogN_safety_wit_64 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (distanceToMaximum = distanceToMaximum)) (PreH3 : (maximumArea <= INT_MAX)) (PreH4 : (distanceToMinimum <= INT_MAX)) (PreH5 : (maximumIndex <= INT_MAX)) (PreH6 : (minimumIndex <= INT_MAX)) (PreH7 : (currentHeight <= INT_MAX)) (PreH8 : (index <= INT_MAX)) (PreH9 : (k <= INT_MAX)) (PreH10 : (heightSize <= INT_MAX)) (PreH11 : ((width * currentHeight ) <= INT_MAX)) (PreH12 : (maximumArea >= INT_MIN)) (PreH13 : (distanceToMinimum >= INT_MIN)) (PreH14 : (maximumIndex >= INT_MIN)) (PreH15 : (minimumIndex >= INT_MIN)) (PreH16 : (currentHeight >= INT_MIN)) (PreH17 : (index >= INT_MIN)) (PreH18 : (k >= INT_MIN)) (PreH19 : (heightSize >= INT_MIN)) (PreH20 : ((width * currentHeight ) >= INT_MIN)) (PreH21 : (index < minimumIndex)) (PreH22 : ((width * currentHeight ) <= maximumArea)) (PreH23 : (2 <= heightSize)) (PreH24 : (heightSize <= 100000)) (PreH25 : (((@Zlength Z) (l)) = heightSize)) (PreH26 : (1 <= k)) (PreH27 : (k < heightSize)) (PreH28 : (index = (Znth k sorted_i 0))) (PreH29 : (currentHeight = (Znth k sorted_h 0))) (PreH30 : (currentHeight = (Znth index l 0))) (PreH31 : (0 <= index)) (PreH32 : (index < heightSize)) (PreH33 : (0 <= minimumIndex)) (PreH34 : (minimumIndex <= maximumIndex)) (PreH35 : (maximumIndex < heightSize)) (PreH36 : (0 <= currentHeight)) (PreH37 : (currentHeight <= 10000)) (PreH38 : (0 <= distanceToMinimum)) (PreH39 : (distanceToMinimum <= 99999)) (PreH40 : (0 <= distanceToMaximum)) (PreH41 : (distanceToMaximum <= 99999)) (PreH42 : (distanceToMinimum = (minimumIndex - index ))) (PreH43 : (distanceToMaximum = (maximumIndex - index ))) (PreH44 : (distanceToMinimum <= width)) (PreH45 : (distanceToMaximum <= width)) (PreH46 : (width = distanceToMinimum)) (PreH47 : (0 <= width)) (PreH48 : (width <= 99999)) (PreH49 : (0 <= maximumArea)) (PreH50 : (maximumArea <= 999990000)) (PreH51 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH52 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH53 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH54 : ((@Forall Z) (Z.le (0)) l )) (PreH55 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "minimumIndex" ) )) # Int  |-> index)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition maxAreaNLogN_safety_wit_65 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index ))) (PreH24 : (distanceToMaximum = (maximumIndex - index ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "maximumArea" ) )) # Int  |-> (width * currentHeight ))
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition maxAreaNLogN_safety_wit_66 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index ))) (PreH24 : (distanceToMaximum = (maximumIndex - index ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "maximumArea" ) )) # Int  |-> (width * currentHeight ))
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition maxAreaNLogN_safety_wit_67 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index ))) (PreH24 : (distanceToMaximum = (index - maximumIndex ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "maximumArea" ) )) # Int  |-> (width * currentHeight ))
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition maxAreaNLogN_safety_wit_68 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index ))) (PreH24 : (distanceToMaximum = (index - maximumIndex ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "maximumArea" ) )) # Int  |-> (width * currentHeight ))
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition maxAreaNLogN_safety_wit_69 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex ))) (PreH24 : (distanceToMaximum = (maximumIndex - index ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "maximumArea" ) )) # Int  |-> (width * currentHeight ))
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition maxAreaNLogN_safety_wit_70 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex ))) (PreH24 : (distanceToMaximum = (maximumIndex - index ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "maximumArea" ) )) # Int  |-> (width * currentHeight ))
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition maxAreaNLogN_safety_wit_71 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex ))) (PreH24 : (distanceToMaximum = (index - maximumIndex ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "maximumArea" ) )) # Int  |-> (width * currentHeight ))
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition maxAreaNLogN_safety_wit_72 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex ))) (PreH24 : (distanceToMaximum = (index - maximumIndex ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "maximumArea" ) )) # Int  |-> (width * currentHeight ))
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition maxAreaNLogN_safety_wit_73 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index ))) (PreH24 : (distanceToMaximum = (maximumIndex - index ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition maxAreaNLogN_safety_wit_74 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index ))) (PreH24 : (distanceToMaximum = (maximumIndex - index ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition maxAreaNLogN_safety_wit_75 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index ))) (PreH24 : (distanceToMaximum = (index - maximumIndex ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition maxAreaNLogN_safety_wit_76 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index ))) (PreH24 : (distanceToMaximum = (index - maximumIndex ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition maxAreaNLogN_safety_wit_77 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex ))) (PreH24 : (distanceToMaximum = (maximumIndex - index ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition maxAreaNLogN_safety_wit_78 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex ))) (PreH24 : (distanceToMaximum = (maximumIndex - index ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition maxAreaNLogN_safety_wit_79 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex ))) (PreH24 : (distanceToMaximum = (index - maximumIndex ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition maxAreaNLogN_safety_wit_80 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex ))) (PreH24 : (distanceToMaximum = (index - maximumIndex ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition maxAreaNLogN_entail_wit_1 :=
(
forall (l: (@list Z)) (height: Z) (heightSize: Z)  (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Z) (l)) = heightSize)) (PreH4 : ((@Forall Z) (Z.le (0)) l )) (PreH5 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.undef_full ( &( "bufferIndex" ) ) 100000 )
  **  (IntArray.undef_full ( &( "bufferHeight" ) ) 100000 )
  **  (IntArray.undef_full ( &( "workIndex" ) ) 100000 )
  **  (IntArray.undef_full ( &( "workHeight" ) ) 100000 )
  **  (IntArray.full height heightSize l )
|--
  EX (work_h: (@list Z))  (work_i: (@list Z))  (buffer_h: (@list Z))  (buffer_i: (@list Z)) ,
  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= heightSize) ”
  &&  “ (((@Zlength Z) (work_h)) = 0) ”
  &&  “ (((@Zlength Z) (work_i)) = 0) ”
  &&  “ (((@Zlength Z) (buffer_h)) = 0) ”
  &&  “ (((@Zlength Z) (buffer_i)) = 0) ”
  &&  “ (WorkspacePrefixNLogN l work_h work_i 0 ) ”
  &&  “ (WorkspacePrefixNLogN l buffer_h buffer_i 0 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) 0 work_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) 0 heightSize )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) 0 work_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) 0 heightSize )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) 0 buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) 0 heightSize )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) 0 buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) 0 heightSize )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
) \/
(
forall (l: (@list Z)) (heightSize: Z)  (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Z) (l)) = heightSize)) (PreH4 : ((@Forall Z) (Z.le (0)) l )) (PreH5 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.undef_full ( &( "bufferIndex" ) ) 100000 )
  **  (IntArray.undef_full ( &( "bufferHeight" ) ) 100000 )
  **  (IntArray.undef_full ( &( "workIndex" ) ) 100000 )
  **  (IntArray.undef_full ( &( "workHeight" ) ) 100000 )
|--
  “ (WorkspacePrefixNLogN l (@nil Z) (@nil Z) 0 ) ”
  &&  “ (WorkspacePrefixNLogN l (@nil Z) (@nil Z) 0 ) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = 0) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = 0) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = 0) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = 0) ”
  &&  (IntArray.undef_seg ( &( "workHeight" ) ) 0 heightSize )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) 0 heightSize )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) 0 heightSize )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) 0 heightSize )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
).

Definition maxAreaNLogN_entail_wit_1_split_goal_1 :=
forall (l: (@list Z)) (heightSize: Z)  (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Z) (l)) = heightSize)) (PreH4 : ((@Forall Z) (Z.le (0)) l )) (PreH5 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.undef_full ( &( "bufferIndex" ) ) 100000 )
  **  (IntArray.undef_full ( &( "bufferHeight" ) ) 100000 )
  **  (IntArray.undef_full ( &( "workIndex" ) ) 100000 )
  **  (IntArray.undef_full ( &( "workHeight" ) ) 100000 )
|--
  “ (WorkspacePrefixNLogN l (@nil Z) (@nil Z) 0 ) ”
.

Definition maxAreaNLogN_entail_wit_1_split_goal_2 :=
forall (l: (@list Z)) (heightSize: Z)  (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Z) (l)) = heightSize)) (PreH4 : ((@Forall Z) (Z.le (0)) l )) (PreH5 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.undef_full ( &( "bufferIndex" ) ) 100000 )
  **  (IntArray.undef_full ( &( "bufferHeight" ) ) 100000 )
  **  (IntArray.undef_full ( &( "workIndex" ) ) 100000 )
  **  (IntArray.undef_full ( &( "workHeight" ) ) 100000 )
|--
  “ (WorkspacePrefixNLogN l (@nil Z) (@nil Z) 0 ) ”
.

Definition maxAreaNLogN_entail_wit_1_split_goal_3 :=
forall (l: (@list Z)) (heightSize: Z)  (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Z) (l)) = heightSize)) (PreH4 : ((@Forall Z) (Z.le (0)) l )) (PreH5 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.undef_full ( &( "bufferIndex" ) ) 100000 )
  **  (IntArray.undef_full ( &( "bufferHeight" ) ) 100000 )
  **  (IntArray.undef_full ( &( "workIndex" ) ) 100000 )
  **  (IntArray.undef_full ( &( "workHeight" ) ) 100000 )
|--
  “ (((@Zlength Z) ((@nil Z))) = 0) ”
.

Definition maxAreaNLogN_entail_wit_1_split_goal_4 :=
forall (l: (@list Z)) (heightSize: Z)  (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Z) (l)) = heightSize)) (PreH4 : ((@Forall Z) (Z.le (0)) l )) (PreH5 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.undef_full ( &( "bufferIndex" ) ) 100000 )
  **  (IntArray.undef_full ( &( "bufferHeight" ) ) 100000 )
  **  (IntArray.undef_full ( &( "workIndex" ) ) 100000 )
  **  (IntArray.undef_full ( &( "workHeight" ) ) 100000 )
|--
  “ (((@Zlength Z) ((@nil Z))) = 0) ”
.

Definition maxAreaNLogN_entail_wit_1_split_goal_5 :=
forall (l: (@list Z)) (heightSize: Z)  (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Z) (l)) = heightSize)) (PreH4 : ((@Forall Z) (Z.le (0)) l )) (PreH5 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.undef_full ( &( "bufferIndex" ) ) 100000 )
  **  (IntArray.undef_full ( &( "bufferHeight" ) ) 100000 )
  **  (IntArray.undef_full ( &( "workIndex" ) ) 100000 )
  **  (IntArray.undef_full ( &( "workHeight" ) ) 100000 )
|--
  “ (((@Zlength Z) ((@nil Z))) = 0) ”
.

Definition maxAreaNLogN_entail_wit_1_split_goal_6 :=
forall (l: (@list Z)) (heightSize: Z)  (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Z) (l)) = heightSize)) (PreH4 : ((@Forall Z) (Z.le (0)) l )) (PreH5 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.undef_full ( &( "bufferIndex" ) ) 100000 )
  **  (IntArray.undef_full ( &( "bufferHeight" ) ) 100000 )
  **  (IntArray.undef_full ( &( "workIndex" ) ) 100000 )
  **  (IntArray.undef_full ( &( "workHeight" ) ) 100000 )
|--
  “ (((@Zlength Z) ((@nil Z))) = 0) ”
.

Definition maxAreaNLogN_entail_wit_1_split_goal_spatial :=
forall (l: (@list Z)) (heightSize: Z)  (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Z) (l)) = heightSize)) (PreH4 : ((@Forall Z) (Z.le (0)) l )) (PreH5 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.undef_full ( &( "bufferIndex" ) ) 100000 )
  **  (IntArray.undef_full ( &( "bufferHeight" ) ) 100000 )
  **  (IntArray.undef_full ( &( "workIndex" ) ) 100000 )
  **  (IntArray.undef_full ( &( "workHeight" ) ) 100000 )
|--
  (IntArray.undef_seg ( &( "workHeight" ) ) 0 heightSize )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) 0 heightSize )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) 0 heightSize )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) 0 heightSize )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
.

Definition maxAreaNLogN_entail_wit_2 :=
(
forall (l: (@list Z)) (height: Z) (heightSize: Z) (work_h: (@list Z)) (work_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z)  (PreH1 : (k < heightSize)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = heightSize)) (PreH5 : (0 <= k)) (PreH6 : (k <= heightSize)) (PreH7 : (((@Zlength Z) (work_h)) = k)) (PreH8 : (((@Zlength Z) (work_i)) = k)) (PreH9 : (((@Zlength Z) (buffer_h)) = k)) (PreH10 : (((@Zlength Z) (buffer_i)) = k)) (PreH11 : (WorkspacePrefixNLogN l work_h work_i k )) (PreH12 : (WorkspacePrefixNLogN l buffer_h buffer_i k )) (PreH13 : ((@Forall Z) (Z.le (0)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full ( &( "bufferIndex" ) ) (k + 1 ) ((@app Z) (buffer_i) (((@cons Z) (k) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) (k + 1 ) heightSize )
  **  (IntArray.full ( &( "bufferHeight" ) ) (k + 1 ) ((@app Z) (buffer_h) (((@cons Z) ((Znth k l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) (k + 1 ) heightSize )
  **  (IntArray.full ( &( "workIndex" ) ) (k + 1 ) ((@app Z) (work_i) (((@cons Z) (k) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) (k + 1 ) heightSize )
  **  (IntArray.full ( &( "workHeight" ) ) (k + 1 ) ((@app Z) (work_h) (((@cons Z) ((Znth k l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) (k + 1 ) heightSize )
  **  (IntArray.full height heightSize l )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  EX (work_h_2: (@list Z))  (work_i_2: (@list Z))  (buffer_h_2: (@list Z))  (buffer_i_2: (@list Z)) ,
  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (0 <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= heightSize) ”
  &&  “ (((@Zlength Z) (work_h_2)) = (k + 1 )) ”
  &&  “ (((@Zlength Z) (work_i_2)) = (k + 1 )) ”
  &&  “ (((@Zlength Z) (buffer_h_2)) = (k + 1 )) ”
  &&  “ (((@Zlength Z) (buffer_i_2)) = (k + 1 )) ”
  &&  “ (WorkspacePrefixNLogN l work_h_2 work_i_2 (k + 1 ) ) ”
  &&  “ (WorkspacePrefixNLogN l buffer_h_2 buffer_i_2 (k + 1 ) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) (k + 1 ) work_h_2 )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) (k + 1 ) heightSize )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) (k + 1 ) work_i_2 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) (k + 1 ) heightSize )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) (k + 1 ) buffer_h_2 )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) (k + 1 ) heightSize )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) (k + 1 ) buffer_i_2 )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) (k + 1 ) heightSize )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
) \/
(
forall (l: (@list Z)) (heightSize: Z) (work_h: (@list Z)) (work_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z)  (PreH1 : (k < heightSize)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = heightSize)) (PreH5 : (0 <= k)) (PreH6 : (k <= heightSize)) (PreH7 : (((@Zlength Z) (work_h)) = k)) (PreH8 : (((@Zlength Z) (work_i)) = k)) (PreH9 : (((@Zlength Z) (buffer_h)) = k)) (PreH10 : (((@Zlength Z) (buffer_i)) = k)) (PreH11 : (WorkspacePrefixNLogN l work_h work_i k )) (PreH12 : (WorkspacePrefixNLogN l buffer_h buffer_i k )) (PreH13 : ((@Forall Z) (Z.le (0)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  TT && emp 
|--
  “ (WorkspacePrefixNLogN l ((@app Z) (buffer_h) (((@cons Z) ((Znth k l 0)) ((@nil Z))))) ((@app Z) (buffer_i) (((@cons Z) (k) ((@nil Z))))) (k + 1 ) ) ”
  &&  “ (WorkspacePrefixNLogN l ((@app Z) (work_h) (((@cons Z) ((Znth k l 0)) ((@nil Z))))) ((@app Z) (work_i) (((@cons Z) (k) ((@nil Z))))) (k + 1 ) ) ”
  &&  “ (((@Zlength Z) (((@app Z) (buffer_i) (((@cons Z) (k) ((@nil Z))))))) = (k + 1 )) ”
  &&  “ (((@Zlength Z) (((@app Z) (buffer_h) (((@cons Z) ((Znth k l 0)) ((@nil Z))))))) = (k + 1 )) ”
  &&  “ (((@Zlength Z) (((@app Z) (work_i) (((@cons Z) (k) ((@nil Z))))))) = (k + 1 )) ”
  &&  “ (((@Zlength Z) (((@app Z) (work_h) (((@cons Z) ((Znth k l 0)) ((@nil Z))))))) = (k + 1 )) ”
  &&  emp
).

Definition maxAreaNLogN_entail_wit_2_split_goal_1 :=
forall (l: (@list Z)) (heightSize: Z) (work_h: (@list Z)) (work_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z)  (PreH1 : (k < heightSize)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = heightSize)) (PreH5 : (0 <= k)) (PreH6 : (k <= heightSize)) (PreH7 : (((@Zlength Z) (work_h)) = k)) (PreH8 : (((@Zlength Z) (work_i)) = k)) (PreH9 : (((@Zlength Z) (buffer_h)) = k)) (PreH10 : (((@Zlength Z) (buffer_i)) = k)) (PreH11 : (WorkspacePrefixNLogN l work_h work_i k )) (PreH12 : (WorkspacePrefixNLogN l buffer_h buffer_i k )) (PreH13 : ((@Forall Z) (Z.le (0)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  (WorkspacePrefixNLogN l ((@app Z) (buffer_h) (((@cons Z) ((Znth k l 0)) ((@nil Z))))) ((@app Z) (buffer_i) (((@cons Z) (k) ((@nil Z))))) (k + 1 ) )
.

Definition maxAreaNLogN_entail_wit_2_split_goal_2 :=
forall (l: (@list Z)) (heightSize: Z) (work_h: (@list Z)) (work_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z)  (PreH1 : (k < heightSize)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = heightSize)) (PreH5 : (0 <= k)) (PreH6 : (k <= heightSize)) (PreH7 : (((@Zlength Z) (work_h)) = k)) (PreH8 : (((@Zlength Z) (work_i)) = k)) (PreH9 : (((@Zlength Z) (buffer_h)) = k)) (PreH10 : (((@Zlength Z) (buffer_i)) = k)) (PreH11 : (WorkspacePrefixNLogN l work_h work_i k )) (PreH12 : (WorkspacePrefixNLogN l buffer_h buffer_i k )) (PreH13 : ((@Forall Z) (Z.le (0)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  (WorkspacePrefixNLogN l ((@app Z) (work_h) (((@cons Z) ((Znth k l 0)) ((@nil Z))))) ((@app Z) (work_i) (((@cons Z) (k) ((@nil Z))))) (k + 1 ) )
.

Definition maxAreaNLogN_entail_wit_2_split_goal_3 :=
forall (l: (@list Z)) (heightSize: Z) (work_h: (@list Z)) (work_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z)  (PreH1 : (k < heightSize)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = heightSize)) (PreH5 : (0 <= k)) (PreH6 : (k <= heightSize)) (PreH7 : (((@Zlength Z) (work_h)) = k)) (PreH8 : (((@Zlength Z) (work_i)) = k)) (PreH9 : (((@Zlength Z) (buffer_h)) = k)) (PreH10 : (((@Zlength Z) (buffer_i)) = k)) (PreH11 : (WorkspacePrefixNLogN l work_h work_i k )) (PreH12 : (WorkspacePrefixNLogN l buffer_h buffer_i k )) (PreH13 : ((@Forall Z) (Z.le (0)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  (((@Zlength Z) (((@app Z) (buffer_i) (((@cons Z) (k) ((@nil Z))))))) = (k + 1 ))
.

Definition maxAreaNLogN_entail_wit_2_split_goal_4 :=
forall (l: (@list Z)) (heightSize: Z) (work_h: (@list Z)) (work_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z)  (PreH1 : (k < heightSize)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = heightSize)) (PreH5 : (0 <= k)) (PreH6 : (k <= heightSize)) (PreH7 : (((@Zlength Z) (work_h)) = k)) (PreH8 : (((@Zlength Z) (work_i)) = k)) (PreH9 : (((@Zlength Z) (buffer_h)) = k)) (PreH10 : (((@Zlength Z) (buffer_i)) = k)) (PreH11 : (WorkspacePrefixNLogN l work_h work_i k )) (PreH12 : (WorkspacePrefixNLogN l buffer_h buffer_i k )) (PreH13 : ((@Forall Z) (Z.le (0)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  (((@Zlength Z) (((@app Z) (buffer_h) (((@cons Z) ((Znth k l 0)) ((@nil Z))))))) = (k + 1 ))
.

Definition maxAreaNLogN_entail_wit_2_split_goal_5 :=
forall (l: (@list Z)) (heightSize: Z) (work_h: (@list Z)) (work_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z)  (PreH1 : (k < heightSize)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = heightSize)) (PreH5 : (0 <= k)) (PreH6 : (k <= heightSize)) (PreH7 : (((@Zlength Z) (work_h)) = k)) (PreH8 : (((@Zlength Z) (work_i)) = k)) (PreH9 : (((@Zlength Z) (buffer_h)) = k)) (PreH10 : (((@Zlength Z) (buffer_i)) = k)) (PreH11 : (WorkspacePrefixNLogN l work_h work_i k )) (PreH12 : (WorkspacePrefixNLogN l buffer_h buffer_i k )) (PreH13 : ((@Forall Z) (Z.le (0)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  (((@Zlength Z) (((@app Z) (work_i) (((@cons Z) (k) ((@nil Z))))))) = (k + 1 ))
.

Definition maxAreaNLogN_entail_wit_2_split_goal_6 :=
forall (l: (@list Z)) (heightSize: Z) (work_h: (@list Z)) (work_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z)  (PreH1 : (k < heightSize)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = heightSize)) (PreH5 : (0 <= k)) (PreH6 : (k <= heightSize)) (PreH7 : (((@Zlength Z) (work_h)) = k)) (PreH8 : (((@Zlength Z) (work_i)) = k)) (PreH9 : (((@Zlength Z) (buffer_h)) = k)) (PreH10 : (((@Zlength Z) (buffer_i)) = k)) (PreH11 : (WorkspacePrefixNLogN l work_h work_i k )) (PreH12 : (WorkspacePrefixNLogN l buffer_h buffer_i k )) (PreH13 : ((@Forall Z) (Z.le (0)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  (((@Zlength Z) (((@app Z) (work_h) (((@cons Z) ((Znth k l 0)) ((@nil Z))))))) = (k + 1 ))
.

Definition maxAreaNLogN_entail_wit_3 :=
(
forall (l: (@list Z)) (height: Z) (heightSize: Z) (work_h: (@list Z)) (work_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z)  (PreH1 : (k >= heightSize)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = heightSize)) (PreH5 : (0 <= k)) (PreH6 : (k <= heightSize)) (PreH7 : (((@Zlength Z) (work_h)) = k)) (PreH8 : (((@Zlength Z) (work_i)) = k)) (PreH9 : (((@Zlength Z) (buffer_h)) = k)) (PreH10 : (((@Zlength Z) (buffer_i)) = k)) (PreH11 : (WorkspacePrefixNLogN l work_h work_i k )) (PreH12 : (WorkspacePrefixNLogN l buffer_h buffer_i k )) (PreH13 : ((@Forall Z) (Z.le (0)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) k work_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) k heightSize )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) k work_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) k heightSize )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) k buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) k heightSize )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) k buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) k heightSize )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  EX (work0_h: (@list Z))  (work0_i: (@list Z))  (buffer0_h: (@list Z))  (buffer0_i: (@list Z)) ,
  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (((@Zlength Z) (work0_h)) = heightSize) ”
  &&  “ (((@Zlength Z) (work0_i)) = heightSize) ”
  &&  “ (((@Zlength Z) (buffer0_h)) = heightSize) ”
  &&  “ (((@Zlength Z) (buffer0_i)) = heightSize) ”
  &&  “ (WorkspacePrefixNLogN l work0_h work0_i heightSize ) ”
  &&  “ (WorkspacePrefixNLogN l buffer0_h buffer0_i heightSize ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full height heightSize l )
  **  (IntArray.full (( &( "workHeight" ) ) + (0 * sizeof(INT))) heightSize work0_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full (( &( "workIndex" ) ) + (0 * sizeof(INT))) heightSize work0_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full (( &( "bufferHeight" ) ) + (0 * sizeof(INT))) heightSize buffer0_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full (( &( "bufferIndex" ) ) + (0 * sizeof(INT))) heightSize buffer0_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
) \/
(
forall (l: (@list Z)) (heightSize: Z) (work_h: (@list Z)) (work_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z)  (PreH1 : (k >= heightSize)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = heightSize)) (PreH5 : (0 <= k)) (PreH6 : (k <= heightSize)) (PreH7 : (((@Zlength Z) (work_h)) = k)) (PreH8 : (((@Zlength Z) (work_i)) = k)) (PreH9 : (((@Zlength Z) (buffer_h)) = k)) (PreH10 : (((@Zlength Z) (buffer_i)) = k)) (PreH11 : (WorkspacePrefixNLogN l work_h work_i k )) (PreH12 : (WorkspacePrefixNLogN l buffer_h buffer_i k )) (PreH13 : ((@Forall Z) (Z.le (0)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full ( &( "workHeight" ) ) k work_h )
  **  (IntArray.full ( &( "workIndex" ) ) k work_i )
  **  (IntArray.full ( &( "bufferHeight" ) ) k buffer_h )
  **  (IntArray.full ( &( "bufferIndex" ) ) k buffer_i )
|--
  EX (work0_h: (@list Z))  (work0_i: (@list Z))  (buffer0_h: (@list Z))  (buffer0_i: (@list Z)) ,
  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (((@Zlength Z) (work0_h)) = heightSize) ”
  &&  “ (((@Zlength Z) (work0_i)) = heightSize) ”
  &&  “ (((@Zlength Z) (buffer0_h)) = heightSize) ”
  &&  “ (((@Zlength Z) (buffer0_i)) = heightSize) ”
  &&  “ (WorkspacePrefixNLogN l work0_h work0_i heightSize ) ”
  &&  “ (WorkspacePrefixNLogN l buffer0_h buffer0_i heightSize ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full (( &( "workHeight" ) ) + (0 * sizeof(INT))) heightSize work0_h )
  **  (IntArray.full (( &( "workIndex" ) ) + (0 * sizeof(INT))) heightSize work0_i )
  **  (IntArray.full (( &( "bufferHeight" ) ) + (0 * sizeof(INT))) heightSize buffer0_h )
  **  (IntArray.full (( &( "bufferIndex" ) ) + (0 * sizeof(INT))) heightSize buffer0_i )
).

Definition maxAreaNLogN_entail_wit_4 :=
(
forall (l: (@list Z)) (height: Z) (heightSize: Z) (work0_h: (@list Z)) (work0_i: (@list Z)) (buffer0_h: (@list Z)) (buffer0_i: (@list Z)) (work_h: (@list Z)) (work_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z))  (PreH1 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_h work_i 0 heightSize )) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = heightSize)) (PreH5 : (((@Zlength Z) (work0_h)) = heightSize)) (PreH6 : (((@Zlength Z) (work0_i)) = heightSize)) (PreH7 : (((@Zlength Z) (buffer0_h)) = heightSize)) (PreH8 : (((@Zlength Z) (buffer0_i)) = heightSize)) (PreH9 : (WorkspacePrefixNLogN l work0_h work0_i heightSize )) (PreH10 : (WorkspacePrefixNLogN l buffer0_h buffer0_i heightSize )) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full (( &( "workHeight" ) ) + (0 * sizeof(INT))) heightSize work_h )
  **  (IntArray.full (( &( "workIndex" ) ) + (0 * sizeof(INT))) heightSize work_i )
  **  (IntArray.full (( &( "bufferHeight" ) ) + (0 * sizeof(INT))) heightSize buffer_h )
  **  (IntArray.full (( &( "bufferIndex" ) ) + (0 * sizeof(INT))) heightSize buffer_i )
  **  (IntArray.full height heightSize l )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  EX (sorted_h: (@list Z))  (sorted_i: (@list Z))  (buffer_h_2: (@list Z))  (buffer_i_2: (@list Z)) ,
  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2 )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2 )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
) \/
(
forall (l: (@list Z)) (heightSize: Z) (work0_h: (@list Z)) (work0_i: (@list Z)) (buffer0_h: (@list Z)) (buffer0_i: (@list Z)) (work_h: (@list Z)) (work_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z))  (PreH1 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_h work_i 0 heightSize )) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = heightSize)) (PreH5 : (((@Zlength Z) (work0_h)) = heightSize)) (PreH6 : (((@Zlength Z) (work0_i)) = heightSize)) (PreH7 : (((@Zlength Z) (buffer0_h)) = heightSize)) (PreH8 : (((@Zlength Z) (buffer0_i)) = heightSize)) (PreH9 : (WorkspacePrefixNLogN l work0_h work0_i heightSize )) (PreH10 : (WorkspacePrefixNLogN l buffer0_h buffer0_i heightSize )) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full (( &( "workHeight" ) ) + (0 * sizeof(INT))) heightSize work_h )
  **  (IntArray.full (( &( "workIndex" ) ) + (0 * sizeof(INT))) heightSize work_i )
  **  (IntArray.full (( &( "bufferHeight" ) ) + (0 * sizeof(INT))) heightSize buffer_h )
  **  (IntArray.full (( &( "bufferIndex" ) ) + (0 * sizeof(INT))) heightSize buffer_i )
|--
  EX (sorted_h: (@list Z))  (sorted_i: (@list Z))  (buffer_h_2: (@list Z))  (buffer_i_2: (@list Z)) ,
  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2 )
).

Definition maxAreaNLogN_entail_wit_5 :=
(
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z))  (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Z) (l)) = heightSize)) (PreH4 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH5 : ((@Forall Z) (Z.le (0)) l )) (PreH6 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  EX (sorted_h_2: (@list Z))  (sorted_i_2: (@list Z))  (buffer_h_2: (@list Z))  (buffer_i_2: (@list Z)) ,
  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= heightSize) ”
  &&  “ (0 <= (Znth 0 sorted_i 0)) ”
  &&  “ ((Znth 0 sorted_i 0) <= (Znth 0 sorted_i 0)) ”
  &&  “ ((Znth 0 sorted_i 0) < heightSize) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 999990000) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2 ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i_2 1 (Znth 0 sorted_i 0) (Znth 0 sorted_i 0) ) ”
  &&  “ (ProcessedContainerMaximumNLogN l sorted_i_2 1 0 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h_2 )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i_2 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2 )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2 )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
) \/
(
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z))  (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Z) (l)) = heightSize)) (PreH4 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH5 : ((@Forall Z) (Z.le (0)) l )) (PreH6 : ((@Forall Z) (Z.ge (10000)) l )),
  TT && emp 
|--
  “ (ProcessedContainerMaximumNLogN l sorted_i 1 0 ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i 1 (Znth 0 sorted_i 0) (Znth 0 sorted_i 0) ) ”
  &&  “ ((Znth 0 sorted_i 0) < heightSize) ”
  &&  “ (0 <= (Znth 0 sorted_i 0)) ”
  &&  emp
).

Definition maxAreaNLogN_entail_wit_5_split_goal_1 :=
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z))  (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Z) (l)) = heightSize)) (PreH4 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH5 : ((@Forall Z) (Z.le (0)) l )) (PreH6 : ((@Forall Z) (Z.ge (10000)) l )),
  (ProcessedContainerMaximumNLogN l sorted_i 1 0 )
.

Definition maxAreaNLogN_entail_wit_5_split_goal_2 :=
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z))  (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Z) (l)) = heightSize)) (PreH4 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH5 : ((@Forall Z) (Z.le (0)) l )) (PreH6 : ((@Forall Z) (Z.ge (10000)) l )),
  (ProcessedIndexEndpointsNLogN sorted_i 1 (Znth 0 sorted_i 0) (Znth 0 sorted_i 0) )
.

Definition maxAreaNLogN_entail_wit_5_split_goal_3 :=
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z))  (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Z) (l)) = heightSize)) (PreH4 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH5 : ((@Forall Z) (Z.le (0)) l )) (PreH6 : ((@Forall Z) (Z.ge (10000)) l )),
  ((Znth 0 sorted_i 0) < heightSize)
.

Definition maxAreaNLogN_entail_wit_5_split_goal_4 :=
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z))  (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Z) (l)) = heightSize)) (PreH4 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH5 : ((@Forall Z) (Z.le (0)) l )) (PreH6 : ((@Forall Z) (Z.ge (10000)) l )),
  (0 <= (Znth 0 sorted_i 0))
.

Definition maxAreaNLogN_entail_wit_6_1 :=
(
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (minimumIndex: Z) (maximumIndex: Z) (maximumArea: Z)  (PreH1 : (((Znth k sorted_i 0) - minimumIndex ) > (-(maximumIndex - (Znth k sorted_i 0) )))) (PreH2 : ((maximumIndex - (Znth k sorted_i 0) ) < 0)) (PreH3 : (((Znth k sorted_i 0) - minimumIndex ) >= 0)) (PreH4 : (k < heightSize)) (PreH5 : (2 <= heightSize)) (PreH6 : (heightSize <= 100000)) (PreH7 : (((@Zlength Z) (l)) = heightSize)) (PreH8 : (1 <= k)) (PreH9 : (k <= heightSize)) (PreH10 : (0 <= minimumIndex)) (PreH11 : (minimumIndex <= maximumIndex)) (PreH12 : (maximumIndex < heightSize)) (PreH13 : (0 <= maximumArea)) (PreH14 : (maximumArea <= 999990000)) (PreH15 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH16 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH17 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH18 : ((@Forall Z) (Z.le (0)) l )) (PreH19 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.full height heightSize l )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  EX (sorted_h_2: (@list Z))  (sorted_i_2: (@list Z))  (buffer_h_2: (@list Z))  (buffer_i_2: (@list Z)) ,
  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (1 <= k) ”
  &&  “ (k < heightSize) ”
  &&  “ ((Znth k sorted_i 0) = (Znth k sorted_i_2 0)) ”
  &&  “ ((Znth k sorted_h 0) = (Znth k sorted_h_2 0)) ”
  &&  “ ((Znth k sorted_h 0) = (Znth (Znth k sorted_i 0) l 0)) ”
  &&  “ (0 <= (Znth k sorted_i 0)) ”
  &&  “ ((Znth k sorted_i 0) < heightSize) ”
  &&  “ (0 <= minimumIndex) ”
  &&  “ (minimumIndex <= maximumIndex) ”
  &&  “ (maximumIndex < heightSize) ”
  &&  “ (0 <= (Znth k sorted_h 0)) ”
  &&  “ ((Znth k sorted_h 0) <= 10000) ”
  &&  “ (0 <= ((Znth k sorted_i 0) - minimumIndex )) ”
  &&  “ (((Znth k sorted_i 0) - minimumIndex ) <= 99999) ”
  &&  “ (0 <= (-(maximumIndex - (Znth k sorted_i 0) ))) ”
  &&  “ ((-(maximumIndex - (Znth k sorted_i 0) )) <= 99999) ”
  &&  “ (((Znth k sorted_i 0) - minimumIndex ) = ((Znth k sorted_i 0) - minimumIndex )) ”
  &&  “ ((-(maximumIndex - (Znth k sorted_i 0) )) = ((Znth k sorted_i 0) - maximumIndex )) ”
  &&  “ (((Znth k sorted_i 0) - minimumIndex ) <= ((Znth k sorted_i 0) - minimumIndex )) ”
  &&  “ ((-(maximumIndex - (Znth k sorted_i 0) )) <= ((Znth k sorted_i 0) - minimumIndex )) ”
  &&  “ (((Znth k sorted_i 0) - minimumIndex ) = ((Znth k sorted_i 0) - minimumIndex )) ”
  &&  “ (0 <= ((Znth k sorted_i 0) - minimumIndex )) ”
  &&  “ (((Znth k sorted_i 0) - minimumIndex ) <= 99999) ”
  &&  “ (0 <= maximumArea) ”
  &&  “ (maximumArea <= 999990000) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2 ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i_2 k minimumIndex maximumIndex ) ”
  &&  “ (ProcessedContainerMaximumNLogN l sorted_i_2 k maximumArea ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h_2 )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i_2 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2 )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2 )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
) \/
(
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (minimumIndex: Z) (maximumIndex: Z) (maximumArea: Z)  (PreH1 : (((Znth k sorted_i 0) - minimumIndex ) > (-(maximumIndex - (Znth k sorted_i 0) )))) (PreH2 : ((maximumIndex - (Znth k sorted_i 0) ) < 0)) (PreH3 : (((Znth k sorted_i 0) - minimumIndex ) >= 0)) (PreH4 : (k < heightSize)) (PreH5 : (2 <= heightSize)) (PreH6 : (heightSize <= 100000)) (PreH7 : (((@Zlength Z) (l)) = heightSize)) (PreH8 : (1 <= k)) (PreH9 : (k <= heightSize)) (PreH10 : (0 <= minimumIndex)) (PreH11 : (minimumIndex <= maximumIndex)) (PreH12 : (maximumIndex < heightSize)) (PreH13 : (0 <= maximumArea)) (PreH14 : (maximumArea <= 999990000)) (PreH15 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH16 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH17 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH18 : ((@Forall Z) (Z.le (0)) l )) (PreH19 : ((@Forall Z) (Z.ge (10000)) l )),
  TT && emp 
|--
  “ (((Znth k sorted_i 0) - minimumIndex ) <= 99999) ”
  &&  “ ((-(maximumIndex - (Znth k sorted_i 0) )) <= 99999) ”
  &&  “ (((Znth k sorted_i 0) - minimumIndex ) <= 99999) ”
  &&  “ ((Znth k sorted_h 0) <= 10000) ”
  &&  “ (0 <= (Znth k sorted_h 0)) ”
  &&  “ ((Znth k sorted_i 0) < heightSize) ”
  &&  “ ((Znth k sorted_h 0) = (Znth (Znth k sorted_i 0) l 0)) ”
  &&  emp
).

Definition maxAreaNLogN_entail_wit_6_1_split_goal_1 :=
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (minimumIndex: Z) (maximumIndex: Z) (maximumArea: Z)  (PreH1 : (((Znth k sorted_i 0) - minimumIndex ) > (-(maximumIndex - (Znth k sorted_i 0) )))) (PreH2 : ((maximumIndex - (Znth k sorted_i 0) ) < 0)) (PreH3 : (((Znth k sorted_i 0) - minimumIndex ) >= 0)) (PreH4 : (k < heightSize)) (PreH5 : (2 <= heightSize)) (PreH6 : (heightSize <= 100000)) (PreH7 : (((@Zlength Z) (l)) = heightSize)) (PreH8 : (1 <= k)) (PreH9 : (k <= heightSize)) (PreH10 : (0 <= minimumIndex)) (PreH11 : (minimumIndex <= maximumIndex)) (PreH12 : (maximumIndex < heightSize)) (PreH13 : (0 <= maximumArea)) (PreH14 : (maximumArea <= 999990000)) (PreH15 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH16 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH17 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH18 : ((@Forall Z) (Z.le (0)) l )) (PreH19 : ((@Forall Z) (Z.ge (10000)) l )),
  (((Znth k sorted_i 0) - minimumIndex ) <= 99999)
.

Definition maxAreaNLogN_entail_wit_6_1_split_goal_2 :=
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (minimumIndex: Z) (maximumIndex: Z) (maximumArea: Z)  (PreH1 : (((Znth k sorted_i 0) - minimumIndex ) > (-(maximumIndex - (Znth k sorted_i 0) )))) (PreH2 : ((maximumIndex - (Znth k sorted_i 0) ) < 0)) (PreH3 : (((Znth k sorted_i 0) - minimumIndex ) >= 0)) (PreH4 : (k < heightSize)) (PreH5 : (2 <= heightSize)) (PreH6 : (heightSize <= 100000)) (PreH7 : (((@Zlength Z) (l)) = heightSize)) (PreH8 : (1 <= k)) (PreH9 : (k <= heightSize)) (PreH10 : (0 <= minimumIndex)) (PreH11 : (minimumIndex <= maximumIndex)) (PreH12 : (maximumIndex < heightSize)) (PreH13 : (0 <= maximumArea)) (PreH14 : (maximumArea <= 999990000)) (PreH15 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH16 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH17 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH18 : ((@Forall Z) (Z.le (0)) l )) (PreH19 : ((@Forall Z) (Z.ge (10000)) l )),
  ((-(maximumIndex - (Znth k sorted_i 0) )) <= 99999)
.

Definition maxAreaNLogN_entail_wit_6_1_split_goal_3 :=
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (minimumIndex: Z) (maximumIndex: Z) (maximumArea: Z)  (PreH1 : (((Znth k sorted_i 0) - minimumIndex ) > (-(maximumIndex - (Znth k sorted_i 0) )))) (PreH2 : ((maximumIndex - (Znth k sorted_i 0) ) < 0)) (PreH3 : (((Znth k sorted_i 0) - minimumIndex ) >= 0)) (PreH4 : (k < heightSize)) (PreH5 : (2 <= heightSize)) (PreH6 : (heightSize <= 100000)) (PreH7 : (((@Zlength Z) (l)) = heightSize)) (PreH8 : (1 <= k)) (PreH9 : (k <= heightSize)) (PreH10 : (0 <= minimumIndex)) (PreH11 : (minimumIndex <= maximumIndex)) (PreH12 : (maximumIndex < heightSize)) (PreH13 : (0 <= maximumArea)) (PreH14 : (maximumArea <= 999990000)) (PreH15 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH16 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH17 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH18 : ((@Forall Z) (Z.le (0)) l )) (PreH19 : ((@Forall Z) (Z.ge (10000)) l )),
  (((Znth k sorted_i 0) - minimumIndex ) <= 99999)
.

Definition maxAreaNLogN_entail_wit_6_1_split_goal_4 :=
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (minimumIndex: Z) (maximumIndex: Z) (maximumArea: Z)  (PreH1 : (((Znth k sorted_i 0) - minimumIndex ) > (-(maximumIndex - (Znth k sorted_i 0) )))) (PreH2 : ((maximumIndex - (Znth k sorted_i 0) ) < 0)) (PreH3 : (((Znth k sorted_i 0) - minimumIndex ) >= 0)) (PreH4 : (k < heightSize)) (PreH5 : (2 <= heightSize)) (PreH6 : (heightSize <= 100000)) (PreH7 : (((@Zlength Z) (l)) = heightSize)) (PreH8 : (1 <= k)) (PreH9 : (k <= heightSize)) (PreH10 : (0 <= minimumIndex)) (PreH11 : (minimumIndex <= maximumIndex)) (PreH12 : (maximumIndex < heightSize)) (PreH13 : (0 <= maximumArea)) (PreH14 : (maximumArea <= 999990000)) (PreH15 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH16 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH17 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH18 : ((@Forall Z) (Z.le (0)) l )) (PreH19 : ((@Forall Z) (Z.ge (10000)) l )),
  ((Znth k sorted_h 0) <= 10000)
.

Definition maxAreaNLogN_entail_wit_6_1_split_goal_5 :=
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (minimumIndex: Z) (maximumIndex: Z) (maximumArea: Z)  (PreH1 : (((Znth k sorted_i 0) - minimumIndex ) > (-(maximumIndex - (Znth k sorted_i 0) )))) (PreH2 : ((maximumIndex - (Znth k sorted_i 0) ) < 0)) (PreH3 : (((Znth k sorted_i 0) - minimumIndex ) >= 0)) (PreH4 : (k < heightSize)) (PreH5 : (2 <= heightSize)) (PreH6 : (heightSize <= 100000)) (PreH7 : (((@Zlength Z) (l)) = heightSize)) (PreH8 : (1 <= k)) (PreH9 : (k <= heightSize)) (PreH10 : (0 <= minimumIndex)) (PreH11 : (minimumIndex <= maximumIndex)) (PreH12 : (maximumIndex < heightSize)) (PreH13 : (0 <= maximumArea)) (PreH14 : (maximumArea <= 999990000)) (PreH15 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH16 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH17 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH18 : ((@Forall Z) (Z.le (0)) l )) (PreH19 : ((@Forall Z) (Z.ge (10000)) l )),
  (0 <= (Znth k sorted_h 0))
.

Definition maxAreaNLogN_entail_wit_6_1_split_goal_6 :=
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (minimumIndex: Z) (maximumIndex: Z) (maximumArea: Z)  (PreH1 : (((Znth k sorted_i 0) - minimumIndex ) > (-(maximumIndex - (Znth k sorted_i 0) )))) (PreH2 : ((maximumIndex - (Znth k sorted_i 0) ) < 0)) (PreH3 : (((Znth k sorted_i 0) - minimumIndex ) >= 0)) (PreH4 : (k < heightSize)) (PreH5 : (2 <= heightSize)) (PreH6 : (heightSize <= 100000)) (PreH7 : (((@Zlength Z) (l)) = heightSize)) (PreH8 : (1 <= k)) (PreH9 : (k <= heightSize)) (PreH10 : (0 <= minimumIndex)) (PreH11 : (minimumIndex <= maximumIndex)) (PreH12 : (maximumIndex < heightSize)) (PreH13 : (0 <= maximumArea)) (PreH14 : (maximumArea <= 999990000)) (PreH15 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH16 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH17 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH18 : ((@Forall Z) (Z.le (0)) l )) (PreH19 : ((@Forall Z) (Z.ge (10000)) l )),
  ((Znth k sorted_i 0) < heightSize)
.

Definition maxAreaNLogN_entail_wit_6_1_split_goal_7 :=
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (minimumIndex: Z) (maximumIndex: Z) (maximumArea: Z)  (PreH1 : (((Znth k sorted_i 0) - minimumIndex ) > (-(maximumIndex - (Znth k sorted_i 0) )))) (PreH2 : ((maximumIndex - (Znth k sorted_i 0) ) < 0)) (PreH3 : (((Znth k sorted_i 0) - minimumIndex ) >= 0)) (PreH4 : (k < heightSize)) (PreH5 : (2 <= heightSize)) (PreH6 : (heightSize <= 100000)) (PreH7 : (((@Zlength Z) (l)) = heightSize)) (PreH8 : (1 <= k)) (PreH9 : (k <= heightSize)) (PreH10 : (0 <= minimumIndex)) (PreH11 : (minimumIndex <= maximumIndex)) (PreH12 : (maximumIndex < heightSize)) (PreH13 : (0 <= maximumArea)) (PreH14 : (maximumArea <= 999990000)) (PreH15 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH16 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH17 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH18 : ((@Forall Z) (Z.le (0)) l )) (PreH19 : ((@Forall Z) (Z.ge (10000)) l )),
  ((Znth k sorted_h 0) = (Znth (Znth k sorted_i 0) l 0))
.

Definition maxAreaNLogN_entail_wit_6_2 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (minimumIndex: Z) (maximumIndex: Z) (maximumArea: Z)  (PreH1 : (((Znth k sorted_i 0) - minimumIndex ) > (maximumIndex - (Znth k sorted_i 0) ))) (PreH2 : ((maximumIndex - (Znth k sorted_i 0) ) >= 0)) (PreH3 : (((Znth k sorted_i 0) - minimumIndex ) >= 0)) (PreH4 : (k < heightSize)) (PreH5 : (2 <= heightSize)) (PreH6 : (heightSize <= 100000)) (PreH7 : (((@Zlength Z) (l)) = heightSize)) (PreH8 : (1 <= k)) (PreH9 : (k <= heightSize)) (PreH10 : (0 <= minimumIndex)) (PreH11 : (minimumIndex <= maximumIndex)) (PreH12 : (maximumIndex < heightSize)) (PreH13 : (0 <= maximumArea)) (PreH14 : (maximumArea <= 999990000)) (PreH15 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH16 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH17 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH18 : ((@Forall Z) (Z.le (0)) l )) (PreH19 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.full height heightSize l )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  (EX (sorted_h_2: (@list Z))  (sorted_i_2: (@list Z))  (buffer_h_2: (@list Z))  (buffer_i_2: (@list Z)) ,
  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (1 <= k) ”
  &&  “ (k < heightSize) ”
  &&  “ ((Znth k sorted_i 0) = (Znth k sorted_i_2 0)) ”
  &&  “ ((Znth k sorted_h 0) = (Znth k sorted_h_2 0)) ”
  &&  “ ((Znth k sorted_h 0) = (Znth (Znth k sorted_i 0) l 0)) ”
  &&  “ (0 <= (Znth k sorted_i 0)) ”
  &&  “ ((Znth k sorted_i 0) < heightSize) ”
  &&  “ (0 <= minimumIndex) ”
  &&  “ (minimumIndex <= maximumIndex) ”
  &&  “ (maximumIndex < heightSize) ”
  &&  “ (0 <= (Znth k sorted_h 0)) ”
  &&  “ ((Znth k sorted_h 0) <= 10000) ”
  &&  “ (0 <= ((Znth k sorted_i 0) - minimumIndex )) ”
  &&  “ (((Znth k sorted_i 0) - minimumIndex ) <= 99999) ”
  &&  “ (0 <= (maximumIndex - (Znth k sorted_i 0) )) ”
  &&  “ ((maximumIndex - (Znth k sorted_i 0) ) <= 99999) ”
  &&  “ (((Znth k sorted_i 0) - minimumIndex ) = ((Znth k sorted_i 0) - minimumIndex )) ”
  &&  “ ((maximumIndex - (Znth k sorted_i 0) ) = (maximumIndex - (Znth k sorted_i 0) )) ”
  &&  “ (((Znth k sorted_i 0) - minimumIndex ) <= ((Znth k sorted_i 0) - minimumIndex )) ”
  &&  “ ((maximumIndex - (Znth k sorted_i 0) ) <= ((Znth k sorted_i 0) - minimumIndex )) ”
  &&  “ (((Znth k sorted_i 0) - minimumIndex ) = ((Znth k sorted_i 0) - minimumIndex )) ”
  &&  “ (0 <= ((Znth k sorted_i 0) - minimumIndex )) ”
  &&  “ (((Znth k sorted_i 0) - minimumIndex ) <= 99999) ”
  &&  “ (0 <= maximumArea) ”
  &&  “ (maximumArea <= 999990000) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2 ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i_2 k minimumIndex maximumIndex ) ”
  &&  “ (ProcessedContainerMaximumNLogN l sorted_i_2 k maximumArea ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h_2 )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i_2 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2 )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2 )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 ))
  ||
  (EX (sorted_h_2: (@list Z))  (sorted_i_2: (@list Z))  (buffer_h_2: (@list Z))  (buffer_i_2: (@list Z)) ,
  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (1 <= k) ”
  &&  “ (k < heightSize) ”
  &&  “ ((Znth k sorted_i 0) = (Znth k sorted_i_2 0)) ”
  &&  “ ((Znth k sorted_h 0) = (Znth k sorted_h_2 0)) ”
  &&  “ ((Znth k sorted_h 0) = (Znth (Znth k sorted_i 0) l 0)) ”
  &&  “ (0 <= (Znth k sorted_i 0)) ”
  &&  “ ((Znth k sorted_i 0) < heightSize) ”
  &&  “ (0 <= minimumIndex) ”
  &&  “ (minimumIndex <= maximumIndex) ”
  &&  “ (maximumIndex < heightSize) ”
  &&  “ (0 <= (Znth k sorted_h 0)) ”
  &&  “ ((Znth k sorted_h 0) <= 10000) ”
  &&  “ (0 <= ((Znth k sorted_i 0) - minimumIndex )) ”
  &&  “ (((Znth k sorted_i 0) - minimumIndex ) <= 99999) ”
  &&  “ (0 <= (maximumIndex - (Znth k sorted_i 0) )) ”
  &&  “ ((maximumIndex - (Znth k sorted_i 0) ) <= 99999) ”
  &&  “ (((Znth k sorted_i 0) - minimumIndex ) = ((Znth k sorted_i 0) - minimumIndex )) ”
  &&  “ ((maximumIndex - (Znth k sorted_i 0) ) = ((Znth k sorted_i 0) - maximumIndex )) ”
  &&  “ (((Znth k sorted_i 0) - minimumIndex ) <= ((Znth k sorted_i 0) - minimumIndex )) ”
  &&  “ ((maximumIndex - (Znth k sorted_i 0) ) <= ((Znth k sorted_i 0) - minimumIndex )) ”
  &&  “ (((Znth k sorted_i 0) - minimumIndex ) = ((Znth k sorted_i 0) - minimumIndex )) ”
  &&  “ (0 <= ((Znth k sorted_i 0) - minimumIndex )) ”
  &&  “ (((Znth k sorted_i 0) - minimumIndex ) <= 99999) ”
  &&  “ (0 <= maximumArea) ”
  &&  “ (maximumArea <= 999990000) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2 ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i_2 k minimumIndex maximumIndex ) ”
  &&  “ (ProcessedContainerMaximumNLogN l sorted_i_2 k maximumArea ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h_2 )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i_2 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2 )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2 )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 ))
.

Definition maxAreaNLogN_entail_wit_6_3 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (minimumIndex: Z) (maximumIndex: Z) (maximumArea: Z)  (PreH1 : (((Znth k sorted_i 0) - minimumIndex ) <= (-(maximumIndex - (Znth k sorted_i 0) )))) (PreH2 : ((maximumIndex - (Znth k sorted_i 0) ) < 0)) (PreH3 : (((Znth k sorted_i 0) - minimumIndex ) >= 0)) (PreH4 : (k < heightSize)) (PreH5 : (2 <= heightSize)) (PreH6 : (heightSize <= 100000)) (PreH7 : (((@Zlength Z) (l)) = heightSize)) (PreH8 : (1 <= k)) (PreH9 : (k <= heightSize)) (PreH10 : (0 <= minimumIndex)) (PreH11 : (minimumIndex <= maximumIndex)) (PreH12 : (maximumIndex < heightSize)) (PreH13 : (0 <= maximumArea)) (PreH14 : (maximumArea <= 999990000)) (PreH15 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH16 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH17 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH18 : ((@Forall Z) (Z.le (0)) l )) (PreH19 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.full height heightSize l )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  (EX (sorted_h_2: (@list Z))  (sorted_i_2: (@list Z))  (buffer_h_2: (@list Z))  (buffer_i_2: (@list Z)) ,
  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (1 <= k) ”
  &&  “ (k < heightSize) ”
  &&  “ ((Znth k sorted_i 0) = (Znth k sorted_i_2 0)) ”
  &&  “ ((Znth k sorted_h 0) = (Znth k sorted_h_2 0)) ”
  &&  “ ((Znth k sorted_h 0) = (Znth (Znth k sorted_i 0) l 0)) ”
  &&  “ (0 <= (Znth k sorted_i 0)) ”
  &&  “ ((Znth k sorted_i 0) < heightSize) ”
  &&  “ (0 <= minimumIndex) ”
  &&  “ (minimumIndex <= maximumIndex) ”
  &&  “ (maximumIndex < heightSize) ”
  &&  “ (0 <= (Znth k sorted_h 0)) ”
  &&  “ ((Znth k sorted_h 0) <= 10000) ”
  &&  “ (0 <= ((Znth k sorted_i 0) - minimumIndex )) ”
  &&  “ (((Znth k sorted_i 0) - minimumIndex ) <= 99999) ”
  &&  “ (0 <= (-(maximumIndex - (Znth k sorted_i 0) ))) ”
  &&  “ ((-(maximumIndex - (Znth k sorted_i 0) )) <= 99999) ”
  &&  “ (((Znth k sorted_i 0) - minimumIndex ) = ((Znth k sorted_i 0) - minimumIndex )) ”
  &&  “ ((-(maximumIndex - (Znth k sorted_i 0) )) = ((Znth k sorted_i 0) - maximumIndex )) ”
  &&  “ (((Znth k sorted_i 0) - minimumIndex ) <= (-(maximumIndex - (Znth k sorted_i 0) ))) ”
  &&  “ ((-(maximumIndex - (Znth k sorted_i 0) )) <= (-(maximumIndex - (Znth k sorted_i 0) ))) ”
  &&  “ ((-(maximumIndex - (Znth k sorted_i 0) )) = (-(maximumIndex - (Znth k sorted_i 0) ))) ”
  &&  “ (0 <= (-(maximumIndex - (Znth k sorted_i 0) ))) ”
  &&  “ ((-(maximumIndex - (Znth k sorted_i 0) )) <= 99999) ”
  &&  “ (0 <= maximumArea) ”
  &&  “ (maximumArea <= 999990000) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2 ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i_2 k minimumIndex maximumIndex ) ”
  &&  “ (ProcessedContainerMaximumNLogN l sorted_i_2 k maximumArea ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h_2 )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i_2 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2 )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2 )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 ))
  ||
  (EX (sorted_h_2: (@list Z))  (sorted_i_2: (@list Z))  (buffer_h_2: (@list Z))  (buffer_i_2: (@list Z)) ,
  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (1 <= k) ”
  &&  “ (k < heightSize) ”
  &&  “ ((Znth k sorted_i 0) = (Znth k sorted_i_2 0)) ”
  &&  “ ((Znth k sorted_h 0) = (Znth k sorted_h_2 0)) ”
  &&  “ ((Znth k sorted_h 0) = (Znth (Znth k sorted_i 0) l 0)) ”
  &&  “ (0 <= (Znth k sorted_i 0)) ”
  &&  “ ((Znth k sorted_i 0) < heightSize) ”
  &&  “ (0 <= minimumIndex) ”
  &&  “ (minimumIndex <= maximumIndex) ”
  &&  “ (maximumIndex < heightSize) ”
  &&  “ (0 <= (Znth k sorted_h 0)) ”
  &&  “ ((Znth k sorted_h 0) <= 10000) ”
  &&  “ (0 <= ((Znth k sorted_i 0) - minimumIndex )) ”
  &&  “ (((Znth k sorted_i 0) - minimumIndex ) <= 99999) ”
  &&  “ (0 <= (-(maximumIndex - (Znth k sorted_i 0) ))) ”
  &&  “ ((-(maximumIndex - (Znth k sorted_i 0) )) <= 99999) ”
  &&  “ (((Znth k sorted_i 0) - minimumIndex ) = ((Znth k sorted_i 0) - minimumIndex )) ”
  &&  “ ((-(maximumIndex - (Znth k sorted_i 0) )) = ((Znth k sorted_i 0) - maximumIndex )) ”
  &&  “ (((Znth k sorted_i 0) - minimumIndex ) <= (-(maximumIndex - (Znth k sorted_i 0) ))) ”
  &&  “ ((-(maximumIndex - (Znth k sorted_i 0) )) <= (-(maximumIndex - (Znth k sorted_i 0) ))) ”
  &&  “ ((-(maximumIndex - (Znth k sorted_i 0) )) = ((Znth k sorted_i 0) - minimumIndex )) ”
  &&  “ (0 <= (-(maximumIndex - (Znth k sorted_i 0) ))) ”
  &&  “ ((-(maximumIndex - (Znth k sorted_i 0) )) <= 99999) ”
  &&  “ (0 <= maximumArea) ”
  &&  “ (maximumArea <= 999990000) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2 ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i_2 k minimumIndex maximumIndex ) ”
  &&  “ (ProcessedContainerMaximumNLogN l sorted_i_2 k maximumArea ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h_2 )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i_2 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2 )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2 )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 ))
.

Definition maxAreaNLogN_entail_wit_6_4 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (minimumIndex: Z) (maximumIndex: Z) (maximumArea: Z)  (PreH1 : ((-((Znth k sorted_i 0) - minimumIndex )) <= (maximumIndex - (Znth k sorted_i 0) ))) (PreH2 : ((maximumIndex - (Znth k sorted_i 0) ) >= 0)) (PreH3 : (((Znth k sorted_i 0) - minimumIndex ) < 0)) (PreH4 : (k < heightSize)) (PreH5 : (2 <= heightSize)) (PreH6 : (heightSize <= 100000)) (PreH7 : (((@Zlength Z) (l)) = heightSize)) (PreH8 : (1 <= k)) (PreH9 : (k <= heightSize)) (PreH10 : (0 <= minimumIndex)) (PreH11 : (minimumIndex <= maximumIndex)) (PreH12 : (maximumIndex < heightSize)) (PreH13 : (0 <= maximumArea)) (PreH14 : (maximumArea <= 999990000)) (PreH15 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH16 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH17 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH18 : ((@Forall Z) (Z.le (0)) l )) (PreH19 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.full height heightSize l )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  (EX (sorted_h_2: (@list Z))  (sorted_i_2: (@list Z))  (buffer_h_2: (@list Z))  (buffer_i_2: (@list Z)) ,
  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (1 <= k) ”
  &&  “ (k < heightSize) ”
  &&  “ ((Znth k sorted_i 0) = (Znth k sorted_i_2 0)) ”
  &&  “ ((Znth k sorted_h 0) = (Znth k sorted_h_2 0)) ”
  &&  “ ((Znth k sorted_h 0) = (Znth (Znth k sorted_i 0) l 0)) ”
  &&  “ (0 <= (Znth k sorted_i 0)) ”
  &&  “ ((Znth k sorted_i 0) < heightSize) ”
  &&  “ (0 <= minimumIndex) ”
  &&  “ (minimumIndex <= maximumIndex) ”
  &&  “ (maximumIndex < heightSize) ”
  &&  “ (0 <= (Znth k sorted_h 0)) ”
  &&  “ ((Znth k sorted_h 0) <= 10000) ”
  &&  “ (0 <= (-((Znth k sorted_i 0) - minimumIndex ))) ”
  &&  “ ((-((Znth k sorted_i 0) - minimumIndex )) <= 99999) ”
  &&  “ (0 <= (maximumIndex - (Znth k sorted_i 0) )) ”
  &&  “ ((maximumIndex - (Znth k sorted_i 0) ) <= 99999) ”
  &&  “ ((-((Znth k sorted_i 0) - minimumIndex )) = (minimumIndex - (Znth k sorted_i 0) )) ”
  &&  “ ((maximumIndex - (Znth k sorted_i 0) ) = (maximumIndex - (Znth k sorted_i 0) )) ”
  &&  “ ((-((Znth k sorted_i 0) - minimumIndex )) <= (maximumIndex - (Znth k sorted_i 0) )) ”
  &&  “ ((maximumIndex - (Znth k sorted_i 0) ) <= (maximumIndex - (Znth k sorted_i 0) )) ”
  &&  “ ((maximumIndex - (Znth k sorted_i 0) ) = (maximumIndex - (Znth k sorted_i 0) )) ”
  &&  “ (0 <= (maximumIndex - (Znth k sorted_i 0) )) ”
  &&  “ ((maximumIndex - (Znth k sorted_i 0) ) <= 99999) ”
  &&  “ (0 <= maximumArea) ”
  &&  “ (maximumArea <= 999990000) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2 ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i_2 k minimumIndex maximumIndex ) ”
  &&  “ (ProcessedContainerMaximumNLogN l sorted_i_2 k maximumArea ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h_2 )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i_2 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2 )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2 )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 ))
  ||
  (EX (sorted_h_2: (@list Z))  (sorted_i_2: (@list Z))  (buffer_h_2: (@list Z))  (buffer_i_2: (@list Z)) ,
  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (1 <= k) ”
  &&  “ (k < heightSize) ”
  &&  “ ((Znth k sorted_i 0) = (Znth k sorted_i_2 0)) ”
  &&  “ ((Znth k sorted_h 0) = (Znth k sorted_h_2 0)) ”
  &&  “ ((Znth k sorted_h 0) = (Znth (Znth k sorted_i 0) l 0)) ”
  &&  “ (0 <= (Znth k sorted_i 0)) ”
  &&  “ ((Znth k sorted_i 0) < heightSize) ”
  &&  “ (0 <= minimumIndex) ”
  &&  “ (minimumIndex <= maximumIndex) ”
  &&  “ (maximumIndex < heightSize) ”
  &&  “ (0 <= (Znth k sorted_h 0)) ”
  &&  “ ((Znth k sorted_h 0) <= 10000) ”
  &&  “ (0 <= (-((Znth k sorted_i 0) - minimumIndex ))) ”
  &&  “ ((-((Znth k sorted_i 0) - minimumIndex )) <= 99999) ”
  &&  “ (0 <= (maximumIndex - (Znth k sorted_i 0) )) ”
  &&  “ ((maximumIndex - (Znth k sorted_i 0) ) <= 99999) ”
  &&  “ ((-((Znth k sorted_i 0) - minimumIndex )) = (minimumIndex - (Znth k sorted_i 0) )) ”
  &&  “ ((maximumIndex - (Znth k sorted_i 0) ) = (maximumIndex - (Znth k sorted_i 0) )) ”
  &&  “ ((-((Znth k sorted_i 0) - minimumIndex )) <= (maximumIndex - (Znth k sorted_i 0) )) ”
  &&  “ ((maximumIndex - (Znth k sorted_i 0) ) <= (maximumIndex - (Znth k sorted_i 0) )) ”
  &&  “ ((maximumIndex - (Znth k sorted_i 0) ) = (-((Znth k sorted_i 0) - minimumIndex ))) ”
  &&  “ (0 <= (maximumIndex - (Znth k sorted_i 0) )) ”
  &&  “ ((maximumIndex - (Znth k sorted_i 0) ) <= 99999) ”
  &&  “ (0 <= maximumArea) ”
  &&  “ (maximumArea <= 999990000) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2 ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i_2 k minimumIndex maximumIndex ) ”
  &&  “ (ProcessedContainerMaximumNLogN l sorted_i_2 k maximumArea ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h_2 )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i_2 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2 )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2 )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 ))
.

Definition maxAreaNLogN_entail_wit_6_5 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (minimumIndex: Z) (maximumIndex: Z) (maximumArea: Z)  (PreH1 : (((Znth k sorted_i 0) - minimumIndex ) <= (maximumIndex - (Znth k sorted_i 0) ))) (PreH2 : ((maximumIndex - (Znth k sorted_i 0) ) >= 0)) (PreH3 : (((Znth k sorted_i 0) - minimumIndex ) >= 0)) (PreH4 : (k < heightSize)) (PreH5 : (2 <= heightSize)) (PreH6 : (heightSize <= 100000)) (PreH7 : (((@Zlength Z) (l)) = heightSize)) (PreH8 : (1 <= k)) (PreH9 : (k <= heightSize)) (PreH10 : (0 <= minimumIndex)) (PreH11 : (minimumIndex <= maximumIndex)) (PreH12 : (maximumIndex < heightSize)) (PreH13 : (0 <= maximumArea)) (PreH14 : (maximumArea <= 999990000)) (PreH15 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH16 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH17 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH18 : ((@Forall Z) (Z.le (0)) l )) (PreH19 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.full height heightSize l )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  (EX (sorted_h_2: (@list Z))  (sorted_i_2: (@list Z))  (buffer_h_2: (@list Z))  (buffer_i_2: (@list Z)) ,
  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (1 <= k) ”
  &&  “ (k < heightSize) ”
  &&  “ ((Znth k sorted_i 0) = (Znth k sorted_i_2 0)) ”
  &&  “ ((Znth k sorted_h 0) = (Znth k sorted_h_2 0)) ”
  &&  “ ((Znth k sorted_h 0) = (Znth (Znth k sorted_i 0) l 0)) ”
  &&  “ (0 <= (Znth k sorted_i 0)) ”
  &&  “ ((Znth k sorted_i 0) < heightSize) ”
  &&  “ (0 <= minimumIndex) ”
  &&  “ (minimumIndex <= maximumIndex) ”
  &&  “ (maximumIndex < heightSize) ”
  &&  “ (0 <= (Znth k sorted_h 0)) ”
  &&  “ ((Znth k sorted_h 0) <= 10000) ”
  &&  “ (0 <= ((Znth k sorted_i 0) - minimumIndex )) ”
  &&  “ (((Znth k sorted_i 0) - minimumIndex ) <= 99999) ”
  &&  “ (0 <= (maximumIndex - (Znth k sorted_i 0) )) ”
  &&  “ ((maximumIndex - (Znth k sorted_i 0) ) <= 99999) ”
  &&  “ (((Znth k sorted_i 0) - minimumIndex ) = (minimumIndex - (Znth k sorted_i 0) )) ”
  &&  “ ((maximumIndex - (Znth k sorted_i 0) ) = (maximumIndex - (Znth k sorted_i 0) )) ”
  &&  “ (((Znth k sorted_i 0) - minimumIndex ) <= (maximumIndex - (Znth k sorted_i 0) )) ”
  &&  “ ((maximumIndex - (Znth k sorted_i 0) ) <= (maximumIndex - (Znth k sorted_i 0) )) ”
  &&  “ ((maximumIndex - (Znth k sorted_i 0) ) = (maximumIndex - (Znth k sorted_i 0) )) ”
  &&  “ (0 <= (maximumIndex - (Znth k sorted_i 0) )) ”
  &&  “ ((maximumIndex - (Znth k sorted_i 0) ) <= 99999) ”
  &&  “ (0 <= maximumArea) ”
  &&  “ (maximumArea <= 999990000) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2 ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i_2 k minimumIndex maximumIndex ) ”
  &&  “ (ProcessedContainerMaximumNLogN l sorted_i_2 k maximumArea ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h_2 )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i_2 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2 )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2 )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 ))
  ||
  (EX (sorted_h_2: (@list Z))  (sorted_i_2: (@list Z))  (buffer_h_2: (@list Z))  (buffer_i_2: (@list Z)) ,
  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (1 <= k) ”
  &&  “ (k < heightSize) ”
  &&  “ ((Znth k sorted_i 0) = (Znth k sorted_i_2 0)) ”
  &&  “ ((Znth k sorted_h 0) = (Znth k sorted_h_2 0)) ”
  &&  “ ((Znth k sorted_h 0) = (Znth (Znth k sorted_i 0) l 0)) ”
  &&  “ (0 <= (Znth k sorted_i 0)) ”
  &&  “ ((Znth k sorted_i 0) < heightSize) ”
  &&  “ (0 <= minimumIndex) ”
  &&  “ (minimumIndex <= maximumIndex) ”
  &&  “ (maximumIndex < heightSize) ”
  &&  “ (0 <= (Znth k sorted_h 0)) ”
  &&  “ ((Znth k sorted_h 0) <= 10000) ”
  &&  “ (0 <= ((Znth k sorted_i 0) - minimumIndex )) ”
  &&  “ (((Znth k sorted_i 0) - minimumIndex ) <= 99999) ”
  &&  “ (0 <= (maximumIndex - (Znth k sorted_i 0) )) ”
  &&  “ ((maximumIndex - (Znth k sorted_i 0) ) <= 99999) ”
  &&  “ (((Znth k sorted_i 0) - minimumIndex ) = (minimumIndex - (Znth k sorted_i 0) )) ”
  &&  “ ((maximumIndex - (Znth k sorted_i 0) ) = (maximumIndex - (Znth k sorted_i 0) )) ”
  &&  “ (((Znth k sorted_i 0) - minimumIndex ) <= (maximumIndex - (Znth k sorted_i 0) )) ”
  &&  “ ((maximumIndex - (Znth k sorted_i 0) ) <= (maximumIndex - (Znth k sorted_i 0) )) ”
  &&  “ ((maximumIndex - (Znth k sorted_i 0) ) = ((Znth k sorted_i 0) - minimumIndex )) ”
  &&  “ (0 <= (maximumIndex - (Znth k sorted_i 0) )) ”
  &&  “ ((maximumIndex - (Znth k sorted_i 0) ) <= 99999) ”
  &&  “ (0 <= maximumArea) ”
  &&  “ (maximumArea <= 999990000) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2 ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i_2 k minimumIndex maximumIndex ) ”
  &&  “ (ProcessedContainerMaximumNLogN l sorted_i_2 k maximumArea ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h_2 )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i_2 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2 )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2 )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 ))
  ||
  (EX (sorted_h_2: (@list Z))  (sorted_i_2: (@list Z))  (buffer_h_2: (@list Z))  (buffer_i_2: (@list Z)) ,
  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (1 <= k) ”
  &&  “ (k < heightSize) ”
  &&  “ ((Znth k sorted_i 0) = (Znth k sorted_i_2 0)) ”
  &&  “ ((Znth k sorted_h 0) = (Znth k sorted_h_2 0)) ”
  &&  “ ((Znth k sorted_h 0) = (Znth (Znth k sorted_i 0) l 0)) ”
  &&  “ (0 <= (Znth k sorted_i 0)) ”
  &&  “ ((Znth k sorted_i 0) < heightSize) ”
  &&  “ (0 <= minimumIndex) ”
  &&  “ (minimumIndex <= maximumIndex) ”
  &&  “ (maximumIndex < heightSize) ”
  &&  “ (0 <= (Znth k sorted_h 0)) ”
  &&  “ ((Znth k sorted_h 0) <= 10000) ”
  &&  “ (0 <= ((Znth k sorted_i 0) - minimumIndex )) ”
  &&  “ (((Znth k sorted_i 0) - minimumIndex ) <= 99999) ”
  &&  “ (0 <= (maximumIndex - (Znth k sorted_i 0) )) ”
  &&  “ ((maximumIndex - (Znth k sorted_i 0) ) <= 99999) ”
  &&  “ (((Znth k sorted_i 0) - minimumIndex ) = (minimumIndex - (Znth k sorted_i 0) )) ”
  &&  “ ((maximumIndex - (Znth k sorted_i 0) ) = ((Znth k sorted_i 0) - maximumIndex )) ”
  &&  “ (((Znth k sorted_i 0) - minimumIndex ) <= (maximumIndex - (Znth k sorted_i 0) )) ”
  &&  “ ((maximumIndex - (Znth k sorted_i 0) ) <= (maximumIndex - (Znth k sorted_i 0) )) ”
  &&  “ ((maximumIndex - (Znth k sorted_i 0) ) = (maximumIndex - (Znth k sorted_i 0) )) ”
  &&  “ (0 <= (maximumIndex - (Znth k sorted_i 0) )) ”
  &&  “ ((maximumIndex - (Znth k sorted_i 0) ) <= 99999) ”
  &&  “ (0 <= maximumArea) ”
  &&  “ (maximumArea <= 999990000) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2 ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i_2 k minimumIndex maximumIndex ) ”
  &&  “ (ProcessedContainerMaximumNLogN l sorted_i_2 k maximumArea ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h_2 )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i_2 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2 )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2 )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 ))
  ||
  (EX (sorted_h_2: (@list Z))  (sorted_i_2: (@list Z))  (buffer_h_2: (@list Z))  (buffer_i_2: (@list Z)) ,
  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (1 <= k) ”
  &&  “ (k < heightSize) ”
  &&  “ ((Znth k sorted_i 0) = (Znth k sorted_i_2 0)) ”
  &&  “ ((Znth k sorted_h 0) = (Znth k sorted_h_2 0)) ”
  &&  “ ((Znth k sorted_h 0) = (Znth (Znth k sorted_i 0) l 0)) ”
  &&  “ (0 <= (Znth k sorted_i 0)) ”
  &&  “ ((Znth k sorted_i 0) < heightSize) ”
  &&  “ (0 <= minimumIndex) ”
  &&  “ (minimumIndex <= maximumIndex) ”
  &&  “ (maximumIndex < heightSize) ”
  &&  “ (0 <= (Znth k sorted_h 0)) ”
  &&  “ ((Znth k sorted_h 0) <= 10000) ”
  &&  “ (0 <= ((Znth k sorted_i 0) - minimumIndex )) ”
  &&  “ (((Znth k sorted_i 0) - minimumIndex ) <= 99999) ”
  &&  “ (0 <= (maximumIndex - (Znth k sorted_i 0) )) ”
  &&  “ ((maximumIndex - (Znth k sorted_i 0) ) <= 99999) ”
  &&  “ (((Znth k sorted_i 0) - minimumIndex ) = (minimumIndex - (Znth k sorted_i 0) )) ”
  &&  “ ((maximumIndex - (Znth k sorted_i 0) ) = ((Znth k sorted_i 0) - maximumIndex )) ”
  &&  “ (((Znth k sorted_i 0) - minimumIndex ) <= (maximumIndex - (Znth k sorted_i 0) )) ”
  &&  “ ((maximumIndex - (Znth k sorted_i 0) ) <= (maximumIndex - (Znth k sorted_i 0) )) ”
  &&  “ ((maximumIndex - (Znth k sorted_i 0) ) = ((Znth k sorted_i 0) - minimumIndex )) ”
  &&  “ (0 <= (maximumIndex - (Znth k sorted_i 0) )) ”
  &&  “ ((maximumIndex - (Znth k sorted_i 0) ) <= 99999) ”
  &&  “ (0 <= maximumArea) ”
  &&  “ (maximumArea <= 999990000) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2 ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i_2 k minimumIndex maximumIndex ) ”
  &&  “ (ProcessedContainerMaximumNLogN l sorted_i_2 k maximumArea ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h_2 )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i_2 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2 )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2 )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 ))
  ||
  (EX (sorted_h_2: (@list Z))  (sorted_i_2: (@list Z))  (buffer_h_2: (@list Z))  (buffer_i_2: (@list Z)) ,
  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (1 <= k) ”
  &&  “ (k < heightSize) ”
  &&  “ ((Znth k sorted_i 0) = (Znth k sorted_i_2 0)) ”
  &&  “ ((Znth k sorted_h 0) = (Znth k sorted_h_2 0)) ”
  &&  “ ((Znth k sorted_h 0) = (Znth (Znth k sorted_i 0) l 0)) ”
  &&  “ (0 <= (Znth k sorted_i 0)) ”
  &&  “ ((Znth k sorted_i 0) < heightSize) ”
  &&  “ (0 <= minimumIndex) ”
  &&  “ (minimumIndex <= maximumIndex) ”
  &&  “ (maximumIndex < heightSize) ”
  &&  “ (0 <= (Znth k sorted_h 0)) ”
  &&  “ ((Znth k sorted_h 0) <= 10000) ”
  &&  “ (0 <= ((Znth k sorted_i 0) - minimumIndex )) ”
  &&  “ (((Znth k sorted_i 0) - minimumIndex ) <= 99999) ”
  &&  “ (0 <= (maximumIndex - (Znth k sorted_i 0) )) ”
  &&  “ ((maximumIndex - (Znth k sorted_i 0) ) <= 99999) ”
  &&  “ (((Znth k sorted_i 0) - minimumIndex ) = ((Znth k sorted_i 0) - minimumIndex )) ”
  &&  “ ((maximumIndex - (Znth k sorted_i 0) ) = (maximumIndex - (Znth k sorted_i 0) )) ”
  &&  “ (((Znth k sorted_i 0) - minimumIndex ) <= (maximumIndex - (Znth k sorted_i 0) )) ”
  &&  “ ((maximumIndex - (Znth k sorted_i 0) ) <= (maximumIndex - (Znth k sorted_i 0) )) ”
  &&  “ ((maximumIndex - (Znth k sorted_i 0) ) = (maximumIndex - (Znth k sorted_i 0) )) ”
  &&  “ (0 <= (maximumIndex - (Znth k sorted_i 0) )) ”
  &&  “ ((maximumIndex - (Znth k sorted_i 0) ) <= 99999) ”
  &&  “ (0 <= maximumArea) ”
  &&  “ (maximumArea <= 999990000) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2 ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i_2 k minimumIndex maximumIndex ) ”
  &&  “ (ProcessedContainerMaximumNLogN l sorted_i_2 k maximumArea ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h_2 )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i_2 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2 )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2 )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 ))
  ||
  (EX (sorted_h_2: (@list Z))  (sorted_i_2: (@list Z))  (buffer_h_2: (@list Z))  (buffer_i_2: (@list Z)) ,
  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (1 <= k) ”
  &&  “ (k < heightSize) ”
  &&  “ ((Znth k sorted_i 0) = (Znth k sorted_i_2 0)) ”
  &&  “ ((Znth k sorted_h 0) = (Znth k sorted_h_2 0)) ”
  &&  “ ((Znth k sorted_h 0) = (Znth (Znth k sorted_i 0) l 0)) ”
  &&  “ (0 <= (Znth k sorted_i 0)) ”
  &&  “ ((Znth k sorted_i 0) < heightSize) ”
  &&  “ (0 <= minimumIndex) ”
  &&  “ (minimumIndex <= maximumIndex) ”
  &&  “ (maximumIndex < heightSize) ”
  &&  “ (0 <= (Znth k sorted_h 0)) ”
  &&  “ ((Znth k sorted_h 0) <= 10000) ”
  &&  “ (0 <= ((Znth k sorted_i 0) - minimumIndex )) ”
  &&  “ (((Znth k sorted_i 0) - minimumIndex ) <= 99999) ”
  &&  “ (0 <= (maximumIndex - (Znth k sorted_i 0) )) ”
  &&  “ ((maximumIndex - (Znth k sorted_i 0) ) <= 99999) ”
  &&  “ (((Znth k sorted_i 0) - minimumIndex ) = ((Znth k sorted_i 0) - minimumIndex )) ”
  &&  “ ((maximumIndex - (Znth k sorted_i 0) ) = (maximumIndex - (Znth k sorted_i 0) )) ”
  &&  “ (((Znth k sorted_i 0) - minimumIndex ) <= (maximumIndex - (Znth k sorted_i 0) )) ”
  &&  “ ((maximumIndex - (Znth k sorted_i 0) ) <= (maximumIndex - (Znth k sorted_i 0) )) ”
  &&  “ ((maximumIndex - (Znth k sorted_i 0) ) = ((Znth k sorted_i 0) - minimumIndex )) ”
  &&  “ (0 <= (maximumIndex - (Znth k sorted_i 0) )) ”
  &&  “ ((maximumIndex - (Znth k sorted_i 0) ) <= 99999) ”
  &&  “ (0 <= maximumArea) ”
  &&  “ (maximumArea <= 999990000) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2 ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i_2 k minimumIndex maximumIndex ) ”
  &&  “ (ProcessedContainerMaximumNLogN l sorted_i_2 k maximumArea ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h_2 )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i_2 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2 )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2 )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 ))
  ||
  (EX (sorted_h_2: (@list Z))  (sorted_i_2: (@list Z))  (buffer_h_2: (@list Z))  (buffer_i_2: (@list Z)) ,
  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (1 <= k) ”
  &&  “ (k < heightSize) ”
  &&  “ ((Znth k sorted_i 0) = (Znth k sorted_i_2 0)) ”
  &&  “ ((Znth k sorted_h 0) = (Znth k sorted_h_2 0)) ”
  &&  “ ((Znth k sorted_h 0) = (Znth (Znth k sorted_i 0) l 0)) ”
  &&  “ (0 <= (Znth k sorted_i 0)) ”
  &&  “ ((Znth k sorted_i 0) < heightSize) ”
  &&  “ (0 <= minimumIndex) ”
  &&  “ (minimumIndex <= maximumIndex) ”
  &&  “ (maximumIndex < heightSize) ”
  &&  “ (0 <= (Znth k sorted_h 0)) ”
  &&  “ ((Znth k sorted_h 0) <= 10000) ”
  &&  “ (0 <= ((Znth k sorted_i 0) - minimumIndex )) ”
  &&  “ (((Znth k sorted_i 0) - minimumIndex ) <= 99999) ”
  &&  “ (0 <= (maximumIndex - (Znth k sorted_i 0) )) ”
  &&  “ ((maximumIndex - (Znth k sorted_i 0) ) <= 99999) ”
  &&  “ (((Znth k sorted_i 0) - minimumIndex ) = ((Znth k sorted_i 0) - minimumIndex )) ”
  &&  “ ((maximumIndex - (Znth k sorted_i 0) ) = ((Znth k sorted_i 0) - maximumIndex )) ”
  &&  “ (((Znth k sorted_i 0) - minimumIndex ) <= (maximumIndex - (Znth k sorted_i 0) )) ”
  &&  “ ((maximumIndex - (Znth k sorted_i 0) ) <= (maximumIndex - (Znth k sorted_i 0) )) ”
  &&  “ ((maximumIndex - (Znth k sorted_i 0) ) = (maximumIndex - (Znth k sorted_i 0) )) ”
  &&  “ (0 <= (maximumIndex - (Znth k sorted_i 0) )) ”
  &&  “ ((maximumIndex - (Znth k sorted_i 0) ) <= 99999) ”
  &&  “ (0 <= maximumArea) ”
  &&  “ (maximumArea <= 999990000) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2 ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i_2 k minimumIndex maximumIndex ) ”
  &&  “ (ProcessedContainerMaximumNLogN l sorted_i_2 k maximumArea ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h_2 )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i_2 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2 )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2 )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 ))
  ||
  (EX (sorted_h_2: (@list Z))  (sorted_i_2: (@list Z))  (buffer_h_2: (@list Z))  (buffer_i_2: (@list Z)) ,
  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (1 <= k) ”
  &&  “ (k < heightSize) ”
  &&  “ ((Znth k sorted_i 0) = (Znth k sorted_i_2 0)) ”
  &&  “ ((Znth k sorted_h 0) = (Znth k sorted_h_2 0)) ”
  &&  “ ((Znth k sorted_h 0) = (Znth (Znth k sorted_i 0) l 0)) ”
  &&  “ (0 <= (Znth k sorted_i 0)) ”
  &&  “ ((Znth k sorted_i 0) < heightSize) ”
  &&  “ (0 <= minimumIndex) ”
  &&  “ (minimumIndex <= maximumIndex) ”
  &&  “ (maximumIndex < heightSize) ”
  &&  “ (0 <= (Znth k sorted_h 0)) ”
  &&  “ ((Znth k sorted_h 0) <= 10000) ”
  &&  “ (0 <= ((Znth k sorted_i 0) - minimumIndex )) ”
  &&  “ (((Znth k sorted_i 0) - minimumIndex ) <= 99999) ”
  &&  “ (0 <= (maximumIndex - (Znth k sorted_i 0) )) ”
  &&  “ ((maximumIndex - (Znth k sorted_i 0) ) <= 99999) ”
  &&  “ (((Znth k sorted_i 0) - minimumIndex ) = ((Znth k sorted_i 0) - minimumIndex )) ”
  &&  “ ((maximumIndex - (Znth k sorted_i 0) ) = ((Znth k sorted_i 0) - maximumIndex )) ”
  &&  “ (((Znth k sorted_i 0) - minimumIndex ) <= (maximumIndex - (Znth k sorted_i 0) )) ”
  &&  “ ((maximumIndex - (Znth k sorted_i 0) ) <= (maximumIndex - (Znth k sorted_i 0) )) ”
  &&  “ ((maximumIndex - (Znth k sorted_i 0) ) = ((Znth k sorted_i 0) - minimumIndex )) ”
  &&  “ (0 <= (maximumIndex - (Znth k sorted_i 0) )) ”
  &&  “ ((maximumIndex - (Znth k sorted_i 0) ) <= 99999) ”
  &&  “ (0 <= maximumArea) ”
  &&  “ (maximumArea <= 999990000) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2 ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i_2 k minimumIndex maximumIndex ) ”
  &&  “ (ProcessedContainerMaximumNLogN l sorted_i_2 k maximumArea ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h_2 )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i_2 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2 )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2 )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 ))
.

Definition maxAreaNLogN_entail_wit_7_1 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index < minimumIndex)) (PreH2 : ((width * currentHeight ) > maximumArea)) (PreH3 : (2 <= heightSize)) (PreH4 : (heightSize <= 100000)) (PreH5 : (((@Zlength Z) (l)) = heightSize)) (PreH6 : (1 <= k)) (PreH7 : (k < heightSize)) (PreH8 : (index = (Znth k sorted_i 0))) (PreH9 : (currentHeight = (Znth k sorted_h 0))) (PreH10 : (currentHeight = (Znth index l 0))) (PreH11 : (0 <= index)) (PreH12 : (index < heightSize)) (PreH13 : (0 <= minimumIndex)) (PreH14 : (minimumIndex <= maximumIndex)) (PreH15 : (maximumIndex < heightSize)) (PreH16 : (0 <= currentHeight)) (PreH17 : (currentHeight <= 10000)) (PreH18 : (0 <= distanceToMinimum)) (PreH19 : (distanceToMinimum <= 99999)) (PreH20 : (0 <= distanceToMaximum)) (PreH21 : (distanceToMaximum <= 99999)) (PreH22 : (distanceToMinimum = (minimumIndex - index ))) (PreH23 : (distanceToMaximum = (maximumIndex - index ))) (PreH24 : (distanceToMinimum <= width)) (PreH25 : (distanceToMaximum <= width)) (PreH26 : (width = distanceToMaximum)) (PreH27 : (0 <= width)) (PreH28 : (width <= 99999)) (PreH29 : (0 <= maximumArea)) (PreH30 : (maximumArea <= 999990000)) (PreH31 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH32 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH33 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH34 : ((@Forall Z) (Z.le (0)) l )) (PreH35 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "area" ) )) # Int  |-> (width * currentHeight ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum)
  **  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "maximumArea" ) )) # Int  |-> (width * currentHeight ))
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  (“ (distanceToMaximum = distanceToMaximum) ”
  &&  “ (distanceToMinimum <= INT_MAX) ”
  &&  “ (maximumIndex <= INT_MAX) ”
  &&  “ (minimumIndex <= INT_MAX) ”
  &&  “ (currentHeight <= INT_MAX) ”
  &&  “ (index <= INT_MAX) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (heightSize <= INT_MAX) ”
  &&  “ ((width * currentHeight ) <= INT_MAX) ”
  &&  “ (distanceToMinimum >= INT_MIN) ”
  &&  “ (maximumIndex >= INT_MIN) ”
  &&  “ (minimumIndex >= INT_MIN) ”
  &&  “ (currentHeight >= INT_MIN) ”
  &&  “ (index >= INT_MIN) ”
  &&  “ (k >= INT_MIN) ”
  &&  “ (heightSize >= INT_MIN) ”
  &&  “ ((width * currentHeight ) >= INT_MIN) ”
  &&  “ (index < minimumIndex) ”
  &&  “ ((width * currentHeight ) > maximumArea) ”
  &&  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (1 <= k) ”
  &&  “ (k < heightSize) ”
  &&  “ (index = (Znth k sorted_i 0)) ”
  &&  “ (currentHeight = (Znth k sorted_h 0)) ”
  &&  “ (currentHeight = (Znth index l 0)) ”
  &&  “ (0 <= index) ”
  &&  “ (index < heightSize) ”
  &&  “ (0 <= minimumIndex) ”
  &&  “ (minimumIndex <= maximumIndex) ”
  &&  “ (maximumIndex < heightSize) ”
  &&  “ (0 <= currentHeight) ”
  &&  “ (currentHeight <= 10000) ”
  &&  “ (0 <= distanceToMinimum) ”
  &&  “ (distanceToMinimum <= 99999) ”
  &&  “ (0 <= distanceToMaximum) ”
  &&  “ (distanceToMaximum <= 99999) ”
  &&  “ (distanceToMinimum = (minimumIndex - index )) ”
  &&  “ (distanceToMaximum = (maximumIndex - index )) ”
  &&  “ (distanceToMinimum <= width) ”
  &&  “ (distanceToMaximum <= width) ”
  &&  “ (width = distanceToMaximum) ”
  &&  “ (0 <= width) ”
  &&  “ (width <= 99999) ”
  &&  “ (0 <= maximumArea) ”
  &&  “ (maximumArea <= 999990000) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex ) ”
  &&  “ (ProcessedContainerMaximumNLogN l sorted_i k maximumArea ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum)
  **  ((( &( "width" ) )) # Int  |-> distanceToMaximum)
  **  ((( &( "area" ) )) # Int  |-> (width * currentHeight ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum)
  **  ((( &( "maximumArea" ) )) # Int  |-> (width * currentHeight ))
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 ))
  ||
  (EX (k_2: Z)  (index_2: Z)  (currentHeight_2: Z)  (minimumIndex_2: Z)  (maximumIndex_2: Z)  (distanceToMinimum_2: Z)  (distanceToMaximum_2: Z)  (width_2: Z)  (maximumArea_2: Z) ,
  “ (distanceToMaximum_2 = distanceToMaximum_2) ”
  &&  “ (distanceToMinimum_2 <= INT_MAX) ”
  &&  “ (maximumIndex_2 <= INT_MAX) ”
  &&  “ (minimumIndex_2 <= INT_MAX) ”
  &&  “ (currentHeight_2 <= INT_MAX) ”
  &&  “ (index_2 <= INT_MAX) ”
  &&  “ (k_2 <= INT_MAX) ”
  &&  “ (heightSize <= INT_MAX) ”
  &&  “ ((width_2 * currentHeight_2 ) <= INT_MAX) ”
  &&  “ (distanceToMinimum_2 >= INT_MIN) ”
  &&  “ (maximumIndex_2 >= INT_MIN) ”
  &&  “ (minimumIndex_2 >= INT_MIN) ”
  &&  “ (currentHeight_2 >= INT_MIN) ”
  &&  “ (index_2 >= INT_MIN) ”
  &&  “ (k_2 >= INT_MIN) ”
  &&  “ (heightSize >= INT_MIN) ”
  &&  “ ((width_2 * currentHeight_2 ) >= INT_MIN) ”
  &&  “ (index_2 < minimumIndex_2) ”
  &&  “ ((width_2 * currentHeight_2 ) > maximumArea_2) ”
  &&  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (1 <= k_2) ”
  &&  “ (k_2 < heightSize) ”
  &&  “ (index_2 = (Znth k_2 sorted_i 0)) ”
  &&  “ (currentHeight_2 = (Znth k_2 sorted_h 0)) ”
  &&  “ (currentHeight_2 = (Znth index_2 l 0)) ”
  &&  “ (0 <= index_2) ”
  &&  “ (index_2 < heightSize) ”
  &&  “ (0 <= minimumIndex_2) ”
  &&  “ (minimumIndex_2 <= maximumIndex_2) ”
  &&  “ (maximumIndex_2 < heightSize) ”
  &&  “ (0 <= currentHeight_2) ”
  &&  “ (currentHeight_2 <= 10000) ”
  &&  “ (0 <= distanceToMinimum_2) ”
  &&  “ (distanceToMinimum_2 <= 99999) ”
  &&  “ (0 <= distanceToMaximum_2) ”
  &&  “ (distanceToMaximum_2 <= 99999) ”
  &&  “ (distanceToMinimum_2 = (minimumIndex_2 - index_2 )) ”
  &&  “ (distanceToMaximum_2 = (maximumIndex_2 - index_2 )) ”
  &&  “ (distanceToMinimum_2 <= width_2) ”
  &&  “ (distanceToMaximum_2 <= width_2) ”
  &&  “ (width_2 = distanceToMinimum_2) ”
  &&  “ (0 <= width_2) ”
  &&  “ (width_2 <= 99999) ”
  &&  “ (0 <= maximumArea_2) ”
  &&  “ (maximumArea_2 <= 999990000) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i k_2 minimumIndex_2 maximumIndex_2 ) ”
  &&  “ (ProcessedContainerMaximumNLogN l sorted_i k_2 maximumArea_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum_2)
  **  ((( &( "width" ) )) # Int  |-> distanceToMaximum_2)
  **  ((( &( "area" ) )) # Int  |-> (width_2 * currentHeight_2 ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "index" ) )) # Int  |-> index_2)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight_2)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex_2)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex_2)
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum_2)
  **  ((( &( "maximumArea" ) )) # Int  |-> (width_2 * currentHeight_2 ))
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 ))
  ||
  (EX (k_2: Z)  (index_2: Z)  (currentHeight_2: Z)  (minimumIndex_2: Z)  (maximumIndex_2: Z)  (distanceToMinimum_2: Z)  (distanceToMaximum_2: Z)  (width_2: Z)  (maximumArea_2: Z) ,
  “ (distanceToMaximum_2 = distanceToMaximum_2) ”
  &&  “ (maximumArea_2 <= INT_MAX) ”
  &&  “ (distanceToMinimum_2 <= INT_MAX) ”
  &&  “ (maximumIndex_2 <= INT_MAX) ”
  &&  “ (minimumIndex_2 <= INT_MAX) ”
  &&  “ (currentHeight_2 <= INT_MAX) ”
  &&  “ (index_2 <= INT_MAX) ”
  &&  “ (k_2 <= INT_MAX) ”
  &&  “ (heightSize <= INT_MAX) ”
  &&  “ ((width_2 * currentHeight_2 ) <= INT_MAX) ”
  &&  “ (maximumArea_2 >= INT_MIN) ”
  &&  “ (distanceToMinimum_2 >= INT_MIN) ”
  &&  “ (maximumIndex_2 >= INT_MIN) ”
  &&  “ (minimumIndex_2 >= INT_MIN) ”
  &&  “ (currentHeight_2 >= INT_MIN) ”
  &&  “ (index_2 >= INT_MIN) ”
  &&  “ (k_2 >= INT_MIN) ”
  &&  “ (heightSize >= INT_MIN) ”
  &&  “ ((width_2 * currentHeight_2 ) >= INT_MIN) ”
  &&  “ (index_2 < minimumIndex_2) ”
  &&  “ ((width_2 * currentHeight_2 ) <= maximumArea_2) ”
  &&  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (1 <= k_2) ”
  &&  “ (k_2 < heightSize) ”
  &&  “ (index_2 = (Znth k_2 sorted_i 0)) ”
  &&  “ (currentHeight_2 = (Znth k_2 sorted_h 0)) ”
  &&  “ (currentHeight_2 = (Znth index_2 l 0)) ”
  &&  “ (0 <= index_2) ”
  &&  “ (index_2 < heightSize) ”
  &&  “ (0 <= minimumIndex_2) ”
  &&  “ (minimumIndex_2 <= maximumIndex_2) ”
  &&  “ (maximumIndex_2 < heightSize) ”
  &&  “ (0 <= currentHeight_2) ”
  &&  “ (currentHeight_2 <= 10000) ”
  &&  “ (0 <= distanceToMinimum_2) ”
  &&  “ (distanceToMinimum_2 <= 99999) ”
  &&  “ (0 <= distanceToMaximum_2) ”
  &&  “ (distanceToMaximum_2 <= 99999) ”
  &&  “ (distanceToMinimum_2 = (minimumIndex_2 - index_2 )) ”
  &&  “ (distanceToMaximum_2 = (maximumIndex_2 - index_2 )) ”
  &&  “ (distanceToMinimum_2 <= width_2) ”
  &&  “ (distanceToMaximum_2 <= width_2) ”
  &&  “ (width_2 = distanceToMinimum_2) ”
  &&  “ (0 <= width_2) ”
  &&  “ (width_2 <= 99999) ”
  &&  “ (0 <= maximumArea_2) ”
  &&  “ (maximumArea_2 <= 999990000) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i k_2 minimumIndex_2 maximumIndex_2 ) ”
  &&  “ (ProcessedContainerMaximumNLogN l sorted_i k_2 maximumArea_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum_2)
  **  ((( &( "width" ) )) # Int  |-> distanceToMaximum_2)
  **  ((( &( "area" ) )) # Int  |-> (width_2 * currentHeight_2 ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "index" ) )) # Int  |-> index_2)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight_2)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex_2)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex_2)
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum_2)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea_2)
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 ))
.

Definition maxAreaNLogN_entail_wit_7_2 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index < minimumIndex)) (PreH2 : ((width * currentHeight ) > maximumArea)) (PreH3 : (2 <= heightSize)) (PreH4 : (heightSize <= 100000)) (PreH5 : (((@Zlength Z) (l)) = heightSize)) (PreH6 : (1 <= k)) (PreH7 : (k < heightSize)) (PreH8 : (index = (Znth k sorted_i 0))) (PreH9 : (currentHeight = (Znth k sorted_h 0))) (PreH10 : (currentHeight = (Znth index l 0))) (PreH11 : (0 <= index)) (PreH12 : (index < heightSize)) (PreH13 : (0 <= minimumIndex)) (PreH14 : (minimumIndex <= maximumIndex)) (PreH15 : (maximumIndex < heightSize)) (PreH16 : (0 <= currentHeight)) (PreH17 : (currentHeight <= 10000)) (PreH18 : (0 <= distanceToMinimum)) (PreH19 : (distanceToMinimum <= 99999)) (PreH20 : (0 <= distanceToMaximum)) (PreH21 : (distanceToMaximum <= 99999)) (PreH22 : (distanceToMinimum = (minimumIndex - index ))) (PreH23 : (distanceToMaximum = (maximumIndex - index ))) (PreH24 : (distanceToMinimum <= width)) (PreH25 : (distanceToMaximum <= width)) (PreH26 : (width = distanceToMinimum)) (PreH27 : (0 <= width)) (PreH28 : (width <= 99999)) (PreH29 : (0 <= maximumArea)) (PreH30 : (maximumArea <= 999990000)) (PreH31 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH32 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH33 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH34 : ((@Forall Z) (Z.le (0)) l )) (PreH35 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "area" ) )) # Int  |-> (width * currentHeight ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum)
  **  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "maximumArea" ) )) # Int  |-> (width * currentHeight ))
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  (EX (k_2: Z)  (index_2: Z)  (currentHeight_2: Z)  (minimumIndex_2: Z)  (maximumIndex_2: Z)  (distanceToMinimum_2: Z)  (distanceToMaximum_2: Z)  (width_2: Z)  (maximumArea_2: Z) ,
  “ (distanceToMaximum_2 = distanceToMaximum_2) ”
  &&  “ (distanceToMinimum_2 <= INT_MAX) ”
  &&  “ (maximumIndex_2 <= INT_MAX) ”
  &&  “ (minimumIndex_2 <= INT_MAX) ”
  &&  “ (currentHeight_2 <= INT_MAX) ”
  &&  “ (index_2 <= INT_MAX) ”
  &&  “ (k_2 <= INT_MAX) ”
  &&  “ (heightSize <= INT_MAX) ”
  &&  “ ((width_2 * currentHeight_2 ) <= INT_MAX) ”
  &&  “ (distanceToMinimum_2 >= INT_MIN) ”
  &&  “ (maximumIndex_2 >= INT_MIN) ”
  &&  “ (minimumIndex_2 >= INT_MIN) ”
  &&  “ (currentHeight_2 >= INT_MIN) ”
  &&  “ (index_2 >= INT_MIN) ”
  &&  “ (k_2 >= INT_MIN) ”
  &&  “ (heightSize >= INT_MIN) ”
  &&  “ ((width_2 * currentHeight_2 ) >= INT_MIN) ”
  &&  “ (index_2 < minimumIndex_2) ”
  &&  “ ((width_2 * currentHeight_2 ) > maximumArea_2) ”
  &&  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (1 <= k_2) ”
  &&  “ (k_2 < heightSize) ”
  &&  “ (index_2 = (Znth k_2 sorted_i 0)) ”
  &&  “ (currentHeight_2 = (Znth k_2 sorted_h 0)) ”
  &&  “ (currentHeight_2 = (Znth index_2 l 0)) ”
  &&  “ (0 <= index_2) ”
  &&  “ (index_2 < heightSize) ”
  &&  “ (0 <= minimumIndex_2) ”
  &&  “ (minimumIndex_2 <= maximumIndex_2) ”
  &&  “ (maximumIndex_2 < heightSize) ”
  &&  “ (0 <= currentHeight_2) ”
  &&  “ (currentHeight_2 <= 10000) ”
  &&  “ (0 <= distanceToMinimum_2) ”
  &&  “ (distanceToMinimum_2 <= 99999) ”
  &&  “ (0 <= distanceToMaximum_2) ”
  &&  “ (distanceToMaximum_2 <= 99999) ”
  &&  “ (distanceToMinimum_2 = (minimumIndex_2 - index_2 )) ”
  &&  “ (distanceToMaximum_2 = (maximumIndex_2 - index_2 )) ”
  &&  “ (distanceToMinimum_2 <= width_2) ”
  &&  “ (distanceToMaximum_2 <= width_2) ”
  &&  “ (width_2 = distanceToMaximum_2) ”
  &&  “ (0 <= width_2) ”
  &&  “ (width_2 <= 99999) ”
  &&  “ (0 <= maximumArea_2) ”
  &&  “ (maximumArea_2 <= 999990000) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i k_2 minimumIndex_2 maximumIndex_2 ) ”
  &&  “ (ProcessedContainerMaximumNLogN l sorted_i k_2 maximumArea_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum_2)
  **  ((( &( "width" ) )) # Int  |-> distanceToMaximum_2)
  **  ((( &( "area" ) )) # Int  |-> (width_2 * currentHeight_2 ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "index" ) )) # Int  |-> index_2)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight_2)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex_2)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex_2)
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum_2)
  **  ((( &( "maximumArea" ) )) # Int  |-> (width_2 * currentHeight_2 ))
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 ))
  ||
  (“ (distanceToMaximum = distanceToMaximum) ”
  &&  “ (distanceToMinimum <= INT_MAX) ”
  &&  “ (maximumIndex <= INT_MAX) ”
  &&  “ (minimumIndex <= INT_MAX) ”
  &&  “ (currentHeight <= INT_MAX) ”
  &&  “ (index <= INT_MAX) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (heightSize <= INT_MAX) ”
  &&  “ ((width * currentHeight ) <= INT_MAX) ”
  &&  “ (distanceToMinimum >= INT_MIN) ”
  &&  “ (maximumIndex >= INT_MIN) ”
  &&  “ (minimumIndex >= INT_MIN) ”
  &&  “ (currentHeight >= INT_MIN) ”
  &&  “ (index >= INT_MIN) ”
  &&  “ (k >= INT_MIN) ”
  &&  “ (heightSize >= INT_MIN) ”
  &&  “ ((width * currentHeight ) >= INT_MIN) ”
  &&  “ (index < minimumIndex) ”
  &&  “ ((width * currentHeight ) > maximumArea) ”
  &&  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (1 <= k) ”
  &&  “ (k < heightSize) ”
  &&  “ (index = (Znth k sorted_i 0)) ”
  &&  “ (currentHeight = (Znth k sorted_h 0)) ”
  &&  “ (currentHeight = (Znth index l 0)) ”
  &&  “ (0 <= index) ”
  &&  “ (index < heightSize) ”
  &&  “ (0 <= minimumIndex) ”
  &&  “ (minimumIndex <= maximumIndex) ”
  &&  “ (maximumIndex < heightSize) ”
  &&  “ (0 <= currentHeight) ”
  &&  “ (currentHeight <= 10000) ”
  &&  “ (0 <= distanceToMinimum) ”
  &&  “ (distanceToMinimum <= 99999) ”
  &&  “ (0 <= distanceToMaximum) ”
  &&  “ (distanceToMaximum <= 99999) ”
  &&  “ (distanceToMinimum = (minimumIndex - index )) ”
  &&  “ (distanceToMaximum = (maximumIndex - index )) ”
  &&  “ (distanceToMinimum <= width) ”
  &&  “ (distanceToMaximum <= width) ”
  &&  “ (width = distanceToMinimum) ”
  &&  “ (0 <= width) ”
  &&  “ (width <= 99999) ”
  &&  “ (0 <= maximumArea) ”
  &&  “ (maximumArea <= 999990000) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex ) ”
  &&  “ (ProcessedContainerMaximumNLogN l sorted_i k maximumArea ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum)
  **  ((( &( "width" ) )) # Int  |-> distanceToMaximum)
  **  ((( &( "area" ) )) # Int  |-> (width * currentHeight ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum)
  **  ((( &( "maximumArea" ) )) # Int  |-> (width * currentHeight ))
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 ))
  ||
  (EX (k_2: Z)  (index_2: Z)  (currentHeight_2: Z)  (minimumIndex_2: Z)  (maximumIndex_2: Z)  (distanceToMinimum_2: Z)  (distanceToMaximum_2: Z)  (width_2: Z)  (maximumArea_2: Z) ,
  “ (distanceToMaximum_2 = distanceToMaximum_2) ”
  &&  “ (maximumArea_2 <= INT_MAX) ”
  &&  “ (distanceToMinimum_2 <= INT_MAX) ”
  &&  “ (maximumIndex_2 <= INT_MAX) ”
  &&  “ (minimumIndex_2 <= INT_MAX) ”
  &&  “ (currentHeight_2 <= INT_MAX) ”
  &&  “ (index_2 <= INT_MAX) ”
  &&  “ (k_2 <= INT_MAX) ”
  &&  “ (heightSize <= INT_MAX) ”
  &&  “ ((width_2 * currentHeight_2 ) <= INT_MAX) ”
  &&  “ (maximumArea_2 >= INT_MIN) ”
  &&  “ (distanceToMinimum_2 >= INT_MIN) ”
  &&  “ (maximumIndex_2 >= INT_MIN) ”
  &&  “ (minimumIndex_2 >= INT_MIN) ”
  &&  “ (currentHeight_2 >= INT_MIN) ”
  &&  “ (index_2 >= INT_MIN) ”
  &&  “ (k_2 >= INT_MIN) ”
  &&  “ (heightSize >= INT_MIN) ”
  &&  “ ((width_2 * currentHeight_2 ) >= INT_MIN) ”
  &&  “ (index_2 < minimumIndex_2) ”
  &&  “ ((width_2 * currentHeight_2 ) <= maximumArea_2) ”
  &&  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (1 <= k_2) ”
  &&  “ (k_2 < heightSize) ”
  &&  “ (index_2 = (Znth k_2 sorted_i 0)) ”
  &&  “ (currentHeight_2 = (Znth k_2 sorted_h 0)) ”
  &&  “ (currentHeight_2 = (Znth index_2 l 0)) ”
  &&  “ (0 <= index_2) ”
  &&  “ (index_2 < heightSize) ”
  &&  “ (0 <= minimumIndex_2) ”
  &&  “ (minimumIndex_2 <= maximumIndex_2) ”
  &&  “ (maximumIndex_2 < heightSize) ”
  &&  “ (0 <= currentHeight_2) ”
  &&  “ (currentHeight_2 <= 10000) ”
  &&  “ (0 <= distanceToMinimum_2) ”
  &&  “ (distanceToMinimum_2 <= 99999) ”
  &&  “ (0 <= distanceToMaximum_2) ”
  &&  “ (distanceToMaximum_2 <= 99999) ”
  &&  “ (distanceToMinimum_2 = (minimumIndex_2 - index_2 )) ”
  &&  “ (distanceToMaximum_2 = (maximumIndex_2 - index_2 )) ”
  &&  “ (distanceToMinimum_2 <= width_2) ”
  &&  “ (distanceToMaximum_2 <= width_2) ”
  &&  “ (width_2 = distanceToMaximum_2) ”
  &&  “ (0 <= width_2) ”
  &&  “ (width_2 <= 99999) ”
  &&  “ (0 <= maximumArea_2) ”
  &&  “ (maximumArea_2 <= 999990000) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i k_2 minimumIndex_2 maximumIndex_2 ) ”
  &&  “ (ProcessedContainerMaximumNLogN l sorted_i k_2 maximumArea_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum_2)
  **  ((( &( "width" ) )) # Int  |-> distanceToMaximum_2)
  **  ((( &( "area" ) )) # Int  |-> (width_2 * currentHeight_2 ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "index" ) )) # Int  |-> index_2)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight_2)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex_2)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex_2)
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum_2)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea_2)
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 ))
.

Definition maxAreaNLogN_entail_wit_7_3 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index < minimumIndex)) (PreH2 : ((width * currentHeight ) <= maximumArea)) (PreH3 : (2 <= heightSize)) (PreH4 : (heightSize <= 100000)) (PreH5 : (((@Zlength Z) (l)) = heightSize)) (PreH6 : (1 <= k)) (PreH7 : (k < heightSize)) (PreH8 : (index = (Znth k sorted_i 0))) (PreH9 : (currentHeight = (Znth k sorted_h 0))) (PreH10 : (currentHeight = (Znth index l 0))) (PreH11 : (0 <= index)) (PreH12 : (index < heightSize)) (PreH13 : (0 <= minimumIndex)) (PreH14 : (minimumIndex <= maximumIndex)) (PreH15 : (maximumIndex < heightSize)) (PreH16 : (0 <= currentHeight)) (PreH17 : (currentHeight <= 10000)) (PreH18 : (0 <= distanceToMinimum)) (PreH19 : (distanceToMinimum <= 99999)) (PreH20 : (0 <= distanceToMaximum)) (PreH21 : (distanceToMaximum <= 99999)) (PreH22 : (distanceToMinimum = (minimumIndex - index ))) (PreH23 : (distanceToMaximum = (maximumIndex - index ))) (PreH24 : (distanceToMinimum <= width)) (PreH25 : (distanceToMaximum <= width)) (PreH26 : (width = distanceToMaximum)) (PreH27 : (0 <= width)) (PreH28 : (width <= 99999)) (PreH29 : (0 <= maximumArea)) (PreH30 : (maximumArea <= 999990000)) (PreH31 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH32 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH33 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH34 : ((@Forall Z) (Z.le (0)) l )) (PreH35 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "area" ) )) # Int  |-> (width * currentHeight ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum)
  **  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  (EX (k_2: Z)  (index_2: Z)  (currentHeight_2: Z)  (minimumIndex_2: Z)  (maximumIndex_2: Z)  (distanceToMinimum_2: Z)  (distanceToMaximum_2: Z)  (width_2: Z)  (maximumArea_2: Z) ,
  “ (distanceToMaximum_2 = distanceToMaximum_2) ”
  &&  “ (distanceToMinimum_2 <= INT_MAX) ”
  &&  “ (maximumIndex_2 <= INT_MAX) ”
  &&  “ (minimumIndex_2 <= INT_MAX) ”
  &&  “ (currentHeight_2 <= INT_MAX) ”
  &&  “ (index_2 <= INT_MAX) ”
  &&  “ (k_2 <= INT_MAX) ”
  &&  “ (heightSize <= INT_MAX) ”
  &&  “ ((width_2 * currentHeight_2 ) <= INT_MAX) ”
  &&  “ (distanceToMinimum_2 >= INT_MIN) ”
  &&  “ (maximumIndex_2 >= INT_MIN) ”
  &&  “ (minimumIndex_2 >= INT_MIN) ”
  &&  “ (currentHeight_2 >= INT_MIN) ”
  &&  “ (index_2 >= INT_MIN) ”
  &&  “ (k_2 >= INT_MIN) ”
  &&  “ (heightSize >= INT_MIN) ”
  &&  “ ((width_2 * currentHeight_2 ) >= INT_MIN) ”
  &&  “ (index_2 < minimumIndex_2) ”
  &&  “ ((width_2 * currentHeight_2 ) > maximumArea_2) ”
  &&  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (1 <= k_2) ”
  &&  “ (k_2 < heightSize) ”
  &&  “ (index_2 = (Znth k_2 sorted_i 0)) ”
  &&  “ (currentHeight_2 = (Znth k_2 sorted_h 0)) ”
  &&  “ (currentHeight_2 = (Znth index_2 l 0)) ”
  &&  “ (0 <= index_2) ”
  &&  “ (index_2 < heightSize) ”
  &&  “ (0 <= minimumIndex_2) ”
  &&  “ (minimumIndex_2 <= maximumIndex_2) ”
  &&  “ (maximumIndex_2 < heightSize) ”
  &&  “ (0 <= currentHeight_2) ”
  &&  “ (currentHeight_2 <= 10000) ”
  &&  “ (0 <= distanceToMinimum_2) ”
  &&  “ (distanceToMinimum_2 <= 99999) ”
  &&  “ (0 <= distanceToMaximum_2) ”
  &&  “ (distanceToMaximum_2 <= 99999) ”
  &&  “ (distanceToMinimum_2 = (minimumIndex_2 - index_2 )) ”
  &&  “ (distanceToMaximum_2 = (maximumIndex_2 - index_2 )) ”
  &&  “ (distanceToMinimum_2 <= width_2) ”
  &&  “ (distanceToMaximum_2 <= width_2) ”
  &&  “ (width_2 = distanceToMinimum_2) ”
  &&  “ (0 <= width_2) ”
  &&  “ (width_2 <= 99999) ”
  &&  “ (0 <= maximumArea_2) ”
  &&  “ (maximumArea_2 <= 999990000) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i k_2 minimumIndex_2 maximumIndex_2 ) ”
  &&  “ (ProcessedContainerMaximumNLogN l sorted_i k_2 maximumArea_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum_2)
  **  ((( &( "width" ) )) # Int  |-> distanceToMaximum_2)
  **  ((( &( "area" ) )) # Int  |-> (width_2 * currentHeight_2 ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "index" ) )) # Int  |-> index_2)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight_2)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex_2)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex_2)
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum_2)
  **  ((( &( "maximumArea" ) )) # Int  |-> (width_2 * currentHeight_2 ))
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 ))
  ||
  (“ (distanceToMaximum = distanceToMaximum) ”
  &&  “ (maximumArea <= INT_MAX) ”
  &&  “ (distanceToMinimum <= INT_MAX) ”
  &&  “ (maximumIndex <= INT_MAX) ”
  &&  “ (minimumIndex <= INT_MAX) ”
  &&  “ (currentHeight <= INT_MAX) ”
  &&  “ (index <= INT_MAX) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (heightSize <= INT_MAX) ”
  &&  “ ((width * currentHeight ) <= INT_MAX) ”
  &&  “ (maximumArea >= INT_MIN) ”
  &&  “ (distanceToMinimum >= INT_MIN) ”
  &&  “ (maximumIndex >= INT_MIN) ”
  &&  “ (minimumIndex >= INT_MIN) ”
  &&  “ (currentHeight >= INT_MIN) ”
  &&  “ (index >= INT_MIN) ”
  &&  “ (k >= INT_MIN) ”
  &&  “ (heightSize >= INT_MIN) ”
  &&  “ ((width * currentHeight ) >= INT_MIN) ”
  &&  “ (index < minimumIndex) ”
  &&  “ ((width * currentHeight ) <= maximumArea) ”
  &&  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (1 <= k) ”
  &&  “ (k < heightSize) ”
  &&  “ (index = (Znth k sorted_i 0)) ”
  &&  “ (currentHeight = (Znth k sorted_h 0)) ”
  &&  “ (currentHeight = (Znth index l 0)) ”
  &&  “ (0 <= index) ”
  &&  “ (index < heightSize) ”
  &&  “ (0 <= minimumIndex) ”
  &&  “ (minimumIndex <= maximumIndex) ”
  &&  “ (maximumIndex < heightSize) ”
  &&  “ (0 <= currentHeight) ”
  &&  “ (currentHeight <= 10000) ”
  &&  “ (0 <= distanceToMinimum) ”
  &&  “ (distanceToMinimum <= 99999) ”
  &&  “ (0 <= distanceToMaximum) ”
  &&  “ (distanceToMaximum <= 99999) ”
  &&  “ (distanceToMinimum = (minimumIndex - index )) ”
  &&  “ (distanceToMaximum = (maximumIndex - index )) ”
  &&  “ (distanceToMinimum <= width) ”
  &&  “ (distanceToMaximum <= width) ”
  &&  “ (width = distanceToMaximum) ”
  &&  “ (0 <= width) ”
  &&  “ (width <= 99999) ”
  &&  “ (0 <= maximumArea) ”
  &&  “ (maximumArea <= 999990000) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex ) ”
  &&  “ (ProcessedContainerMaximumNLogN l sorted_i k maximumArea ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum)
  **  ((( &( "width" ) )) # Int  |-> distanceToMaximum)
  **  ((( &( "area" ) )) # Int  |-> (width * currentHeight ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 ))
  ||
  (EX (k_2: Z)  (index_2: Z)  (currentHeight_2: Z)  (minimumIndex_2: Z)  (maximumIndex_2: Z)  (distanceToMinimum_2: Z)  (distanceToMaximum_2: Z)  (width_2: Z)  (maximumArea_2: Z) ,
  “ (distanceToMaximum_2 = distanceToMaximum_2) ”
  &&  “ (maximumArea_2 <= INT_MAX) ”
  &&  “ (distanceToMinimum_2 <= INT_MAX) ”
  &&  “ (maximumIndex_2 <= INT_MAX) ”
  &&  “ (minimumIndex_2 <= INT_MAX) ”
  &&  “ (currentHeight_2 <= INT_MAX) ”
  &&  “ (index_2 <= INT_MAX) ”
  &&  “ (k_2 <= INT_MAX) ”
  &&  “ (heightSize <= INT_MAX) ”
  &&  “ ((width_2 * currentHeight_2 ) <= INT_MAX) ”
  &&  “ (maximumArea_2 >= INT_MIN) ”
  &&  “ (distanceToMinimum_2 >= INT_MIN) ”
  &&  “ (maximumIndex_2 >= INT_MIN) ”
  &&  “ (minimumIndex_2 >= INT_MIN) ”
  &&  “ (currentHeight_2 >= INT_MIN) ”
  &&  “ (index_2 >= INT_MIN) ”
  &&  “ (k_2 >= INT_MIN) ”
  &&  “ (heightSize >= INT_MIN) ”
  &&  “ ((width_2 * currentHeight_2 ) >= INT_MIN) ”
  &&  “ (index_2 < minimumIndex_2) ”
  &&  “ ((width_2 * currentHeight_2 ) <= maximumArea_2) ”
  &&  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (1 <= k_2) ”
  &&  “ (k_2 < heightSize) ”
  &&  “ (index_2 = (Znth k_2 sorted_i 0)) ”
  &&  “ (currentHeight_2 = (Znth k_2 sorted_h 0)) ”
  &&  “ (currentHeight_2 = (Znth index_2 l 0)) ”
  &&  “ (0 <= index_2) ”
  &&  “ (index_2 < heightSize) ”
  &&  “ (0 <= minimumIndex_2) ”
  &&  “ (minimumIndex_2 <= maximumIndex_2) ”
  &&  “ (maximumIndex_2 < heightSize) ”
  &&  “ (0 <= currentHeight_2) ”
  &&  “ (currentHeight_2 <= 10000) ”
  &&  “ (0 <= distanceToMinimum_2) ”
  &&  “ (distanceToMinimum_2 <= 99999) ”
  &&  “ (0 <= distanceToMaximum_2) ”
  &&  “ (distanceToMaximum_2 <= 99999) ”
  &&  “ (distanceToMinimum_2 = (minimumIndex_2 - index_2 )) ”
  &&  “ (distanceToMaximum_2 = (maximumIndex_2 - index_2 )) ”
  &&  “ (distanceToMinimum_2 <= width_2) ”
  &&  “ (distanceToMaximum_2 <= width_2) ”
  &&  “ (width_2 = distanceToMinimum_2) ”
  &&  “ (0 <= width_2) ”
  &&  “ (width_2 <= 99999) ”
  &&  “ (0 <= maximumArea_2) ”
  &&  “ (maximumArea_2 <= 999990000) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i k_2 minimumIndex_2 maximumIndex_2 ) ”
  &&  “ (ProcessedContainerMaximumNLogN l sorted_i k_2 maximumArea_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum_2)
  **  ((( &( "width" ) )) # Int  |-> distanceToMaximum_2)
  **  ((( &( "area" ) )) # Int  |-> (width_2 * currentHeight_2 ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "index" ) )) # Int  |-> index_2)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight_2)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex_2)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex_2)
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum_2)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea_2)
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 ))
.

Definition maxAreaNLogN_entail_wit_7_4 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index < minimumIndex)) (PreH2 : ((width * currentHeight ) <= maximumArea)) (PreH3 : (2 <= heightSize)) (PreH4 : (heightSize <= 100000)) (PreH5 : (((@Zlength Z) (l)) = heightSize)) (PreH6 : (1 <= k)) (PreH7 : (k < heightSize)) (PreH8 : (index = (Znth k sorted_i 0))) (PreH9 : (currentHeight = (Znth k sorted_h 0))) (PreH10 : (currentHeight = (Znth index l 0))) (PreH11 : (0 <= index)) (PreH12 : (index < heightSize)) (PreH13 : (0 <= minimumIndex)) (PreH14 : (minimumIndex <= maximumIndex)) (PreH15 : (maximumIndex < heightSize)) (PreH16 : (0 <= currentHeight)) (PreH17 : (currentHeight <= 10000)) (PreH18 : (0 <= distanceToMinimum)) (PreH19 : (distanceToMinimum <= 99999)) (PreH20 : (0 <= distanceToMaximum)) (PreH21 : (distanceToMaximum <= 99999)) (PreH22 : (distanceToMinimum = (minimumIndex - index ))) (PreH23 : (distanceToMaximum = (maximumIndex - index ))) (PreH24 : (distanceToMinimum <= width)) (PreH25 : (distanceToMaximum <= width)) (PreH26 : (width = distanceToMinimum)) (PreH27 : (0 <= width)) (PreH28 : (width <= 99999)) (PreH29 : (0 <= maximumArea)) (PreH30 : (maximumArea <= 999990000)) (PreH31 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH32 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH33 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH34 : ((@Forall Z) (Z.le (0)) l )) (PreH35 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "area" ) )) # Int  |-> (width * currentHeight ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum)
  **  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  (EX (k_2: Z)  (index_2: Z)  (currentHeight_2: Z)  (minimumIndex_2: Z)  (maximumIndex_2: Z)  (distanceToMinimum_2: Z)  (distanceToMaximum_2: Z)  (width_2: Z)  (maximumArea_2: Z) ,
  “ (distanceToMaximum_2 = distanceToMaximum_2) ”
  &&  “ (distanceToMinimum_2 <= INT_MAX) ”
  &&  “ (maximumIndex_2 <= INT_MAX) ”
  &&  “ (minimumIndex_2 <= INT_MAX) ”
  &&  “ (currentHeight_2 <= INT_MAX) ”
  &&  “ (index_2 <= INT_MAX) ”
  &&  “ (k_2 <= INT_MAX) ”
  &&  “ (heightSize <= INT_MAX) ”
  &&  “ ((width_2 * currentHeight_2 ) <= INT_MAX) ”
  &&  “ (distanceToMinimum_2 >= INT_MIN) ”
  &&  “ (maximumIndex_2 >= INT_MIN) ”
  &&  “ (minimumIndex_2 >= INT_MIN) ”
  &&  “ (currentHeight_2 >= INT_MIN) ”
  &&  “ (index_2 >= INT_MIN) ”
  &&  “ (k_2 >= INT_MIN) ”
  &&  “ (heightSize >= INT_MIN) ”
  &&  “ ((width_2 * currentHeight_2 ) >= INT_MIN) ”
  &&  “ (index_2 < minimumIndex_2) ”
  &&  “ ((width_2 * currentHeight_2 ) > maximumArea_2) ”
  &&  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (1 <= k_2) ”
  &&  “ (k_2 < heightSize) ”
  &&  “ (index_2 = (Znth k_2 sorted_i 0)) ”
  &&  “ (currentHeight_2 = (Znth k_2 sorted_h 0)) ”
  &&  “ (currentHeight_2 = (Znth index_2 l 0)) ”
  &&  “ (0 <= index_2) ”
  &&  “ (index_2 < heightSize) ”
  &&  “ (0 <= minimumIndex_2) ”
  &&  “ (minimumIndex_2 <= maximumIndex_2) ”
  &&  “ (maximumIndex_2 < heightSize) ”
  &&  “ (0 <= currentHeight_2) ”
  &&  “ (currentHeight_2 <= 10000) ”
  &&  “ (0 <= distanceToMinimum_2) ”
  &&  “ (distanceToMinimum_2 <= 99999) ”
  &&  “ (0 <= distanceToMaximum_2) ”
  &&  “ (distanceToMaximum_2 <= 99999) ”
  &&  “ (distanceToMinimum_2 = (minimumIndex_2 - index_2 )) ”
  &&  “ (distanceToMaximum_2 = (maximumIndex_2 - index_2 )) ”
  &&  “ (distanceToMinimum_2 <= width_2) ”
  &&  “ (distanceToMaximum_2 <= width_2) ”
  &&  “ (width_2 = distanceToMaximum_2) ”
  &&  “ (0 <= width_2) ”
  &&  “ (width_2 <= 99999) ”
  &&  “ (0 <= maximumArea_2) ”
  &&  “ (maximumArea_2 <= 999990000) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i k_2 minimumIndex_2 maximumIndex_2 ) ”
  &&  “ (ProcessedContainerMaximumNLogN l sorted_i k_2 maximumArea_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum_2)
  **  ((( &( "width" ) )) # Int  |-> distanceToMaximum_2)
  **  ((( &( "area" ) )) # Int  |-> (width_2 * currentHeight_2 ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "index" ) )) # Int  |-> index_2)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight_2)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex_2)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex_2)
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum_2)
  **  ((( &( "maximumArea" ) )) # Int  |-> (width_2 * currentHeight_2 ))
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 ))
  ||
  (EX (k_2: Z)  (index_2: Z)  (currentHeight_2: Z)  (minimumIndex_2: Z)  (maximumIndex_2: Z)  (distanceToMinimum_2: Z)  (distanceToMaximum_2: Z)  (width_2: Z)  (maximumArea_2: Z) ,
  “ (distanceToMaximum_2 = distanceToMaximum_2) ”
  &&  “ (maximumArea_2 <= INT_MAX) ”
  &&  “ (distanceToMinimum_2 <= INT_MAX) ”
  &&  “ (maximumIndex_2 <= INT_MAX) ”
  &&  “ (minimumIndex_2 <= INT_MAX) ”
  &&  “ (currentHeight_2 <= INT_MAX) ”
  &&  “ (index_2 <= INT_MAX) ”
  &&  “ (k_2 <= INT_MAX) ”
  &&  “ (heightSize <= INT_MAX) ”
  &&  “ ((width_2 * currentHeight_2 ) <= INT_MAX) ”
  &&  “ (maximumArea_2 >= INT_MIN) ”
  &&  “ (distanceToMinimum_2 >= INT_MIN) ”
  &&  “ (maximumIndex_2 >= INT_MIN) ”
  &&  “ (minimumIndex_2 >= INT_MIN) ”
  &&  “ (currentHeight_2 >= INT_MIN) ”
  &&  “ (index_2 >= INT_MIN) ”
  &&  “ (k_2 >= INT_MIN) ”
  &&  “ (heightSize >= INT_MIN) ”
  &&  “ ((width_2 * currentHeight_2 ) >= INT_MIN) ”
  &&  “ (index_2 < minimumIndex_2) ”
  &&  “ ((width_2 * currentHeight_2 ) <= maximumArea_2) ”
  &&  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (1 <= k_2) ”
  &&  “ (k_2 < heightSize) ”
  &&  “ (index_2 = (Znth k_2 sorted_i 0)) ”
  &&  “ (currentHeight_2 = (Znth k_2 sorted_h 0)) ”
  &&  “ (currentHeight_2 = (Znth index_2 l 0)) ”
  &&  “ (0 <= index_2) ”
  &&  “ (index_2 < heightSize) ”
  &&  “ (0 <= minimumIndex_2) ”
  &&  “ (minimumIndex_2 <= maximumIndex_2) ”
  &&  “ (maximumIndex_2 < heightSize) ”
  &&  “ (0 <= currentHeight_2) ”
  &&  “ (currentHeight_2 <= 10000) ”
  &&  “ (0 <= distanceToMinimum_2) ”
  &&  “ (distanceToMinimum_2 <= 99999) ”
  &&  “ (0 <= distanceToMaximum_2) ”
  &&  “ (distanceToMaximum_2 <= 99999) ”
  &&  “ (distanceToMinimum_2 = (minimumIndex_2 - index_2 )) ”
  &&  “ (distanceToMaximum_2 = (maximumIndex_2 - index_2 )) ”
  &&  “ (distanceToMinimum_2 <= width_2) ”
  &&  “ (distanceToMaximum_2 <= width_2) ”
  &&  “ (width_2 = distanceToMaximum_2) ”
  &&  “ (0 <= width_2) ”
  &&  “ (width_2 <= 99999) ”
  &&  “ (0 <= maximumArea_2) ”
  &&  “ (maximumArea_2 <= 999990000) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i k_2 minimumIndex_2 maximumIndex_2 ) ”
  &&  “ (ProcessedContainerMaximumNLogN l sorted_i k_2 maximumArea_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum_2)
  **  ((( &( "width" ) )) # Int  |-> distanceToMaximum_2)
  **  ((( &( "area" ) )) # Int  |-> (width_2 * currentHeight_2 ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "index" ) )) # Int  |-> index_2)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight_2)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex_2)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex_2)
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum_2)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea_2)
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 ))
  ||
  (“ (distanceToMaximum = distanceToMaximum) ”
  &&  “ (maximumArea <= INT_MAX) ”
  &&  “ (distanceToMinimum <= INT_MAX) ”
  &&  “ (maximumIndex <= INT_MAX) ”
  &&  “ (minimumIndex <= INT_MAX) ”
  &&  “ (currentHeight <= INT_MAX) ”
  &&  “ (index <= INT_MAX) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (heightSize <= INT_MAX) ”
  &&  “ ((width * currentHeight ) <= INT_MAX) ”
  &&  “ (maximumArea >= INT_MIN) ”
  &&  “ (distanceToMinimum >= INT_MIN) ”
  &&  “ (maximumIndex >= INT_MIN) ”
  &&  “ (minimumIndex >= INT_MIN) ”
  &&  “ (currentHeight >= INT_MIN) ”
  &&  “ (index >= INT_MIN) ”
  &&  “ (k >= INT_MIN) ”
  &&  “ (heightSize >= INT_MIN) ”
  &&  “ ((width * currentHeight ) >= INT_MIN) ”
  &&  “ (index < minimumIndex) ”
  &&  “ ((width * currentHeight ) <= maximumArea) ”
  &&  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (1 <= k) ”
  &&  “ (k < heightSize) ”
  &&  “ (index = (Znth k sorted_i 0)) ”
  &&  “ (currentHeight = (Znth k sorted_h 0)) ”
  &&  “ (currentHeight = (Znth index l 0)) ”
  &&  “ (0 <= index) ”
  &&  “ (index < heightSize) ”
  &&  “ (0 <= minimumIndex) ”
  &&  “ (minimumIndex <= maximumIndex) ”
  &&  “ (maximumIndex < heightSize) ”
  &&  “ (0 <= currentHeight) ”
  &&  “ (currentHeight <= 10000) ”
  &&  “ (0 <= distanceToMinimum) ”
  &&  “ (distanceToMinimum <= 99999) ”
  &&  “ (0 <= distanceToMaximum) ”
  &&  “ (distanceToMaximum <= 99999) ”
  &&  “ (distanceToMinimum = (minimumIndex - index )) ”
  &&  “ (distanceToMaximum = (maximumIndex - index )) ”
  &&  “ (distanceToMinimum <= width) ”
  &&  “ (distanceToMaximum <= width) ”
  &&  “ (width = distanceToMinimum) ”
  &&  “ (0 <= width) ”
  &&  “ (width <= 99999) ”
  &&  “ (0 <= maximumArea) ”
  &&  “ (maximumArea <= 999990000) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex ) ”
  &&  “ (ProcessedContainerMaximumNLogN l sorted_i k maximumArea ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum)
  **  ((( &( "width" ) )) # Int  |-> distanceToMaximum)
  **  ((( &( "area" ) )) # Int  |-> (width * currentHeight ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 ))
.

Definition maxAreaNLogN_entail_wit_8_1 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index > maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex ))) (PreH24 : (distanceToMaximum = (index - maximumIndex ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "area" ) )) # Int  |-> (width * currentHeight ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum)
  **  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "maximumArea" ) )) # Int  |-> (width * currentHeight ))
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  (“ (distanceToMinimum = distanceToMinimum) ”
  &&  “ (distanceToMaximum <= INT_MAX) ”
  &&  “ (maximumIndex <= INT_MAX) ”
  &&  “ (minimumIndex <= INT_MAX) ”
  &&  “ (currentHeight <= INT_MAX) ”
  &&  “ (index <= INT_MAX) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (heightSize <= INT_MAX) ”
  &&  “ ((width * currentHeight ) <= INT_MAX) ”
  &&  “ (distanceToMaximum >= INT_MIN) ”
  &&  “ (maximumIndex >= INT_MIN) ”
  &&  “ (minimumIndex >= INT_MIN) ”
  &&  “ (currentHeight >= INT_MIN) ”
  &&  “ (index >= INT_MIN) ”
  &&  “ (k >= INT_MIN) ”
  &&  “ (heightSize >= INT_MIN) ”
  &&  “ ((width * currentHeight ) >= INT_MIN) ”
  &&  “ (index > maximumIndex) ”
  &&  “ (index >= minimumIndex) ”
  &&  “ ((width * currentHeight ) > maximumArea) ”
  &&  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (1 <= k) ”
  &&  “ (k < heightSize) ”
  &&  “ (index = (Znth k sorted_i 0)) ”
  &&  “ (currentHeight = (Znth k sorted_h 0)) ”
  &&  “ (currentHeight = (Znth index l 0)) ”
  &&  “ (0 <= index) ”
  &&  “ (index < heightSize) ”
  &&  “ (0 <= minimumIndex) ”
  &&  “ (minimumIndex <= maximumIndex) ”
  &&  “ (maximumIndex < heightSize) ”
  &&  “ (0 <= currentHeight) ”
  &&  “ (currentHeight <= 10000) ”
  &&  “ (0 <= distanceToMinimum) ”
  &&  “ (distanceToMinimum <= 99999) ”
  &&  “ (0 <= distanceToMaximum) ”
  &&  “ (distanceToMaximum <= 99999) ”
  &&  “ (distanceToMinimum = (index - minimumIndex )) ”
  &&  “ (distanceToMaximum = (index - maximumIndex )) ”
  &&  “ (distanceToMinimum <= width) ”
  &&  “ (distanceToMaximum <= width) ”
  &&  “ (width = distanceToMaximum) ”
  &&  “ (0 <= width) ”
  &&  “ (width <= 99999) ”
  &&  “ (0 <= maximumArea) ”
  &&  “ (maximumArea <= 999990000) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex ) ”
  &&  “ (ProcessedContainerMaximumNLogN l sorted_i k maximumArea ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum)
  **  ((( &( "width" ) )) # Int  |-> distanceToMinimum)
  **  ((( &( "area" ) )) # Int  |-> (width * currentHeight ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum)
  **  ((( &( "maximumArea" ) )) # Int  |-> (width * currentHeight ))
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 ))
  ||
  (EX (k_2: Z)  (index_2: Z)  (currentHeight_2: Z)  (minimumIndex_2: Z)  (maximumIndex_2: Z)  (distanceToMinimum_2: Z)  (distanceToMaximum_2: Z)  (width_2: Z)  (maximumArea_2: Z) ,
  “ (distanceToMinimum_2 = distanceToMinimum_2) ”
  &&  “ (distanceToMaximum_2 <= INT_MAX) ”
  &&  “ (maximumIndex_2 <= INT_MAX) ”
  &&  “ (minimumIndex_2 <= INT_MAX) ”
  &&  “ (currentHeight_2 <= INT_MAX) ”
  &&  “ (index_2 <= INT_MAX) ”
  &&  “ (k_2 <= INT_MAX) ”
  &&  “ (heightSize <= INT_MAX) ”
  &&  “ ((width_2 * currentHeight_2 ) <= INT_MAX) ”
  &&  “ (distanceToMaximum_2 >= INT_MIN) ”
  &&  “ (maximumIndex_2 >= INT_MIN) ”
  &&  “ (minimumIndex_2 >= INT_MIN) ”
  &&  “ (currentHeight_2 >= INT_MIN) ”
  &&  “ (index_2 >= INT_MIN) ”
  &&  “ (k_2 >= INT_MIN) ”
  &&  “ (heightSize >= INT_MIN) ”
  &&  “ ((width_2 * currentHeight_2 ) >= INT_MIN) ”
  &&  “ (index_2 > maximumIndex_2) ”
  &&  “ (index_2 >= minimumIndex_2) ”
  &&  “ ((width_2 * currentHeight_2 ) > maximumArea_2) ”
  &&  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (1 <= k_2) ”
  &&  “ (k_2 < heightSize) ”
  &&  “ (index_2 = (Znth k_2 sorted_i 0)) ”
  &&  “ (currentHeight_2 = (Znth k_2 sorted_h 0)) ”
  &&  “ (currentHeight_2 = (Znth index_2 l 0)) ”
  &&  “ (0 <= index_2) ”
  &&  “ (index_2 < heightSize) ”
  &&  “ (0 <= minimumIndex_2) ”
  &&  “ (minimumIndex_2 <= maximumIndex_2) ”
  &&  “ (maximumIndex_2 < heightSize) ”
  &&  “ (0 <= currentHeight_2) ”
  &&  “ (currentHeight_2 <= 10000) ”
  &&  “ (0 <= distanceToMinimum_2) ”
  &&  “ (distanceToMinimum_2 <= 99999) ”
  &&  “ (0 <= distanceToMaximum_2) ”
  &&  “ (distanceToMaximum_2 <= 99999) ”
  &&  “ (distanceToMinimum_2 = (index_2 - minimumIndex_2 )) ”
  &&  “ (distanceToMaximum_2 = (index_2 - maximumIndex_2 )) ”
  &&  “ (distanceToMinimum_2 <= width_2) ”
  &&  “ (distanceToMaximum_2 <= width_2) ”
  &&  “ (width_2 = distanceToMinimum_2) ”
  &&  “ (0 <= width_2) ”
  &&  “ (width_2 <= 99999) ”
  &&  “ (0 <= maximumArea_2) ”
  &&  “ (maximumArea_2 <= 999990000) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i k_2 minimumIndex_2 maximumIndex_2 ) ”
  &&  “ (ProcessedContainerMaximumNLogN l sorted_i k_2 maximumArea_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum_2)
  **  ((( &( "width" ) )) # Int  |-> distanceToMinimum_2)
  **  ((( &( "area" ) )) # Int  |-> (width_2 * currentHeight_2 ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "index" ) )) # Int  |-> index_2)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight_2)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex_2)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex_2)
  **  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum_2)
  **  ((( &( "maximumArea" ) )) # Int  |-> (width_2 * currentHeight_2 ))
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 ))
  ||
  (EX (k_2: Z)  (index_2: Z)  (currentHeight_2: Z)  (minimumIndex_2: Z)  (maximumIndex_2: Z)  (distanceToMinimum_2: Z)  (distanceToMaximum_2: Z)  (width_2: Z)  (maximumArea_2: Z) ,
  “ (distanceToMinimum_2 = distanceToMinimum_2) ”
  &&  “ (maximumArea_2 <= INT_MAX) ”
  &&  “ (distanceToMaximum_2 <= INT_MAX) ”
  &&  “ (maximumIndex_2 <= INT_MAX) ”
  &&  “ (minimumIndex_2 <= INT_MAX) ”
  &&  “ (currentHeight_2 <= INT_MAX) ”
  &&  “ (index_2 <= INT_MAX) ”
  &&  “ (k_2 <= INT_MAX) ”
  &&  “ (heightSize <= INT_MAX) ”
  &&  “ ((width_2 * currentHeight_2 ) <= INT_MAX) ”
  &&  “ (maximumArea_2 >= INT_MIN) ”
  &&  “ (distanceToMaximum_2 >= INT_MIN) ”
  &&  “ (maximumIndex_2 >= INT_MIN) ”
  &&  “ (minimumIndex_2 >= INT_MIN) ”
  &&  “ (currentHeight_2 >= INT_MIN) ”
  &&  “ (index_2 >= INT_MIN) ”
  &&  “ (k_2 >= INT_MIN) ”
  &&  “ (heightSize >= INT_MIN) ”
  &&  “ ((width_2 * currentHeight_2 ) >= INT_MIN) ”
  &&  “ (index_2 > maximumIndex_2) ”
  &&  “ (index_2 >= minimumIndex_2) ”
  &&  “ ((width_2 * currentHeight_2 ) <= maximumArea_2) ”
  &&  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (1 <= k_2) ”
  &&  “ (k_2 < heightSize) ”
  &&  “ (index_2 = (Znth k_2 sorted_i 0)) ”
  &&  “ (currentHeight_2 = (Znth k_2 sorted_h 0)) ”
  &&  “ (currentHeight_2 = (Znth index_2 l 0)) ”
  &&  “ (0 <= index_2) ”
  &&  “ (index_2 < heightSize) ”
  &&  “ (0 <= minimumIndex_2) ”
  &&  “ (minimumIndex_2 <= maximumIndex_2) ”
  &&  “ (maximumIndex_2 < heightSize) ”
  &&  “ (0 <= currentHeight_2) ”
  &&  “ (currentHeight_2 <= 10000) ”
  &&  “ (0 <= distanceToMinimum_2) ”
  &&  “ (distanceToMinimum_2 <= 99999) ”
  &&  “ (0 <= distanceToMaximum_2) ”
  &&  “ (distanceToMaximum_2 <= 99999) ”
  &&  “ (distanceToMinimum_2 = (index_2 - minimumIndex_2 )) ”
  &&  “ (distanceToMaximum_2 = (index_2 - maximumIndex_2 )) ”
  &&  “ (distanceToMinimum_2 <= width_2) ”
  &&  “ (distanceToMaximum_2 <= width_2) ”
  &&  “ (width_2 = distanceToMinimum_2) ”
  &&  “ (0 <= width_2) ”
  &&  “ (width_2 <= 99999) ”
  &&  “ (0 <= maximumArea_2) ”
  &&  “ (maximumArea_2 <= 999990000) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i k_2 minimumIndex_2 maximumIndex_2 ) ”
  &&  “ (ProcessedContainerMaximumNLogN l sorted_i k_2 maximumArea_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum_2)
  **  ((( &( "width" ) )) # Int  |-> distanceToMinimum_2)
  **  ((( &( "area" ) )) # Int  |-> (width_2 * currentHeight_2 ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "index" ) )) # Int  |-> index_2)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight_2)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex_2)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex_2)
  **  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum_2)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea_2)
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 ))
.

Definition maxAreaNLogN_entail_wit_8_2 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index > maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex ))) (PreH24 : (distanceToMaximum = (index - maximumIndex ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "area" ) )) # Int  |-> (width * currentHeight ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum)
  **  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "maximumArea" ) )) # Int  |-> (width * currentHeight ))
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  (EX (k_2: Z)  (index_2: Z)  (currentHeight_2: Z)  (minimumIndex_2: Z)  (maximumIndex_2: Z)  (distanceToMinimum_2: Z)  (distanceToMaximum_2: Z)  (width_2: Z)  (maximumArea_2: Z) ,
  “ (distanceToMinimum_2 = distanceToMinimum_2) ”
  &&  “ (distanceToMaximum_2 <= INT_MAX) ”
  &&  “ (maximumIndex_2 <= INT_MAX) ”
  &&  “ (minimumIndex_2 <= INT_MAX) ”
  &&  “ (currentHeight_2 <= INT_MAX) ”
  &&  “ (index_2 <= INT_MAX) ”
  &&  “ (k_2 <= INT_MAX) ”
  &&  “ (heightSize <= INT_MAX) ”
  &&  “ ((width_2 * currentHeight_2 ) <= INT_MAX) ”
  &&  “ (distanceToMaximum_2 >= INT_MIN) ”
  &&  “ (maximumIndex_2 >= INT_MIN) ”
  &&  “ (minimumIndex_2 >= INT_MIN) ”
  &&  “ (currentHeight_2 >= INT_MIN) ”
  &&  “ (index_2 >= INT_MIN) ”
  &&  “ (k_2 >= INT_MIN) ”
  &&  “ (heightSize >= INT_MIN) ”
  &&  “ ((width_2 * currentHeight_2 ) >= INT_MIN) ”
  &&  “ (index_2 > maximumIndex_2) ”
  &&  “ (index_2 >= minimumIndex_2) ”
  &&  “ ((width_2 * currentHeight_2 ) > maximumArea_2) ”
  &&  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (1 <= k_2) ”
  &&  “ (k_2 < heightSize) ”
  &&  “ (index_2 = (Znth k_2 sorted_i 0)) ”
  &&  “ (currentHeight_2 = (Znth k_2 sorted_h 0)) ”
  &&  “ (currentHeight_2 = (Znth index_2 l 0)) ”
  &&  “ (0 <= index_2) ”
  &&  “ (index_2 < heightSize) ”
  &&  “ (0 <= minimumIndex_2) ”
  &&  “ (minimumIndex_2 <= maximumIndex_2) ”
  &&  “ (maximumIndex_2 < heightSize) ”
  &&  “ (0 <= currentHeight_2) ”
  &&  “ (currentHeight_2 <= 10000) ”
  &&  “ (0 <= distanceToMinimum_2) ”
  &&  “ (distanceToMinimum_2 <= 99999) ”
  &&  “ (0 <= distanceToMaximum_2) ”
  &&  “ (distanceToMaximum_2 <= 99999) ”
  &&  “ (distanceToMinimum_2 = (index_2 - minimumIndex_2 )) ”
  &&  “ (distanceToMaximum_2 = (index_2 - maximumIndex_2 )) ”
  &&  “ (distanceToMinimum_2 <= width_2) ”
  &&  “ (distanceToMaximum_2 <= width_2) ”
  &&  “ (width_2 = distanceToMaximum_2) ”
  &&  “ (0 <= width_2) ”
  &&  “ (width_2 <= 99999) ”
  &&  “ (0 <= maximumArea_2) ”
  &&  “ (maximumArea_2 <= 999990000) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i k_2 minimumIndex_2 maximumIndex_2 ) ”
  &&  “ (ProcessedContainerMaximumNLogN l sorted_i k_2 maximumArea_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum_2)
  **  ((( &( "width" ) )) # Int  |-> distanceToMinimum_2)
  **  ((( &( "area" ) )) # Int  |-> (width_2 * currentHeight_2 ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "index" ) )) # Int  |-> index_2)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight_2)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex_2)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex_2)
  **  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum_2)
  **  ((( &( "maximumArea" ) )) # Int  |-> (width_2 * currentHeight_2 ))
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 ))
  ||
  (“ (distanceToMinimum = distanceToMinimum) ”
  &&  “ (distanceToMaximum <= INT_MAX) ”
  &&  “ (maximumIndex <= INT_MAX) ”
  &&  “ (minimumIndex <= INT_MAX) ”
  &&  “ (currentHeight <= INT_MAX) ”
  &&  “ (index <= INT_MAX) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (heightSize <= INT_MAX) ”
  &&  “ ((width * currentHeight ) <= INT_MAX) ”
  &&  “ (distanceToMaximum >= INT_MIN) ”
  &&  “ (maximumIndex >= INT_MIN) ”
  &&  “ (minimumIndex >= INT_MIN) ”
  &&  “ (currentHeight >= INT_MIN) ”
  &&  “ (index >= INT_MIN) ”
  &&  “ (k >= INT_MIN) ”
  &&  “ (heightSize >= INT_MIN) ”
  &&  “ ((width * currentHeight ) >= INT_MIN) ”
  &&  “ (index > maximumIndex) ”
  &&  “ (index >= minimumIndex) ”
  &&  “ ((width * currentHeight ) > maximumArea) ”
  &&  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (1 <= k) ”
  &&  “ (k < heightSize) ”
  &&  “ (index = (Znth k sorted_i 0)) ”
  &&  “ (currentHeight = (Znth k sorted_h 0)) ”
  &&  “ (currentHeight = (Znth index l 0)) ”
  &&  “ (0 <= index) ”
  &&  “ (index < heightSize) ”
  &&  “ (0 <= minimumIndex) ”
  &&  “ (minimumIndex <= maximumIndex) ”
  &&  “ (maximumIndex < heightSize) ”
  &&  “ (0 <= currentHeight) ”
  &&  “ (currentHeight <= 10000) ”
  &&  “ (0 <= distanceToMinimum) ”
  &&  “ (distanceToMinimum <= 99999) ”
  &&  “ (0 <= distanceToMaximum) ”
  &&  “ (distanceToMaximum <= 99999) ”
  &&  “ (distanceToMinimum = (index - minimumIndex )) ”
  &&  “ (distanceToMaximum = (index - maximumIndex )) ”
  &&  “ (distanceToMinimum <= width) ”
  &&  “ (distanceToMaximum <= width) ”
  &&  “ (width = distanceToMinimum) ”
  &&  “ (0 <= width) ”
  &&  “ (width <= 99999) ”
  &&  “ (0 <= maximumArea) ”
  &&  “ (maximumArea <= 999990000) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex ) ”
  &&  “ (ProcessedContainerMaximumNLogN l sorted_i k maximumArea ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum)
  **  ((( &( "width" ) )) # Int  |-> distanceToMinimum)
  **  ((( &( "area" ) )) # Int  |-> (width * currentHeight ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum)
  **  ((( &( "maximumArea" ) )) # Int  |-> (width * currentHeight ))
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 ))
  ||
  (EX (k_2: Z)  (index_2: Z)  (currentHeight_2: Z)  (minimumIndex_2: Z)  (maximumIndex_2: Z)  (distanceToMinimum_2: Z)  (distanceToMaximum_2: Z)  (width_2: Z)  (maximumArea_2: Z) ,
  “ (distanceToMinimum_2 = distanceToMinimum_2) ”
  &&  “ (maximumArea_2 <= INT_MAX) ”
  &&  “ (distanceToMaximum_2 <= INT_MAX) ”
  &&  “ (maximumIndex_2 <= INT_MAX) ”
  &&  “ (minimumIndex_2 <= INT_MAX) ”
  &&  “ (currentHeight_2 <= INT_MAX) ”
  &&  “ (index_2 <= INT_MAX) ”
  &&  “ (k_2 <= INT_MAX) ”
  &&  “ (heightSize <= INT_MAX) ”
  &&  “ ((width_2 * currentHeight_2 ) <= INT_MAX) ”
  &&  “ (maximumArea_2 >= INT_MIN) ”
  &&  “ (distanceToMaximum_2 >= INT_MIN) ”
  &&  “ (maximumIndex_2 >= INT_MIN) ”
  &&  “ (minimumIndex_2 >= INT_MIN) ”
  &&  “ (currentHeight_2 >= INT_MIN) ”
  &&  “ (index_2 >= INT_MIN) ”
  &&  “ (k_2 >= INT_MIN) ”
  &&  “ (heightSize >= INT_MIN) ”
  &&  “ ((width_2 * currentHeight_2 ) >= INT_MIN) ”
  &&  “ (index_2 > maximumIndex_2) ”
  &&  “ (index_2 >= minimumIndex_2) ”
  &&  “ ((width_2 * currentHeight_2 ) <= maximumArea_2) ”
  &&  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (1 <= k_2) ”
  &&  “ (k_2 < heightSize) ”
  &&  “ (index_2 = (Znth k_2 sorted_i 0)) ”
  &&  “ (currentHeight_2 = (Znth k_2 sorted_h 0)) ”
  &&  “ (currentHeight_2 = (Znth index_2 l 0)) ”
  &&  “ (0 <= index_2) ”
  &&  “ (index_2 < heightSize) ”
  &&  “ (0 <= minimumIndex_2) ”
  &&  “ (minimumIndex_2 <= maximumIndex_2) ”
  &&  “ (maximumIndex_2 < heightSize) ”
  &&  “ (0 <= currentHeight_2) ”
  &&  “ (currentHeight_2 <= 10000) ”
  &&  “ (0 <= distanceToMinimum_2) ”
  &&  “ (distanceToMinimum_2 <= 99999) ”
  &&  “ (0 <= distanceToMaximum_2) ”
  &&  “ (distanceToMaximum_2 <= 99999) ”
  &&  “ (distanceToMinimum_2 = (index_2 - minimumIndex_2 )) ”
  &&  “ (distanceToMaximum_2 = (index_2 - maximumIndex_2 )) ”
  &&  “ (distanceToMinimum_2 <= width_2) ”
  &&  “ (distanceToMaximum_2 <= width_2) ”
  &&  “ (width_2 = distanceToMaximum_2) ”
  &&  “ (0 <= width_2) ”
  &&  “ (width_2 <= 99999) ”
  &&  “ (0 <= maximumArea_2) ”
  &&  “ (maximumArea_2 <= 999990000) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i k_2 minimumIndex_2 maximumIndex_2 ) ”
  &&  “ (ProcessedContainerMaximumNLogN l sorted_i k_2 maximumArea_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum_2)
  **  ((( &( "width" ) )) # Int  |-> distanceToMinimum_2)
  **  ((( &( "area" ) )) # Int  |-> (width_2 * currentHeight_2 ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "index" ) )) # Int  |-> index_2)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight_2)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex_2)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex_2)
  **  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum_2)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea_2)
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 ))
.

Definition maxAreaNLogN_entail_wit_8_3 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index > maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex ))) (PreH24 : (distanceToMaximum = (index - maximumIndex ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "area" ) )) # Int  |-> (width * currentHeight ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum)
  **  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  (EX (k_2: Z)  (index_2: Z)  (currentHeight_2: Z)  (minimumIndex_2: Z)  (maximumIndex_2: Z)  (distanceToMinimum_2: Z)  (distanceToMaximum_2: Z)  (width_2: Z)  (maximumArea_2: Z) ,
  “ (distanceToMinimum_2 = distanceToMinimum_2) ”
  &&  “ (distanceToMaximum_2 <= INT_MAX) ”
  &&  “ (maximumIndex_2 <= INT_MAX) ”
  &&  “ (minimumIndex_2 <= INT_MAX) ”
  &&  “ (currentHeight_2 <= INT_MAX) ”
  &&  “ (index_2 <= INT_MAX) ”
  &&  “ (k_2 <= INT_MAX) ”
  &&  “ (heightSize <= INT_MAX) ”
  &&  “ ((width_2 * currentHeight_2 ) <= INT_MAX) ”
  &&  “ (distanceToMaximum_2 >= INT_MIN) ”
  &&  “ (maximumIndex_2 >= INT_MIN) ”
  &&  “ (minimumIndex_2 >= INT_MIN) ”
  &&  “ (currentHeight_2 >= INT_MIN) ”
  &&  “ (index_2 >= INT_MIN) ”
  &&  “ (k_2 >= INT_MIN) ”
  &&  “ (heightSize >= INT_MIN) ”
  &&  “ ((width_2 * currentHeight_2 ) >= INT_MIN) ”
  &&  “ (index_2 > maximumIndex_2) ”
  &&  “ (index_2 >= minimumIndex_2) ”
  &&  “ ((width_2 * currentHeight_2 ) > maximumArea_2) ”
  &&  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (1 <= k_2) ”
  &&  “ (k_2 < heightSize) ”
  &&  “ (index_2 = (Znth k_2 sorted_i 0)) ”
  &&  “ (currentHeight_2 = (Znth k_2 sorted_h 0)) ”
  &&  “ (currentHeight_2 = (Znth index_2 l 0)) ”
  &&  “ (0 <= index_2) ”
  &&  “ (index_2 < heightSize) ”
  &&  “ (0 <= minimumIndex_2) ”
  &&  “ (minimumIndex_2 <= maximumIndex_2) ”
  &&  “ (maximumIndex_2 < heightSize) ”
  &&  “ (0 <= currentHeight_2) ”
  &&  “ (currentHeight_2 <= 10000) ”
  &&  “ (0 <= distanceToMinimum_2) ”
  &&  “ (distanceToMinimum_2 <= 99999) ”
  &&  “ (0 <= distanceToMaximum_2) ”
  &&  “ (distanceToMaximum_2 <= 99999) ”
  &&  “ (distanceToMinimum_2 = (index_2 - minimumIndex_2 )) ”
  &&  “ (distanceToMaximum_2 = (index_2 - maximumIndex_2 )) ”
  &&  “ (distanceToMinimum_2 <= width_2) ”
  &&  “ (distanceToMaximum_2 <= width_2) ”
  &&  “ (width_2 = distanceToMinimum_2) ”
  &&  “ (0 <= width_2) ”
  &&  “ (width_2 <= 99999) ”
  &&  “ (0 <= maximumArea_2) ”
  &&  “ (maximumArea_2 <= 999990000) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i k_2 minimumIndex_2 maximumIndex_2 ) ”
  &&  “ (ProcessedContainerMaximumNLogN l sorted_i k_2 maximumArea_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum_2)
  **  ((( &( "width" ) )) # Int  |-> distanceToMinimum_2)
  **  ((( &( "area" ) )) # Int  |-> (width_2 * currentHeight_2 ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "index" ) )) # Int  |-> index_2)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight_2)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex_2)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex_2)
  **  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum_2)
  **  ((( &( "maximumArea" ) )) # Int  |-> (width_2 * currentHeight_2 ))
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 ))
  ||
  (“ (distanceToMinimum = distanceToMinimum) ”
  &&  “ (maximumArea <= INT_MAX) ”
  &&  “ (distanceToMaximum <= INT_MAX) ”
  &&  “ (maximumIndex <= INT_MAX) ”
  &&  “ (minimumIndex <= INT_MAX) ”
  &&  “ (currentHeight <= INT_MAX) ”
  &&  “ (index <= INT_MAX) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (heightSize <= INT_MAX) ”
  &&  “ ((width * currentHeight ) <= INT_MAX) ”
  &&  “ (maximumArea >= INT_MIN) ”
  &&  “ (distanceToMaximum >= INT_MIN) ”
  &&  “ (maximumIndex >= INT_MIN) ”
  &&  “ (minimumIndex >= INT_MIN) ”
  &&  “ (currentHeight >= INT_MIN) ”
  &&  “ (index >= INT_MIN) ”
  &&  “ (k >= INT_MIN) ”
  &&  “ (heightSize >= INT_MIN) ”
  &&  “ ((width * currentHeight ) >= INT_MIN) ”
  &&  “ (index > maximumIndex) ”
  &&  “ (index >= minimumIndex) ”
  &&  “ ((width * currentHeight ) <= maximumArea) ”
  &&  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (1 <= k) ”
  &&  “ (k < heightSize) ”
  &&  “ (index = (Znth k sorted_i 0)) ”
  &&  “ (currentHeight = (Znth k sorted_h 0)) ”
  &&  “ (currentHeight = (Znth index l 0)) ”
  &&  “ (0 <= index) ”
  &&  “ (index < heightSize) ”
  &&  “ (0 <= minimumIndex) ”
  &&  “ (minimumIndex <= maximumIndex) ”
  &&  “ (maximumIndex < heightSize) ”
  &&  “ (0 <= currentHeight) ”
  &&  “ (currentHeight <= 10000) ”
  &&  “ (0 <= distanceToMinimum) ”
  &&  “ (distanceToMinimum <= 99999) ”
  &&  “ (0 <= distanceToMaximum) ”
  &&  “ (distanceToMaximum <= 99999) ”
  &&  “ (distanceToMinimum = (index - minimumIndex )) ”
  &&  “ (distanceToMaximum = (index - maximumIndex )) ”
  &&  “ (distanceToMinimum <= width) ”
  &&  “ (distanceToMaximum <= width) ”
  &&  “ (width = distanceToMaximum) ”
  &&  “ (0 <= width) ”
  &&  “ (width <= 99999) ”
  &&  “ (0 <= maximumArea) ”
  &&  “ (maximumArea <= 999990000) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex ) ”
  &&  “ (ProcessedContainerMaximumNLogN l sorted_i k maximumArea ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum)
  **  ((( &( "width" ) )) # Int  |-> distanceToMinimum)
  **  ((( &( "area" ) )) # Int  |-> (width * currentHeight ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 ))
  ||
  (EX (k_2: Z)  (index_2: Z)  (currentHeight_2: Z)  (minimumIndex_2: Z)  (maximumIndex_2: Z)  (distanceToMinimum_2: Z)  (distanceToMaximum_2: Z)  (width_2: Z)  (maximumArea_2: Z) ,
  “ (distanceToMinimum_2 = distanceToMinimum_2) ”
  &&  “ (maximumArea_2 <= INT_MAX) ”
  &&  “ (distanceToMaximum_2 <= INT_MAX) ”
  &&  “ (maximumIndex_2 <= INT_MAX) ”
  &&  “ (minimumIndex_2 <= INT_MAX) ”
  &&  “ (currentHeight_2 <= INT_MAX) ”
  &&  “ (index_2 <= INT_MAX) ”
  &&  “ (k_2 <= INT_MAX) ”
  &&  “ (heightSize <= INT_MAX) ”
  &&  “ ((width_2 * currentHeight_2 ) <= INT_MAX) ”
  &&  “ (maximumArea_2 >= INT_MIN) ”
  &&  “ (distanceToMaximum_2 >= INT_MIN) ”
  &&  “ (maximumIndex_2 >= INT_MIN) ”
  &&  “ (minimumIndex_2 >= INT_MIN) ”
  &&  “ (currentHeight_2 >= INT_MIN) ”
  &&  “ (index_2 >= INT_MIN) ”
  &&  “ (k_2 >= INT_MIN) ”
  &&  “ (heightSize >= INT_MIN) ”
  &&  “ ((width_2 * currentHeight_2 ) >= INT_MIN) ”
  &&  “ (index_2 > maximumIndex_2) ”
  &&  “ (index_2 >= minimumIndex_2) ”
  &&  “ ((width_2 * currentHeight_2 ) <= maximumArea_2) ”
  &&  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (1 <= k_2) ”
  &&  “ (k_2 < heightSize) ”
  &&  “ (index_2 = (Znth k_2 sorted_i 0)) ”
  &&  “ (currentHeight_2 = (Znth k_2 sorted_h 0)) ”
  &&  “ (currentHeight_2 = (Znth index_2 l 0)) ”
  &&  “ (0 <= index_2) ”
  &&  “ (index_2 < heightSize) ”
  &&  “ (0 <= minimumIndex_2) ”
  &&  “ (minimumIndex_2 <= maximumIndex_2) ”
  &&  “ (maximumIndex_2 < heightSize) ”
  &&  “ (0 <= currentHeight_2) ”
  &&  “ (currentHeight_2 <= 10000) ”
  &&  “ (0 <= distanceToMinimum_2) ”
  &&  “ (distanceToMinimum_2 <= 99999) ”
  &&  “ (0 <= distanceToMaximum_2) ”
  &&  “ (distanceToMaximum_2 <= 99999) ”
  &&  “ (distanceToMinimum_2 = (index_2 - minimumIndex_2 )) ”
  &&  “ (distanceToMaximum_2 = (index_2 - maximumIndex_2 )) ”
  &&  “ (distanceToMinimum_2 <= width_2) ”
  &&  “ (distanceToMaximum_2 <= width_2) ”
  &&  “ (width_2 = distanceToMinimum_2) ”
  &&  “ (0 <= width_2) ”
  &&  “ (width_2 <= 99999) ”
  &&  “ (0 <= maximumArea_2) ”
  &&  “ (maximumArea_2 <= 999990000) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i k_2 minimumIndex_2 maximumIndex_2 ) ”
  &&  “ (ProcessedContainerMaximumNLogN l sorted_i k_2 maximumArea_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum_2)
  **  ((( &( "width" ) )) # Int  |-> distanceToMinimum_2)
  **  ((( &( "area" ) )) # Int  |-> (width_2 * currentHeight_2 ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "index" ) )) # Int  |-> index_2)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight_2)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex_2)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex_2)
  **  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum_2)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea_2)
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 ))
.

Definition maxAreaNLogN_entail_wit_8_4 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index > maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex ))) (PreH24 : (distanceToMaximum = (index - maximumIndex ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "area" ) )) # Int  |-> (width * currentHeight ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum)
  **  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  (EX (k_2: Z)  (index_2: Z)  (currentHeight_2: Z)  (minimumIndex_2: Z)  (maximumIndex_2: Z)  (distanceToMinimum_2: Z)  (distanceToMaximum_2: Z)  (width_2: Z)  (maximumArea_2: Z) ,
  “ (distanceToMinimum_2 = distanceToMinimum_2) ”
  &&  “ (distanceToMaximum_2 <= INT_MAX) ”
  &&  “ (maximumIndex_2 <= INT_MAX) ”
  &&  “ (minimumIndex_2 <= INT_MAX) ”
  &&  “ (currentHeight_2 <= INT_MAX) ”
  &&  “ (index_2 <= INT_MAX) ”
  &&  “ (k_2 <= INT_MAX) ”
  &&  “ (heightSize <= INT_MAX) ”
  &&  “ ((width_2 * currentHeight_2 ) <= INT_MAX) ”
  &&  “ (distanceToMaximum_2 >= INT_MIN) ”
  &&  “ (maximumIndex_2 >= INT_MIN) ”
  &&  “ (minimumIndex_2 >= INT_MIN) ”
  &&  “ (currentHeight_2 >= INT_MIN) ”
  &&  “ (index_2 >= INT_MIN) ”
  &&  “ (k_2 >= INT_MIN) ”
  &&  “ (heightSize >= INT_MIN) ”
  &&  “ ((width_2 * currentHeight_2 ) >= INT_MIN) ”
  &&  “ (index_2 > maximumIndex_2) ”
  &&  “ (index_2 >= minimumIndex_2) ”
  &&  “ ((width_2 * currentHeight_2 ) > maximumArea_2) ”
  &&  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (1 <= k_2) ”
  &&  “ (k_2 < heightSize) ”
  &&  “ (index_2 = (Znth k_2 sorted_i 0)) ”
  &&  “ (currentHeight_2 = (Znth k_2 sorted_h 0)) ”
  &&  “ (currentHeight_2 = (Znth index_2 l 0)) ”
  &&  “ (0 <= index_2) ”
  &&  “ (index_2 < heightSize) ”
  &&  “ (0 <= minimumIndex_2) ”
  &&  “ (minimumIndex_2 <= maximumIndex_2) ”
  &&  “ (maximumIndex_2 < heightSize) ”
  &&  “ (0 <= currentHeight_2) ”
  &&  “ (currentHeight_2 <= 10000) ”
  &&  “ (0 <= distanceToMinimum_2) ”
  &&  “ (distanceToMinimum_2 <= 99999) ”
  &&  “ (0 <= distanceToMaximum_2) ”
  &&  “ (distanceToMaximum_2 <= 99999) ”
  &&  “ (distanceToMinimum_2 = (index_2 - minimumIndex_2 )) ”
  &&  “ (distanceToMaximum_2 = (index_2 - maximumIndex_2 )) ”
  &&  “ (distanceToMinimum_2 <= width_2) ”
  &&  “ (distanceToMaximum_2 <= width_2) ”
  &&  “ (width_2 = distanceToMaximum_2) ”
  &&  “ (0 <= width_2) ”
  &&  “ (width_2 <= 99999) ”
  &&  “ (0 <= maximumArea_2) ”
  &&  “ (maximumArea_2 <= 999990000) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i k_2 minimumIndex_2 maximumIndex_2 ) ”
  &&  “ (ProcessedContainerMaximumNLogN l sorted_i k_2 maximumArea_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum_2)
  **  ((( &( "width" ) )) # Int  |-> distanceToMinimum_2)
  **  ((( &( "area" ) )) # Int  |-> (width_2 * currentHeight_2 ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "index" ) )) # Int  |-> index_2)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight_2)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex_2)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex_2)
  **  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum_2)
  **  ((( &( "maximumArea" ) )) # Int  |-> (width_2 * currentHeight_2 ))
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 ))
  ||
  (EX (k_2: Z)  (index_2: Z)  (currentHeight_2: Z)  (minimumIndex_2: Z)  (maximumIndex_2: Z)  (distanceToMinimum_2: Z)  (distanceToMaximum_2: Z)  (width_2: Z)  (maximumArea_2: Z) ,
  “ (distanceToMinimum_2 = distanceToMinimum_2) ”
  &&  “ (maximumArea_2 <= INT_MAX) ”
  &&  “ (distanceToMaximum_2 <= INT_MAX) ”
  &&  “ (maximumIndex_2 <= INT_MAX) ”
  &&  “ (minimumIndex_2 <= INT_MAX) ”
  &&  “ (currentHeight_2 <= INT_MAX) ”
  &&  “ (index_2 <= INT_MAX) ”
  &&  “ (k_2 <= INT_MAX) ”
  &&  “ (heightSize <= INT_MAX) ”
  &&  “ ((width_2 * currentHeight_2 ) <= INT_MAX) ”
  &&  “ (maximumArea_2 >= INT_MIN) ”
  &&  “ (distanceToMaximum_2 >= INT_MIN) ”
  &&  “ (maximumIndex_2 >= INT_MIN) ”
  &&  “ (minimumIndex_2 >= INT_MIN) ”
  &&  “ (currentHeight_2 >= INT_MIN) ”
  &&  “ (index_2 >= INT_MIN) ”
  &&  “ (k_2 >= INT_MIN) ”
  &&  “ (heightSize >= INT_MIN) ”
  &&  “ ((width_2 * currentHeight_2 ) >= INT_MIN) ”
  &&  “ (index_2 > maximumIndex_2) ”
  &&  “ (index_2 >= minimumIndex_2) ”
  &&  “ ((width_2 * currentHeight_2 ) <= maximumArea_2) ”
  &&  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (1 <= k_2) ”
  &&  “ (k_2 < heightSize) ”
  &&  “ (index_2 = (Znth k_2 sorted_i 0)) ”
  &&  “ (currentHeight_2 = (Znth k_2 sorted_h 0)) ”
  &&  “ (currentHeight_2 = (Znth index_2 l 0)) ”
  &&  “ (0 <= index_2) ”
  &&  “ (index_2 < heightSize) ”
  &&  “ (0 <= minimumIndex_2) ”
  &&  “ (minimumIndex_2 <= maximumIndex_2) ”
  &&  “ (maximumIndex_2 < heightSize) ”
  &&  “ (0 <= currentHeight_2) ”
  &&  “ (currentHeight_2 <= 10000) ”
  &&  “ (0 <= distanceToMinimum_2) ”
  &&  “ (distanceToMinimum_2 <= 99999) ”
  &&  “ (0 <= distanceToMaximum_2) ”
  &&  “ (distanceToMaximum_2 <= 99999) ”
  &&  “ (distanceToMinimum_2 = (index_2 - minimumIndex_2 )) ”
  &&  “ (distanceToMaximum_2 = (index_2 - maximumIndex_2 )) ”
  &&  “ (distanceToMinimum_2 <= width_2) ”
  &&  “ (distanceToMaximum_2 <= width_2) ”
  &&  “ (width_2 = distanceToMaximum_2) ”
  &&  “ (0 <= width_2) ”
  &&  “ (width_2 <= 99999) ”
  &&  “ (0 <= maximumArea_2) ”
  &&  “ (maximumArea_2 <= 999990000) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i k_2 minimumIndex_2 maximumIndex_2 ) ”
  &&  “ (ProcessedContainerMaximumNLogN l sorted_i k_2 maximumArea_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum_2)
  **  ((( &( "width" ) )) # Int  |-> distanceToMinimum_2)
  **  ((( &( "area" ) )) # Int  |-> (width_2 * currentHeight_2 ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "index" ) )) # Int  |-> index_2)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight_2)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex_2)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex_2)
  **  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum_2)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea_2)
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 ))
  ||
  (“ (distanceToMinimum = distanceToMinimum) ”
  &&  “ (maximumArea <= INT_MAX) ”
  &&  “ (distanceToMaximum <= INT_MAX) ”
  &&  “ (maximumIndex <= INT_MAX) ”
  &&  “ (minimumIndex <= INT_MAX) ”
  &&  “ (currentHeight <= INT_MAX) ”
  &&  “ (index <= INT_MAX) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (heightSize <= INT_MAX) ”
  &&  “ ((width * currentHeight ) <= INT_MAX) ”
  &&  “ (maximumArea >= INT_MIN) ”
  &&  “ (distanceToMaximum >= INT_MIN) ”
  &&  “ (maximumIndex >= INT_MIN) ”
  &&  “ (minimumIndex >= INT_MIN) ”
  &&  “ (currentHeight >= INT_MIN) ”
  &&  “ (index >= INT_MIN) ”
  &&  “ (k >= INT_MIN) ”
  &&  “ (heightSize >= INT_MIN) ”
  &&  “ ((width * currentHeight ) >= INT_MIN) ”
  &&  “ (index > maximumIndex) ”
  &&  “ (index >= minimumIndex) ”
  &&  “ ((width * currentHeight ) <= maximumArea) ”
  &&  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (1 <= k) ”
  &&  “ (k < heightSize) ”
  &&  “ (index = (Znth k sorted_i 0)) ”
  &&  “ (currentHeight = (Znth k sorted_h 0)) ”
  &&  “ (currentHeight = (Znth index l 0)) ”
  &&  “ (0 <= index) ”
  &&  “ (index < heightSize) ”
  &&  “ (0 <= minimumIndex) ”
  &&  “ (minimumIndex <= maximumIndex) ”
  &&  “ (maximumIndex < heightSize) ”
  &&  “ (0 <= currentHeight) ”
  &&  “ (currentHeight <= 10000) ”
  &&  “ (0 <= distanceToMinimum) ”
  &&  “ (distanceToMinimum <= 99999) ”
  &&  “ (0 <= distanceToMaximum) ”
  &&  “ (distanceToMaximum <= 99999) ”
  &&  “ (distanceToMinimum = (index - minimumIndex )) ”
  &&  “ (distanceToMaximum = (index - maximumIndex )) ”
  &&  “ (distanceToMinimum <= width) ”
  &&  “ (distanceToMaximum <= width) ”
  &&  “ (width = distanceToMinimum) ”
  &&  “ (0 <= width) ”
  &&  “ (width <= 99999) ”
  &&  “ (0 <= maximumArea) ”
  &&  “ (maximumArea <= 999990000) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex ) ”
  &&  “ (ProcessedContainerMaximumNLogN l sorted_i k maximumArea ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  ((( &( "distanceToMinimum" ) )) # Int  |-> distanceToMinimum)
  **  ((( &( "width" ) )) # Int  |-> distanceToMinimum)
  **  ((( &( "area" ) )) # Int  |-> (width * currentHeight ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "heightSize" ) )) # Int  |-> heightSize)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "currentHeight" ) )) # Int  |-> currentHeight)
  **  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  ((( &( "distanceToMaximum" ) )) # Int  |-> distanceToMaximum)
  **  ((( &( "maximumArea" ) )) # Int  |-> maximumArea)
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 ))
.

Definition maxAreaNLogN_entail_wit_9_1 :=
(
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (distanceToMinimum = distanceToMinimum)) (PreH2 : (distanceToMaximum <= INT_MAX)) (PreH3 : (maximumIndex <= INT_MAX)) (PreH4 : (minimumIndex <= INT_MAX)) (PreH5 : (currentHeight <= INT_MAX)) (PreH6 : (index <= INT_MAX)) (PreH7 : (k <= INT_MAX)) (PreH8 : (heightSize <= INT_MAX)) (PreH9 : ((width * currentHeight ) <= INT_MAX)) (PreH10 : (distanceToMaximum >= INT_MIN)) (PreH11 : (maximumIndex >= INT_MIN)) (PreH12 : (minimumIndex >= INT_MIN)) (PreH13 : (currentHeight >= INT_MIN)) (PreH14 : (index >= INT_MIN)) (PreH15 : (k >= INT_MIN)) (PreH16 : (heightSize >= INT_MIN)) (PreH17 : ((width * currentHeight ) >= INT_MIN)) (PreH18 : (index > maximumIndex)) (PreH19 : (index >= minimumIndex)) (PreH20 : ((width * currentHeight ) > maximumArea)) (PreH21 : (2 <= heightSize)) (PreH22 : (heightSize <= 100000)) (PreH23 : (((@Zlength Z) (l)) = heightSize)) (PreH24 : (1 <= k)) (PreH25 : (k < heightSize)) (PreH26 : (index = (Znth k sorted_i 0))) (PreH27 : (currentHeight = (Znth k sorted_h 0))) (PreH28 : (currentHeight = (Znth index l 0))) (PreH29 : (0 <= index)) (PreH30 : (index < heightSize)) (PreH31 : (0 <= minimumIndex)) (PreH32 : (minimumIndex <= maximumIndex)) (PreH33 : (maximumIndex < heightSize)) (PreH34 : (0 <= currentHeight)) (PreH35 : (currentHeight <= 10000)) (PreH36 : (0 <= distanceToMinimum)) (PreH37 : (distanceToMinimum <= 99999)) (PreH38 : (0 <= distanceToMaximum)) (PreH39 : (distanceToMaximum <= 99999)) (PreH40 : (distanceToMinimum = (index - minimumIndex ))) (PreH41 : (distanceToMaximum = (index - maximumIndex ))) (PreH42 : (distanceToMinimum <= width)) (PreH43 : (distanceToMaximum <= width)) (PreH44 : (width = distanceToMaximum)) (PreH45 : (0 <= width)) (PreH46 : (width <= 99999)) (PreH47 : (0 <= maximumArea)) (PreH48 : (maximumArea <= 999990000)) (PreH49 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH50 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH51 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH52 : ((@Forall Z) (Z.le (0)) l )) (PreH53 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  EX (sorted_h_2: (@list Z))  (sorted_i_2: (@list Z))  (buffer_h_2: (@list Z))  (buffer_i_2: (@list Z)) ,
  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (1 <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= heightSize) ”
  &&  “ (0 <= minimumIndex) ”
  &&  “ (minimumIndex <= index) ”
  &&  “ (index < heightSize) ”
  &&  “ (0 <= (width * currentHeight )) ”
  &&  “ ((width * currentHeight ) <= 999990000) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2 ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i_2 (k + 1 ) minimumIndex index ) ”
  &&  “ (ProcessedContainerMaximumNLogN l sorted_i_2 (k + 1 ) (width * currentHeight ) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h_2 )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i_2 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2 )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2 )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
) \/
(
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (distanceToMaximum <= INT_MAX)) (PreH2 : (maximumIndex <= INT_MAX)) (PreH3 : (minimumIndex <= INT_MAX)) (PreH4 : (currentHeight <= INT_MAX)) (PreH5 : (index <= INT_MAX)) (PreH6 : (k <= INT_MAX)) (PreH7 : (heightSize <= INT_MAX)) (PreH8 : ((width * currentHeight ) <= INT_MAX)) (PreH9 : (distanceToMaximum >= INT_MIN)) (PreH10 : (maximumIndex >= INT_MIN)) (PreH11 : (minimumIndex >= INT_MIN)) (PreH12 : (currentHeight >= INT_MIN)) (PreH13 : (index >= INT_MIN)) (PreH14 : (k >= INT_MIN)) (PreH15 : (heightSize >= INT_MIN)) (PreH16 : ((width * currentHeight ) >= INT_MIN)) (PreH17 : (index > maximumIndex)) (PreH18 : (index >= minimumIndex)) (PreH19 : ((width * currentHeight ) > maximumArea)) (PreH20 : (2 <= heightSize)) (PreH21 : (heightSize <= 100000)) (PreH22 : (((@Zlength Z) (l)) = heightSize)) (PreH23 : (1 <= k)) (PreH24 : (k < heightSize)) (PreH25 : (index = (Znth k sorted_i 0))) (PreH26 : (currentHeight = (Znth k sorted_h 0))) (PreH27 : (currentHeight = (Znth index l 0))) (PreH28 : (0 <= index)) (PreH29 : (index < heightSize)) (PreH30 : (0 <= minimumIndex)) (PreH31 : (minimumIndex <= maximumIndex)) (PreH32 : (maximumIndex < heightSize)) (PreH33 : (0 <= currentHeight)) (PreH34 : (currentHeight <= 10000)) (PreH35 : (0 <= distanceToMinimum)) (PreH36 : (distanceToMinimum <= 99999)) (PreH37 : (0 <= distanceToMaximum)) (PreH38 : (distanceToMaximum <= 99999)) (PreH39 : (distanceToMinimum = (index - minimumIndex ))) (PreH40 : (distanceToMaximum = (index - maximumIndex ))) (PreH41 : (distanceToMinimum <= width)) (PreH42 : (distanceToMaximum <= width)) (PreH43 : (width = distanceToMaximum)) (PreH44 : (0 <= width)) (PreH45 : (width <= 99999)) (PreH46 : (0 <= maximumArea)) (PreH47 : (maximumArea <= 999990000)) (PreH48 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH49 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH50 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH51 : ((@Forall Z) (Z.le (0)) l )) (PreH52 : ((@Forall Z) (Z.ge (10000)) l )),
  TT && emp 
|--
  “ (ProcessedContainerMaximumNLogN l sorted_i (k + 1 ) (distanceToMaximum * currentHeight ) ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i (k + 1 ) minimumIndex index ) ”
  &&  emp
).

Definition maxAreaNLogN_entail_wit_9_1_split_goal_1 :=
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (distanceToMaximum <= INT_MAX)) (PreH2 : (maximumIndex <= INT_MAX)) (PreH3 : (minimumIndex <= INT_MAX)) (PreH4 : (currentHeight <= INT_MAX)) (PreH5 : (index <= INT_MAX)) (PreH6 : (k <= INT_MAX)) (PreH7 : (heightSize <= INT_MAX)) (PreH8 : ((width * currentHeight ) <= INT_MAX)) (PreH9 : (distanceToMaximum >= INT_MIN)) (PreH10 : (maximumIndex >= INT_MIN)) (PreH11 : (minimumIndex >= INT_MIN)) (PreH12 : (currentHeight >= INT_MIN)) (PreH13 : (index >= INT_MIN)) (PreH14 : (k >= INT_MIN)) (PreH15 : (heightSize >= INT_MIN)) (PreH16 : ((width * currentHeight ) >= INT_MIN)) (PreH17 : (index > maximumIndex)) (PreH18 : (index >= minimumIndex)) (PreH19 : ((width * currentHeight ) > maximumArea)) (PreH20 : (2 <= heightSize)) (PreH21 : (heightSize <= 100000)) (PreH22 : (((@Zlength Z) (l)) = heightSize)) (PreH23 : (1 <= k)) (PreH24 : (k < heightSize)) (PreH25 : (index = (Znth k sorted_i 0))) (PreH26 : (currentHeight = (Znth k sorted_h 0))) (PreH27 : (currentHeight = (Znth index l 0))) (PreH28 : (0 <= index)) (PreH29 : (index < heightSize)) (PreH30 : (0 <= minimumIndex)) (PreH31 : (minimumIndex <= maximumIndex)) (PreH32 : (maximumIndex < heightSize)) (PreH33 : (0 <= currentHeight)) (PreH34 : (currentHeight <= 10000)) (PreH35 : (0 <= distanceToMinimum)) (PreH36 : (distanceToMinimum <= 99999)) (PreH37 : (0 <= distanceToMaximum)) (PreH38 : (distanceToMaximum <= 99999)) (PreH39 : (distanceToMinimum = (index - minimumIndex ))) (PreH40 : (distanceToMaximum = (index - maximumIndex ))) (PreH41 : (distanceToMinimum <= width)) (PreH42 : (distanceToMaximum <= width)) (PreH43 : (width = distanceToMaximum)) (PreH44 : (0 <= width)) (PreH45 : (width <= 99999)) (PreH46 : (0 <= maximumArea)) (PreH47 : (maximumArea <= 999990000)) (PreH48 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH49 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH50 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH51 : ((@Forall Z) (Z.le (0)) l )) (PreH52 : ((@Forall Z) (Z.ge (10000)) l )),
  (ProcessedContainerMaximumNLogN l sorted_i (k + 1 ) (distanceToMaximum * currentHeight ) )
.

Definition maxAreaNLogN_entail_wit_9_1_split_goal_2 :=
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (distanceToMaximum <= INT_MAX)) (PreH2 : (maximumIndex <= INT_MAX)) (PreH3 : (minimumIndex <= INT_MAX)) (PreH4 : (currentHeight <= INT_MAX)) (PreH5 : (index <= INT_MAX)) (PreH6 : (k <= INT_MAX)) (PreH7 : (heightSize <= INT_MAX)) (PreH8 : ((width * currentHeight ) <= INT_MAX)) (PreH9 : (distanceToMaximum >= INT_MIN)) (PreH10 : (maximumIndex >= INT_MIN)) (PreH11 : (minimumIndex >= INT_MIN)) (PreH12 : (currentHeight >= INT_MIN)) (PreH13 : (index >= INT_MIN)) (PreH14 : (k >= INT_MIN)) (PreH15 : (heightSize >= INT_MIN)) (PreH16 : ((width * currentHeight ) >= INT_MIN)) (PreH17 : (index > maximumIndex)) (PreH18 : (index >= minimumIndex)) (PreH19 : ((width * currentHeight ) > maximumArea)) (PreH20 : (2 <= heightSize)) (PreH21 : (heightSize <= 100000)) (PreH22 : (((@Zlength Z) (l)) = heightSize)) (PreH23 : (1 <= k)) (PreH24 : (k < heightSize)) (PreH25 : (index = (Znth k sorted_i 0))) (PreH26 : (currentHeight = (Znth k sorted_h 0))) (PreH27 : (currentHeight = (Znth index l 0))) (PreH28 : (0 <= index)) (PreH29 : (index < heightSize)) (PreH30 : (0 <= minimumIndex)) (PreH31 : (minimumIndex <= maximumIndex)) (PreH32 : (maximumIndex < heightSize)) (PreH33 : (0 <= currentHeight)) (PreH34 : (currentHeight <= 10000)) (PreH35 : (0 <= distanceToMinimum)) (PreH36 : (distanceToMinimum <= 99999)) (PreH37 : (0 <= distanceToMaximum)) (PreH38 : (distanceToMaximum <= 99999)) (PreH39 : (distanceToMinimum = (index - minimumIndex ))) (PreH40 : (distanceToMaximum = (index - maximumIndex ))) (PreH41 : (distanceToMinimum <= width)) (PreH42 : (distanceToMaximum <= width)) (PreH43 : (width = distanceToMaximum)) (PreH44 : (0 <= width)) (PreH45 : (width <= 99999)) (PreH46 : (0 <= maximumArea)) (PreH47 : (maximumArea <= 999990000)) (PreH48 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH49 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH50 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH51 : ((@Forall Z) (Z.le (0)) l )) (PreH52 : ((@Forall Z) (Z.ge (10000)) l )),
  (ProcessedIndexEndpointsNLogN sorted_i (k + 1 ) minimumIndex index )
.

Definition maxAreaNLogN_entail_wit_9_2 :=
(
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (distanceToMinimum = distanceToMinimum)) (PreH2 : (distanceToMaximum <= INT_MAX)) (PreH3 : (maximumIndex <= INT_MAX)) (PreH4 : (minimumIndex <= INT_MAX)) (PreH5 : (currentHeight <= INT_MAX)) (PreH6 : (index <= INT_MAX)) (PreH7 : (k <= INT_MAX)) (PreH8 : (heightSize <= INT_MAX)) (PreH9 : ((width * currentHeight ) <= INT_MAX)) (PreH10 : (distanceToMaximum >= INT_MIN)) (PreH11 : (maximumIndex >= INT_MIN)) (PreH12 : (minimumIndex >= INT_MIN)) (PreH13 : (currentHeight >= INT_MIN)) (PreH14 : (index >= INT_MIN)) (PreH15 : (k >= INT_MIN)) (PreH16 : (heightSize >= INT_MIN)) (PreH17 : ((width * currentHeight ) >= INT_MIN)) (PreH18 : (index > maximumIndex)) (PreH19 : (index >= minimumIndex)) (PreH20 : ((width * currentHeight ) > maximumArea)) (PreH21 : (2 <= heightSize)) (PreH22 : (heightSize <= 100000)) (PreH23 : (((@Zlength Z) (l)) = heightSize)) (PreH24 : (1 <= k)) (PreH25 : (k < heightSize)) (PreH26 : (index = (Znth k sorted_i 0))) (PreH27 : (currentHeight = (Znth k sorted_h 0))) (PreH28 : (currentHeight = (Znth index l 0))) (PreH29 : (0 <= index)) (PreH30 : (index < heightSize)) (PreH31 : (0 <= minimumIndex)) (PreH32 : (minimumIndex <= maximumIndex)) (PreH33 : (maximumIndex < heightSize)) (PreH34 : (0 <= currentHeight)) (PreH35 : (currentHeight <= 10000)) (PreH36 : (0 <= distanceToMinimum)) (PreH37 : (distanceToMinimum <= 99999)) (PreH38 : (0 <= distanceToMaximum)) (PreH39 : (distanceToMaximum <= 99999)) (PreH40 : (distanceToMinimum = (index - minimumIndex ))) (PreH41 : (distanceToMaximum = (index - maximumIndex ))) (PreH42 : (distanceToMinimum <= width)) (PreH43 : (distanceToMaximum <= width)) (PreH44 : (width = distanceToMinimum)) (PreH45 : (0 <= width)) (PreH46 : (width <= 99999)) (PreH47 : (0 <= maximumArea)) (PreH48 : (maximumArea <= 999990000)) (PreH49 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH50 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH51 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH52 : ((@Forall Z) (Z.le (0)) l )) (PreH53 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  EX (sorted_h_2: (@list Z))  (sorted_i_2: (@list Z))  (buffer_h_2: (@list Z))  (buffer_i_2: (@list Z)) ,
  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (1 <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= heightSize) ”
  &&  “ (0 <= minimumIndex) ”
  &&  “ (minimumIndex <= index) ”
  &&  “ (index < heightSize) ”
  &&  “ (0 <= (width * currentHeight )) ”
  &&  “ ((width * currentHeight ) <= 999990000) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2 ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i_2 (k + 1 ) minimumIndex index ) ”
  &&  “ (ProcessedContainerMaximumNLogN l sorted_i_2 (k + 1 ) (width * currentHeight ) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h_2 )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i_2 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2 )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2 )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
) \/
(
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (distanceToMaximum <= INT_MAX)) (PreH2 : (maximumIndex <= INT_MAX)) (PreH3 : (minimumIndex <= INT_MAX)) (PreH4 : (currentHeight <= INT_MAX)) (PreH5 : (index <= INT_MAX)) (PreH6 : (k <= INT_MAX)) (PreH7 : (heightSize <= INT_MAX)) (PreH8 : ((width * currentHeight ) <= INT_MAX)) (PreH9 : (distanceToMaximum >= INT_MIN)) (PreH10 : (maximumIndex >= INT_MIN)) (PreH11 : (minimumIndex >= INT_MIN)) (PreH12 : (currentHeight >= INT_MIN)) (PreH13 : (index >= INT_MIN)) (PreH14 : (k >= INT_MIN)) (PreH15 : (heightSize >= INT_MIN)) (PreH16 : ((width * currentHeight ) >= INT_MIN)) (PreH17 : (index > maximumIndex)) (PreH18 : (index >= minimumIndex)) (PreH19 : ((width * currentHeight ) > maximumArea)) (PreH20 : (2 <= heightSize)) (PreH21 : (heightSize <= 100000)) (PreH22 : (((@Zlength Z) (l)) = heightSize)) (PreH23 : (1 <= k)) (PreH24 : (k < heightSize)) (PreH25 : (index = (Znth k sorted_i 0))) (PreH26 : (currentHeight = (Znth k sorted_h 0))) (PreH27 : (currentHeight = (Znth index l 0))) (PreH28 : (0 <= index)) (PreH29 : (index < heightSize)) (PreH30 : (0 <= minimumIndex)) (PreH31 : (minimumIndex <= maximumIndex)) (PreH32 : (maximumIndex < heightSize)) (PreH33 : (0 <= currentHeight)) (PreH34 : (currentHeight <= 10000)) (PreH35 : (0 <= distanceToMinimum)) (PreH36 : (distanceToMinimum <= 99999)) (PreH37 : (0 <= distanceToMaximum)) (PreH38 : (distanceToMaximum <= 99999)) (PreH39 : (distanceToMinimum = (index - minimumIndex ))) (PreH40 : (distanceToMaximum = (index - maximumIndex ))) (PreH41 : (distanceToMinimum <= width)) (PreH42 : (distanceToMaximum <= width)) (PreH43 : (width = distanceToMinimum)) (PreH44 : (0 <= width)) (PreH45 : (width <= 99999)) (PreH46 : (0 <= maximumArea)) (PreH47 : (maximumArea <= 999990000)) (PreH48 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH49 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH50 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH51 : ((@Forall Z) (Z.le (0)) l )) (PreH52 : ((@Forall Z) (Z.ge (10000)) l )),
  TT && emp 
|--
  “ (ProcessedContainerMaximumNLogN l sorted_i (k + 1 ) (distanceToMinimum * currentHeight ) ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i (k + 1 ) minimumIndex index ) ”
  &&  emp
).

Definition maxAreaNLogN_entail_wit_9_2_split_goal_1 :=
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (distanceToMaximum <= INT_MAX)) (PreH2 : (maximumIndex <= INT_MAX)) (PreH3 : (minimumIndex <= INT_MAX)) (PreH4 : (currentHeight <= INT_MAX)) (PreH5 : (index <= INT_MAX)) (PreH6 : (k <= INT_MAX)) (PreH7 : (heightSize <= INT_MAX)) (PreH8 : ((width * currentHeight ) <= INT_MAX)) (PreH9 : (distanceToMaximum >= INT_MIN)) (PreH10 : (maximumIndex >= INT_MIN)) (PreH11 : (minimumIndex >= INT_MIN)) (PreH12 : (currentHeight >= INT_MIN)) (PreH13 : (index >= INT_MIN)) (PreH14 : (k >= INT_MIN)) (PreH15 : (heightSize >= INT_MIN)) (PreH16 : ((width * currentHeight ) >= INT_MIN)) (PreH17 : (index > maximumIndex)) (PreH18 : (index >= minimumIndex)) (PreH19 : ((width * currentHeight ) > maximumArea)) (PreH20 : (2 <= heightSize)) (PreH21 : (heightSize <= 100000)) (PreH22 : (((@Zlength Z) (l)) = heightSize)) (PreH23 : (1 <= k)) (PreH24 : (k < heightSize)) (PreH25 : (index = (Znth k sorted_i 0))) (PreH26 : (currentHeight = (Znth k sorted_h 0))) (PreH27 : (currentHeight = (Znth index l 0))) (PreH28 : (0 <= index)) (PreH29 : (index < heightSize)) (PreH30 : (0 <= minimumIndex)) (PreH31 : (minimumIndex <= maximumIndex)) (PreH32 : (maximumIndex < heightSize)) (PreH33 : (0 <= currentHeight)) (PreH34 : (currentHeight <= 10000)) (PreH35 : (0 <= distanceToMinimum)) (PreH36 : (distanceToMinimum <= 99999)) (PreH37 : (0 <= distanceToMaximum)) (PreH38 : (distanceToMaximum <= 99999)) (PreH39 : (distanceToMinimum = (index - minimumIndex ))) (PreH40 : (distanceToMaximum = (index - maximumIndex ))) (PreH41 : (distanceToMinimum <= width)) (PreH42 : (distanceToMaximum <= width)) (PreH43 : (width = distanceToMinimum)) (PreH44 : (0 <= width)) (PreH45 : (width <= 99999)) (PreH46 : (0 <= maximumArea)) (PreH47 : (maximumArea <= 999990000)) (PreH48 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH49 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH50 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH51 : ((@Forall Z) (Z.le (0)) l )) (PreH52 : ((@Forall Z) (Z.ge (10000)) l )),
  (ProcessedContainerMaximumNLogN l sorted_i (k + 1 ) (distanceToMinimum * currentHeight ) )
.

Definition maxAreaNLogN_entail_wit_9_2_split_goal_2 :=
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (distanceToMaximum <= INT_MAX)) (PreH2 : (maximumIndex <= INT_MAX)) (PreH3 : (minimumIndex <= INT_MAX)) (PreH4 : (currentHeight <= INT_MAX)) (PreH5 : (index <= INT_MAX)) (PreH6 : (k <= INT_MAX)) (PreH7 : (heightSize <= INT_MAX)) (PreH8 : ((width * currentHeight ) <= INT_MAX)) (PreH9 : (distanceToMaximum >= INT_MIN)) (PreH10 : (maximumIndex >= INT_MIN)) (PreH11 : (minimumIndex >= INT_MIN)) (PreH12 : (currentHeight >= INT_MIN)) (PreH13 : (index >= INT_MIN)) (PreH14 : (k >= INT_MIN)) (PreH15 : (heightSize >= INT_MIN)) (PreH16 : ((width * currentHeight ) >= INT_MIN)) (PreH17 : (index > maximumIndex)) (PreH18 : (index >= minimumIndex)) (PreH19 : ((width * currentHeight ) > maximumArea)) (PreH20 : (2 <= heightSize)) (PreH21 : (heightSize <= 100000)) (PreH22 : (((@Zlength Z) (l)) = heightSize)) (PreH23 : (1 <= k)) (PreH24 : (k < heightSize)) (PreH25 : (index = (Znth k sorted_i 0))) (PreH26 : (currentHeight = (Znth k sorted_h 0))) (PreH27 : (currentHeight = (Znth index l 0))) (PreH28 : (0 <= index)) (PreH29 : (index < heightSize)) (PreH30 : (0 <= minimumIndex)) (PreH31 : (minimumIndex <= maximumIndex)) (PreH32 : (maximumIndex < heightSize)) (PreH33 : (0 <= currentHeight)) (PreH34 : (currentHeight <= 10000)) (PreH35 : (0 <= distanceToMinimum)) (PreH36 : (distanceToMinimum <= 99999)) (PreH37 : (0 <= distanceToMaximum)) (PreH38 : (distanceToMaximum <= 99999)) (PreH39 : (distanceToMinimum = (index - minimumIndex ))) (PreH40 : (distanceToMaximum = (index - maximumIndex ))) (PreH41 : (distanceToMinimum <= width)) (PreH42 : (distanceToMaximum <= width)) (PreH43 : (width = distanceToMinimum)) (PreH44 : (0 <= width)) (PreH45 : (width <= 99999)) (PreH46 : (0 <= maximumArea)) (PreH47 : (maximumArea <= 999990000)) (PreH48 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH49 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH50 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH51 : ((@Forall Z) (Z.le (0)) l )) (PreH52 : ((@Forall Z) (Z.ge (10000)) l )),
  (ProcessedIndexEndpointsNLogN sorted_i (k + 1 ) minimumIndex index )
.

Definition maxAreaNLogN_entail_wit_9_3 :=
(
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (distanceToMinimum = distanceToMinimum)) (PreH2 : (maximumArea <= INT_MAX)) (PreH3 : (distanceToMaximum <= INT_MAX)) (PreH4 : (maximumIndex <= INT_MAX)) (PreH5 : (minimumIndex <= INT_MAX)) (PreH6 : (currentHeight <= INT_MAX)) (PreH7 : (index <= INT_MAX)) (PreH8 : (k <= INT_MAX)) (PreH9 : (heightSize <= INT_MAX)) (PreH10 : ((width * currentHeight ) <= INT_MAX)) (PreH11 : (maximumArea >= INT_MIN)) (PreH12 : (distanceToMaximum >= INT_MIN)) (PreH13 : (maximumIndex >= INT_MIN)) (PreH14 : (minimumIndex >= INT_MIN)) (PreH15 : (currentHeight >= INT_MIN)) (PreH16 : (index >= INT_MIN)) (PreH17 : (k >= INT_MIN)) (PreH18 : (heightSize >= INT_MIN)) (PreH19 : ((width * currentHeight ) >= INT_MIN)) (PreH20 : (index > maximumIndex)) (PreH21 : (index >= minimumIndex)) (PreH22 : ((width * currentHeight ) <= maximumArea)) (PreH23 : (2 <= heightSize)) (PreH24 : (heightSize <= 100000)) (PreH25 : (((@Zlength Z) (l)) = heightSize)) (PreH26 : (1 <= k)) (PreH27 : (k < heightSize)) (PreH28 : (index = (Znth k sorted_i 0))) (PreH29 : (currentHeight = (Znth k sorted_h 0))) (PreH30 : (currentHeight = (Znth index l 0))) (PreH31 : (0 <= index)) (PreH32 : (index < heightSize)) (PreH33 : (0 <= minimumIndex)) (PreH34 : (minimumIndex <= maximumIndex)) (PreH35 : (maximumIndex < heightSize)) (PreH36 : (0 <= currentHeight)) (PreH37 : (currentHeight <= 10000)) (PreH38 : (0 <= distanceToMinimum)) (PreH39 : (distanceToMinimum <= 99999)) (PreH40 : (0 <= distanceToMaximum)) (PreH41 : (distanceToMaximum <= 99999)) (PreH42 : (distanceToMinimum = (index - minimumIndex ))) (PreH43 : (distanceToMaximum = (index - maximumIndex ))) (PreH44 : (distanceToMinimum <= width)) (PreH45 : (distanceToMaximum <= width)) (PreH46 : (width = distanceToMaximum)) (PreH47 : (0 <= width)) (PreH48 : (width <= 99999)) (PreH49 : (0 <= maximumArea)) (PreH50 : (maximumArea <= 999990000)) (PreH51 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH52 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH53 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH54 : ((@Forall Z) (Z.le (0)) l )) (PreH55 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  EX (sorted_h_2: (@list Z))  (sorted_i_2: (@list Z))  (buffer_h_2: (@list Z))  (buffer_i_2: (@list Z)) ,
  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (1 <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= heightSize) ”
  &&  “ (0 <= minimumIndex) ”
  &&  “ (minimumIndex <= index) ”
  &&  “ (index < heightSize) ”
  &&  “ (0 <= maximumArea) ”
  &&  “ (maximumArea <= 999990000) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2 ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i_2 (k + 1 ) minimumIndex index ) ”
  &&  “ (ProcessedContainerMaximumNLogN l sorted_i_2 (k + 1 ) maximumArea ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h_2 )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i_2 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2 )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2 )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
) \/
(
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (maximumArea <= INT_MAX)) (PreH2 : (distanceToMaximum <= INT_MAX)) (PreH3 : (maximumIndex <= INT_MAX)) (PreH4 : (minimumIndex <= INT_MAX)) (PreH5 : (currentHeight <= INT_MAX)) (PreH6 : (index <= INT_MAX)) (PreH7 : (k <= INT_MAX)) (PreH8 : (heightSize <= INT_MAX)) (PreH9 : ((width * currentHeight ) <= INT_MAX)) (PreH10 : (maximumArea >= INT_MIN)) (PreH11 : (distanceToMaximum >= INT_MIN)) (PreH12 : (maximumIndex >= INT_MIN)) (PreH13 : (minimumIndex >= INT_MIN)) (PreH14 : (currentHeight >= INT_MIN)) (PreH15 : (index >= INT_MIN)) (PreH16 : (k >= INT_MIN)) (PreH17 : (heightSize >= INT_MIN)) (PreH18 : ((width * currentHeight ) >= INT_MIN)) (PreH19 : (index > maximumIndex)) (PreH20 : (index >= minimumIndex)) (PreH21 : ((width * currentHeight ) <= maximumArea)) (PreH22 : (2 <= heightSize)) (PreH23 : (heightSize <= 100000)) (PreH24 : (((@Zlength Z) (l)) = heightSize)) (PreH25 : (1 <= k)) (PreH26 : (k < heightSize)) (PreH27 : (index = (Znth k sorted_i 0))) (PreH28 : (currentHeight = (Znth k sorted_h 0))) (PreH29 : (currentHeight = (Znth index l 0))) (PreH30 : (0 <= index)) (PreH31 : (index < heightSize)) (PreH32 : (0 <= minimumIndex)) (PreH33 : (minimumIndex <= maximumIndex)) (PreH34 : (maximumIndex < heightSize)) (PreH35 : (0 <= currentHeight)) (PreH36 : (currentHeight <= 10000)) (PreH37 : (0 <= distanceToMinimum)) (PreH38 : (distanceToMinimum <= 99999)) (PreH39 : (0 <= distanceToMaximum)) (PreH40 : (distanceToMaximum <= 99999)) (PreH41 : (distanceToMinimum = (index - minimumIndex ))) (PreH42 : (distanceToMaximum = (index - maximumIndex ))) (PreH43 : (distanceToMinimum <= width)) (PreH44 : (distanceToMaximum <= width)) (PreH45 : (width = distanceToMaximum)) (PreH46 : (0 <= width)) (PreH47 : (width <= 99999)) (PreH48 : (0 <= maximumArea)) (PreH49 : (maximumArea <= 999990000)) (PreH50 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH51 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH52 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH53 : ((@Forall Z) (Z.le (0)) l )) (PreH54 : ((@Forall Z) (Z.ge (10000)) l )),
  TT && emp 
|--
  “ (ProcessedContainerMaximumNLogN l sorted_i (k + 1 ) maximumArea ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i (k + 1 ) minimumIndex index ) ”
  &&  emp
).

Definition maxAreaNLogN_entail_wit_9_3_split_goal_1 :=
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (maximumArea <= INT_MAX)) (PreH2 : (distanceToMaximum <= INT_MAX)) (PreH3 : (maximumIndex <= INT_MAX)) (PreH4 : (minimumIndex <= INT_MAX)) (PreH5 : (currentHeight <= INT_MAX)) (PreH6 : (index <= INT_MAX)) (PreH7 : (k <= INT_MAX)) (PreH8 : (heightSize <= INT_MAX)) (PreH9 : ((width * currentHeight ) <= INT_MAX)) (PreH10 : (maximumArea >= INT_MIN)) (PreH11 : (distanceToMaximum >= INT_MIN)) (PreH12 : (maximumIndex >= INT_MIN)) (PreH13 : (minimumIndex >= INT_MIN)) (PreH14 : (currentHeight >= INT_MIN)) (PreH15 : (index >= INT_MIN)) (PreH16 : (k >= INT_MIN)) (PreH17 : (heightSize >= INT_MIN)) (PreH18 : ((width * currentHeight ) >= INT_MIN)) (PreH19 : (index > maximumIndex)) (PreH20 : (index >= minimumIndex)) (PreH21 : ((width * currentHeight ) <= maximumArea)) (PreH22 : (2 <= heightSize)) (PreH23 : (heightSize <= 100000)) (PreH24 : (((@Zlength Z) (l)) = heightSize)) (PreH25 : (1 <= k)) (PreH26 : (k < heightSize)) (PreH27 : (index = (Znth k sorted_i 0))) (PreH28 : (currentHeight = (Znth k sorted_h 0))) (PreH29 : (currentHeight = (Znth index l 0))) (PreH30 : (0 <= index)) (PreH31 : (index < heightSize)) (PreH32 : (0 <= minimumIndex)) (PreH33 : (minimumIndex <= maximumIndex)) (PreH34 : (maximumIndex < heightSize)) (PreH35 : (0 <= currentHeight)) (PreH36 : (currentHeight <= 10000)) (PreH37 : (0 <= distanceToMinimum)) (PreH38 : (distanceToMinimum <= 99999)) (PreH39 : (0 <= distanceToMaximum)) (PreH40 : (distanceToMaximum <= 99999)) (PreH41 : (distanceToMinimum = (index - minimumIndex ))) (PreH42 : (distanceToMaximum = (index - maximumIndex ))) (PreH43 : (distanceToMinimum <= width)) (PreH44 : (distanceToMaximum <= width)) (PreH45 : (width = distanceToMaximum)) (PreH46 : (0 <= width)) (PreH47 : (width <= 99999)) (PreH48 : (0 <= maximumArea)) (PreH49 : (maximumArea <= 999990000)) (PreH50 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH51 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH52 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH53 : ((@Forall Z) (Z.le (0)) l )) (PreH54 : ((@Forall Z) (Z.ge (10000)) l )),
  (ProcessedContainerMaximumNLogN l sorted_i (k + 1 ) maximumArea )
.

Definition maxAreaNLogN_entail_wit_9_3_split_goal_2 :=
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (maximumArea <= INT_MAX)) (PreH2 : (distanceToMaximum <= INT_MAX)) (PreH3 : (maximumIndex <= INT_MAX)) (PreH4 : (minimumIndex <= INT_MAX)) (PreH5 : (currentHeight <= INT_MAX)) (PreH6 : (index <= INT_MAX)) (PreH7 : (k <= INT_MAX)) (PreH8 : (heightSize <= INT_MAX)) (PreH9 : ((width * currentHeight ) <= INT_MAX)) (PreH10 : (maximumArea >= INT_MIN)) (PreH11 : (distanceToMaximum >= INT_MIN)) (PreH12 : (maximumIndex >= INT_MIN)) (PreH13 : (minimumIndex >= INT_MIN)) (PreH14 : (currentHeight >= INT_MIN)) (PreH15 : (index >= INT_MIN)) (PreH16 : (k >= INT_MIN)) (PreH17 : (heightSize >= INT_MIN)) (PreH18 : ((width * currentHeight ) >= INT_MIN)) (PreH19 : (index > maximumIndex)) (PreH20 : (index >= minimumIndex)) (PreH21 : ((width * currentHeight ) <= maximumArea)) (PreH22 : (2 <= heightSize)) (PreH23 : (heightSize <= 100000)) (PreH24 : (((@Zlength Z) (l)) = heightSize)) (PreH25 : (1 <= k)) (PreH26 : (k < heightSize)) (PreH27 : (index = (Znth k sorted_i 0))) (PreH28 : (currentHeight = (Znth k sorted_h 0))) (PreH29 : (currentHeight = (Znth index l 0))) (PreH30 : (0 <= index)) (PreH31 : (index < heightSize)) (PreH32 : (0 <= minimumIndex)) (PreH33 : (minimumIndex <= maximumIndex)) (PreH34 : (maximumIndex < heightSize)) (PreH35 : (0 <= currentHeight)) (PreH36 : (currentHeight <= 10000)) (PreH37 : (0 <= distanceToMinimum)) (PreH38 : (distanceToMinimum <= 99999)) (PreH39 : (0 <= distanceToMaximum)) (PreH40 : (distanceToMaximum <= 99999)) (PreH41 : (distanceToMinimum = (index - minimumIndex ))) (PreH42 : (distanceToMaximum = (index - maximumIndex ))) (PreH43 : (distanceToMinimum <= width)) (PreH44 : (distanceToMaximum <= width)) (PreH45 : (width = distanceToMaximum)) (PreH46 : (0 <= width)) (PreH47 : (width <= 99999)) (PreH48 : (0 <= maximumArea)) (PreH49 : (maximumArea <= 999990000)) (PreH50 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH51 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH52 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH53 : ((@Forall Z) (Z.le (0)) l )) (PreH54 : ((@Forall Z) (Z.ge (10000)) l )),
  (ProcessedIndexEndpointsNLogN sorted_i (k + 1 ) minimumIndex index )
.

Definition maxAreaNLogN_entail_wit_9_4 :=
(
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (distanceToMinimum = distanceToMinimum)) (PreH2 : (maximumArea <= INT_MAX)) (PreH3 : (distanceToMaximum <= INT_MAX)) (PreH4 : (maximumIndex <= INT_MAX)) (PreH5 : (minimumIndex <= INT_MAX)) (PreH6 : (currentHeight <= INT_MAX)) (PreH7 : (index <= INT_MAX)) (PreH8 : (k <= INT_MAX)) (PreH9 : (heightSize <= INT_MAX)) (PreH10 : ((width * currentHeight ) <= INT_MAX)) (PreH11 : (maximumArea >= INT_MIN)) (PreH12 : (distanceToMaximum >= INT_MIN)) (PreH13 : (maximumIndex >= INT_MIN)) (PreH14 : (minimumIndex >= INT_MIN)) (PreH15 : (currentHeight >= INT_MIN)) (PreH16 : (index >= INT_MIN)) (PreH17 : (k >= INT_MIN)) (PreH18 : (heightSize >= INT_MIN)) (PreH19 : ((width * currentHeight ) >= INT_MIN)) (PreH20 : (index > maximumIndex)) (PreH21 : (index >= minimumIndex)) (PreH22 : ((width * currentHeight ) <= maximumArea)) (PreH23 : (2 <= heightSize)) (PreH24 : (heightSize <= 100000)) (PreH25 : (((@Zlength Z) (l)) = heightSize)) (PreH26 : (1 <= k)) (PreH27 : (k < heightSize)) (PreH28 : (index = (Znth k sorted_i 0))) (PreH29 : (currentHeight = (Znth k sorted_h 0))) (PreH30 : (currentHeight = (Znth index l 0))) (PreH31 : (0 <= index)) (PreH32 : (index < heightSize)) (PreH33 : (0 <= minimumIndex)) (PreH34 : (minimumIndex <= maximumIndex)) (PreH35 : (maximumIndex < heightSize)) (PreH36 : (0 <= currentHeight)) (PreH37 : (currentHeight <= 10000)) (PreH38 : (0 <= distanceToMinimum)) (PreH39 : (distanceToMinimum <= 99999)) (PreH40 : (0 <= distanceToMaximum)) (PreH41 : (distanceToMaximum <= 99999)) (PreH42 : (distanceToMinimum = (index - minimumIndex ))) (PreH43 : (distanceToMaximum = (index - maximumIndex ))) (PreH44 : (distanceToMinimum <= width)) (PreH45 : (distanceToMaximum <= width)) (PreH46 : (width = distanceToMinimum)) (PreH47 : (0 <= width)) (PreH48 : (width <= 99999)) (PreH49 : (0 <= maximumArea)) (PreH50 : (maximumArea <= 999990000)) (PreH51 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH52 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH53 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH54 : ((@Forall Z) (Z.le (0)) l )) (PreH55 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  EX (sorted_h_2: (@list Z))  (sorted_i_2: (@list Z))  (buffer_h_2: (@list Z))  (buffer_i_2: (@list Z)) ,
  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (1 <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= heightSize) ”
  &&  “ (0 <= minimumIndex) ”
  &&  “ (minimumIndex <= index) ”
  &&  “ (index < heightSize) ”
  &&  “ (0 <= maximumArea) ”
  &&  “ (maximumArea <= 999990000) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2 ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i_2 (k + 1 ) minimumIndex index ) ”
  &&  “ (ProcessedContainerMaximumNLogN l sorted_i_2 (k + 1 ) maximumArea ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h_2 )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i_2 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2 )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2 )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
) \/
(
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (maximumArea <= INT_MAX)) (PreH2 : (distanceToMaximum <= INT_MAX)) (PreH3 : (maximumIndex <= INT_MAX)) (PreH4 : (minimumIndex <= INT_MAX)) (PreH5 : (currentHeight <= INT_MAX)) (PreH6 : (index <= INT_MAX)) (PreH7 : (k <= INT_MAX)) (PreH8 : (heightSize <= INT_MAX)) (PreH9 : ((width * currentHeight ) <= INT_MAX)) (PreH10 : (maximumArea >= INT_MIN)) (PreH11 : (distanceToMaximum >= INT_MIN)) (PreH12 : (maximumIndex >= INT_MIN)) (PreH13 : (minimumIndex >= INT_MIN)) (PreH14 : (currentHeight >= INT_MIN)) (PreH15 : (index >= INT_MIN)) (PreH16 : (k >= INT_MIN)) (PreH17 : (heightSize >= INT_MIN)) (PreH18 : ((width * currentHeight ) >= INT_MIN)) (PreH19 : (index > maximumIndex)) (PreH20 : (index >= minimumIndex)) (PreH21 : ((width * currentHeight ) <= maximumArea)) (PreH22 : (2 <= heightSize)) (PreH23 : (heightSize <= 100000)) (PreH24 : (((@Zlength Z) (l)) = heightSize)) (PreH25 : (1 <= k)) (PreH26 : (k < heightSize)) (PreH27 : (index = (Znth k sorted_i 0))) (PreH28 : (currentHeight = (Znth k sorted_h 0))) (PreH29 : (currentHeight = (Znth index l 0))) (PreH30 : (0 <= index)) (PreH31 : (index < heightSize)) (PreH32 : (0 <= minimumIndex)) (PreH33 : (minimumIndex <= maximumIndex)) (PreH34 : (maximumIndex < heightSize)) (PreH35 : (0 <= currentHeight)) (PreH36 : (currentHeight <= 10000)) (PreH37 : (0 <= distanceToMinimum)) (PreH38 : (distanceToMinimum <= 99999)) (PreH39 : (0 <= distanceToMaximum)) (PreH40 : (distanceToMaximum <= 99999)) (PreH41 : (distanceToMinimum = (index - minimumIndex ))) (PreH42 : (distanceToMaximum = (index - maximumIndex ))) (PreH43 : (distanceToMinimum <= width)) (PreH44 : (distanceToMaximum <= width)) (PreH45 : (width = distanceToMinimum)) (PreH46 : (0 <= width)) (PreH47 : (width <= 99999)) (PreH48 : (0 <= maximumArea)) (PreH49 : (maximumArea <= 999990000)) (PreH50 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH51 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH52 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH53 : ((@Forall Z) (Z.le (0)) l )) (PreH54 : ((@Forall Z) (Z.ge (10000)) l )),
  TT && emp 
|--
  “ (ProcessedContainerMaximumNLogN l sorted_i (k + 1 ) maximumArea ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i (k + 1 ) minimumIndex index ) ”
  &&  emp
).

Definition maxAreaNLogN_entail_wit_9_4_split_goal_1 :=
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (maximumArea <= INT_MAX)) (PreH2 : (distanceToMaximum <= INT_MAX)) (PreH3 : (maximumIndex <= INT_MAX)) (PreH4 : (minimumIndex <= INT_MAX)) (PreH5 : (currentHeight <= INT_MAX)) (PreH6 : (index <= INT_MAX)) (PreH7 : (k <= INT_MAX)) (PreH8 : (heightSize <= INT_MAX)) (PreH9 : ((width * currentHeight ) <= INT_MAX)) (PreH10 : (maximumArea >= INT_MIN)) (PreH11 : (distanceToMaximum >= INT_MIN)) (PreH12 : (maximumIndex >= INT_MIN)) (PreH13 : (minimumIndex >= INT_MIN)) (PreH14 : (currentHeight >= INT_MIN)) (PreH15 : (index >= INT_MIN)) (PreH16 : (k >= INT_MIN)) (PreH17 : (heightSize >= INT_MIN)) (PreH18 : ((width * currentHeight ) >= INT_MIN)) (PreH19 : (index > maximumIndex)) (PreH20 : (index >= minimumIndex)) (PreH21 : ((width * currentHeight ) <= maximumArea)) (PreH22 : (2 <= heightSize)) (PreH23 : (heightSize <= 100000)) (PreH24 : (((@Zlength Z) (l)) = heightSize)) (PreH25 : (1 <= k)) (PreH26 : (k < heightSize)) (PreH27 : (index = (Znth k sorted_i 0))) (PreH28 : (currentHeight = (Znth k sorted_h 0))) (PreH29 : (currentHeight = (Znth index l 0))) (PreH30 : (0 <= index)) (PreH31 : (index < heightSize)) (PreH32 : (0 <= minimumIndex)) (PreH33 : (minimumIndex <= maximumIndex)) (PreH34 : (maximumIndex < heightSize)) (PreH35 : (0 <= currentHeight)) (PreH36 : (currentHeight <= 10000)) (PreH37 : (0 <= distanceToMinimum)) (PreH38 : (distanceToMinimum <= 99999)) (PreH39 : (0 <= distanceToMaximum)) (PreH40 : (distanceToMaximum <= 99999)) (PreH41 : (distanceToMinimum = (index - minimumIndex ))) (PreH42 : (distanceToMaximum = (index - maximumIndex ))) (PreH43 : (distanceToMinimum <= width)) (PreH44 : (distanceToMaximum <= width)) (PreH45 : (width = distanceToMinimum)) (PreH46 : (0 <= width)) (PreH47 : (width <= 99999)) (PreH48 : (0 <= maximumArea)) (PreH49 : (maximumArea <= 999990000)) (PreH50 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH51 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH52 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH53 : ((@Forall Z) (Z.le (0)) l )) (PreH54 : ((@Forall Z) (Z.ge (10000)) l )),
  (ProcessedContainerMaximumNLogN l sorted_i (k + 1 ) maximumArea )
.

Definition maxAreaNLogN_entail_wit_9_4_split_goal_2 :=
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (maximumArea <= INT_MAX)) (PreH2 : (distanceToMaximum <= INT_MAX)) (PreH3 : (maximumIndex <= INT_MAX)) (PreH4 : (minimumIndex <= INT_MAX)) (PreH5 : (currentHeight <= INT_MAX)) (PreH6 : (index <= INT_MAX)) (PreH7 : (k <= INT_MAX)) (PreH8 : (heightSize <= INT_MAX)) (PreH9 : ((width * currentHeight ) <= INT_MAX)) (PreH10 : (maximumArea >= INT_MIN)) (PreH11 : (distanceToMaximum >= INT_MIN)) (PreH12 : (maximumIndex >= INT_MIN)) (PreH13 : (minimumIndex >= INT_MIN)) (PreH14 : (currentHeight >= INT_MIN)) (PreH15 : (index >= INT_MIN)) (PreH16 : (k >= INT_MIN)) (PreH17 : (heightSize >= INT_MIN)) (PreH18 : ((width * currentHeight ) >= INT_MIN)) (PreH19 : (index > maximumIndex)) (PreH20 : (index >= minimumIndex)) (PreH21 : ((width * currentHeight ) <= maximumArea)) (PreH22 : (2 <= heightSize)) (PreH23 : (heightSize <= 100000)) (PreH24 : (((@Zlength Z) (l)) = heightSize)) (PreH25 : (1 <= k)) (PreH26 : (k < heightSize)) (PreH27 : (index = (Znth k sorted_i 0))) (PreH28 : (currentHeight = (Znth k sorted_h 0))) (PreH29 : (currentHeight = (Znth index l 0))) (PreH30 : (0 <= index)) (PreH31 : (index < heightSize)) (PreH32 : (0 <= minimumIndex)) (PreH33 : (minimumIndex <= maximumIndex)) (PreH34 : (maximumIndex < heightSize)) (PreH35 : (0 <= currentHeight)) (PreH36 : (currentHeight <= 10000)) (PreH37 : (0 <= distanceToMinimum)) (PreH38 : (distanceToMinimum <= 99999)) (PreH39 : (0 <= distanceToMaximum)) (PreH40 : (distanceToMaximum <= 99999)) (PreH41 : (distanceToMinimum = (index - minimumIndex ))) (PreH42 : (distanceToMaximum = (index - maximumIndex ))) (PreH43 : (distanceToMinimum <= width)) (PreH44 : (distanceToMaximum <= width)) (PreH45 : (width = distanceToMinimum)) (PreH46 : (0 <= width)) (PreH47 : (width <= 99999)) (PreH48 : (0 <= maximumArea)) (PreH49 : (maximumArea <= 999990000)) (PreH50 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH51 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH52 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH53 : ((@Forall Z) (Z.le (0)) l )) (PreH54 : ((@Forall Z) (Z.ge (10000)) l )),
  (ProcessedIndexEndpointsNLogN sorted_i (k + 1 ) minimumIndex index )
.

Definition maxAreaNLogN_entail_wit_9_5 :=
(
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (distanceToMaximum = distanceToMaximum)) (PreH3 : (distanceToMinimum <= INT_MAX)) (PreH4 : (maximumIndex <= INT_MAX)) (PreH5 : (minimumIndex <= INT_MAX)) (PreH6 : (currentHeight <= INT_MAX)) (PreH7 : (index <= INT_MAX)) (PreH8 : (k <= INT_MAX)) (PreH9 : (heightSize <= INT_MAX)) (PreH10 : ((width * currentHeight ) <= INT_MAX)) (PreH11 : (distanceToMinimum >= INT_MIN)) (PreH12 : (maximumIndex >= INT_MIN)) (PreH13 : (minimumIndex >= INT_MIN)) (PreH14 : (currentHeight >= INT_MIN)) (PreH15 : (index >= INT_MIN)) (PreH16 : (k >= INT_MIN)) (PreH17 : (heightSize >= INT_MIN)) (PreH18 : ((width * currentHeight ) >= INT_MIN)) (PreH19 : (index < minimumIndex)) (PreH20 : ((width * currentHeight ) > maximumArea)) (PreH21 : (2 <= heightSize)) (PreH22 : (heightSize <= 100000)) (PreH23 : (((@Zlength Z) (l)) = heightSize)) (PreH24 : (1 <= k)) (PreH25 : (k < heightSize)) (PreH26 : (index = (Znth k sorted_i 0))) (PreH27 : (currentHeight = (Znth k sorted_h 0))) (PreH28 : (currentHeight = (Znth index l 0))) (PreH29 : (0 <= index)) (PreH30 : (index < heightSize)) (PreH31 : (0 <= minimumIndex)) (PreH32 : (minimumIndex <= maximumIndex)) (PreH33 : (maximumIndex < heightSize)) (PreH34 : (0 <= currentHeight)) (PreH35 : (currentHeight <= 10000)) (PreH36 : (0 <= distanceToMinimum)) (PreH37 : (distanceToMinimum <= 99999)) (PreH38 : (0 <= distanceToMaximum)) (PreH39 : (distanceToMaximum <= 99999)) (PreH40 : (distanceToMinimum = (minimumIndex - index ))) (PreH41 : (distanceToMaximum = (maximumIndex - index ))) (PreH42 : (distanceToMinimum <= width)) (PreH43 : (distanceToMaximum <= width)) (PreH44 : (width = distanceToMaximum)) (PreH45 : (0 <= width)) (PreH46 : (width <= 99999)) (PreH47 : (0 <= maximumArea)) (PreH48 : (maximumArea <= 999990000)) (PreH49 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH50 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH51 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH52 : ((@Forall Z) (Z.le (0)) l )) (PreH53 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  EX (sorted_h_2: (@list Z))  (sorted_i_2: (@list Z))  (buffer_h_2: (@list Z))  (buffer_i_2: (@list Z)) ,
  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (1 <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= heightSize) ”
  &&  “ (0 <= index) ”
  &&  “ (index <= maximumIndex) ”
  &&  “ (maximumIndex < heightSize) ”
  &&  “ (0 <= (width * currentHeight )) ”
  &&  “ ((width * currentHeight ) <= 999990000) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2 ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i_2 (k + 1 ) index maximumIndex ) ”
  &&  “ (ProcessedContainerMaximumNLogN l sorted_i_2 (k + 1 ) (width * currentHeight ) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h_2 )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i_2 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2 )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2 )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
) \/
(
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (distanceToMinimum <= INT_MAX)) (PreH3 : (maximumIndex <= INT_MAX)) (PreH4 : (minimumIndex <= INT_MAX)) (PreH5 : (currentHeight <= INT_MAX)) (PreH6 : (index <= INT_MAX)) (PreH7 : (k <= INT_MAX)) (PreH8 : (heightSize <= INT_MAX)) (PreH9 : ((width * currentHeight ) <= INT_MAX)) (PreH10 : (distanceToMinimum >= INT_MIN)) (PreH11 : (maximumIndex >= INT_MIN)) (PreH12 : (minimumIndex >= INT_MIN)) (PreH13 : (currentHeight >= INT_MIN)) (PreH14 : (index >= INT_MIN)) (PreH15 : (k >= INT_MIN)) (PreH16 : (heightSize >= INT_MIN)) (PreH17 : ((width * currentHeight ) >= INT_MIN)) (PreH18 : (index < minimumIndex)) (PreH19 : ((width * currentHeight ) > maximumArea)) (PreH20 : (2 <= heightSize)) (PreH21 : (heightSize <= 100000)) (PreH22 : (((@Zlength Z) (l)) = heightSize)) (PreH23 : (1 <= k)) (PreH24 : (k < heightSize)) (PreH25 : (index = (Znth k sorted_i 0))) (PreH26 : (currentHeight = (Znth k sorted_h 0))) (PreH27 : (currentHeight = (Znth index l 0))) (PreH28 : (0 <= index)) (PreH29 : (index < heightSize)) (PreH30 : (0 <= minimumIndex)) (PreH31 : (minimumIndex <= maximumIndex)) (PreH32 : (maximumIndex < heightSize)) (PreH33 : (0 <= currentHeight)) (PreH34 : (currentHeight <= 10000)) (PreH35 : (0 <= distanceToMinimum)) (PreH36 : (distanceToMinimum <= 99999)) (PreH37 : (0 <= distanceToMaximum)) (PreH38 : (distanceToMaximum <= 99999)) (PreH39 : (distanceToMinimum = (minimumIndex - index ))) (PreH40 : (distanceToMaximum = (maximumIndex - index ))) (PreH41 : (distanceToMinimum <= width)) (PreH42 : (distanceToMaximum <= width)) (PreH43 : (width = distanceToMaximum)) (PreH44 : (0 <= width)) (PreH45 : (width <= 99999)) (PreH46 : (0 <= maximumArea)) (PreH47 : (maximumArea <= 999990000)) (PreH48 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH49 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH50 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH51 : ((@Forall Z) (Z.le (0)) l )) (PreH52 : ((@Forall Z) (Z.ge (10000)) l )),
  TT && emp 
|--
  “ (ProcessedContainerMaximumNLogN l sorted_i (k + 1 ) (distanceToMaximum * currentHeight ) ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i (k + 1 ) index maximumIndex ) ”
  &&  emp
).

Definition maxAreaNLogN_entail_wit_9_5_split_goal_1 :=
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (distanceToMinimum <= INT_MAX)) (PreH3 : (maximumIndex <= INT_MAX)) (PreH4 : (minimumIndex <= INT_MAX)) (PreH5 : (currentHeight <= INT_MAX)) (PreH6 : (index <= INT_MAX)) (PreH7 : (k <= INT_MAX)) (PreH8 : (heightSize <= INT_MAX)) (PreH9 : ((width * currentHeight ) <= INT_MAX)) (PreH10 : (distanceToMinimum >= INT_MIN)) (PreH11 : (maximumIndex >= INT_MIN)) (PreH12 : (minimumIndex >= INT_MIN)) (PreH13 : (currentHeight >= INT_MIN)) (PreH14 : (index >= INT_MIN)) (PreH15 : (k >= INT_MIN)) (PreH16 : (heightSize >= INT_MIN)) (PreH17 : ((width * currentHeight ) >= INT_MIN)) (PreH18 : (index < minimumIndex)) (PreH19 : ((width * currentHeight ) > maximumArea)) (PreH20 : (2 <= heightSize)) (PreH21 : (heightSize <= 100000)) (PreH22 : (((@Zlength Z) (l)) = heightSize)) (PreH23 : (1 <= k)) (PreH24 : (k < heightSize)) (PreH25 : (index = (Znth k sorted_i 0))) (PreH26 : (currentHeight = (Znth k sorted_h 0))) (PreH27 : (currentHeight = (Znth index l 0))) (PreH28 : (0 <= index)) (PreH29 : (index < heightSize)) (PreH30 : (0 <= minimumIndex)) (PreH31 : (minimumIndex <= maximumIndex)) (PreH32 : (maximumIndex < heightSize)) (PreH33 : (0 <= currentHeight)) (PreH34 : (currentHeight <= 10000)) (PreH35 : (0 <= distanceToMinimum)) (PreH36 : (distanceToMinimum <= 99999)) (PreH37 : (0 <= distanceToMaximum)) (PreH38 : (distanceToMaximum <= 99999)) (PreH39 : (distanceToMinimum = (minimumIndex - index ))) (PreH40 : (distanceToMaximum = (maximumIndex - index ))) (PreH41 : (distanceToMinimum <= width)) (PreH42 : (distanceToMaximum <= width)) (PreH43 : (width = distanceToMaximum)) (PreH44 : (0 <= width)) (PreH45 : (width <= 99999)) (PreH46 : (0 <= maximumArea)) (PreH47 : (maximumArea <= 999990000)) (PreH48 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH49 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH50 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH51 : ((@Forall Z) (Z.le (0)) l )) (PreH52 : ((@Forall Z) (Z.ge (10000)) l )),
  (ProcessedContainerMaximumNLogN l sorted_i (k + 1 ) (distanceToMaximum * currentHeight ) )
.

Definition maxAreaNLogN_entail_wit_9_5_split_goal_2 :=
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (distanceToMinimum <= INT_MAX)) (PreH3 : (maximumIndex <= INT_MAX)) (PreH4 : (minimumIndex <= INT_MAX)) (PreH5 : (currentHeight <= INT_MAX)) (PreH6 : (index <= INT_MAX)) (PreH7 : (k <= INT_MAX)) (PreH8 : (heightSize <= INT_MAX)) (PreH9 : ((width * currentHeight ) <= INT_MAX)) (PreH10 : (distanceToMinimum >= INT_MIN)) (PreH11 : (maximumIndex >= INT_MIN)) (PreH12 : (minimumIndex >= INT_MIN)) (PreH13 : (currentHeight >= INT_MIN)) (PreH14 : (index >= INT_MIN)) (PreH15 : (k >= INT_MIN)) (PreH16 : (heightSize >= INT_MIN)) (PreH17 : ((width * currentHeight ) >= INT_MIN)) (PreH18 : (index < minimumIndex)) (PreH19 : ((width * currentHeight ) > maximumArea)) (PreH20 : (2 <= heightSize)) (PreH21 : (heightSize <= 100000)) (PreH22 : (((@Zlength Z) (l)) = heightSize)) (PreH23 : (1 <= k)) (PreH24 : (k < heightSize)) (PreH25 : (index = (Znth k sorted_i 0))) (PreH26 : (currentHeight = (Znth k sorted_h 0))) (PreH27 : (currentHeight = (Znth index l 0))) (PreH28 : (0 <= index)) (PreH29 : (index < heightSize)) (PreH30 : (0 <= minimumIndex)) (PreH31 : (minimumIndex <= maximumIndex)) (PreH32 : (maximumIndex < heightSize)) (PreH33 : (0 <= currentHeight)) (PreH34 : (currentHeight <= 10000)) (PreH35 : (0 <= distanceToMinimum)) (PreH36 : (distanceToMinimum <= 99999)) (PreH37 : (0 <= distanceToMaximum)) (PreH38 : (distanceToMaximum <= 99999)) (PreH39 : (distanceToMinimum = (minimumIndex - index ))) (PreH40 : (distanceToMaximum = (maximumIndex - index ))) (PreH41 : (distanceToMinimum <= width)) (PreH42 : (distanceToMaximum <= width)) (PreH43 : (width = distanceToMaximum)) (PreH44 : (0 <= width)) (PreH45 : (width <= 99999)) (PreH46 : (0 <= maximumArea)) (PreH47 : (maximumArea <= 999990000)) (PreH48 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH49 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH50 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH51 : ((@Forall Z) (Z.le (0)) l )) (PreH52 : ((@Forall Z) (Z.ge (10000)) l )),
  (ProcessedIndexEndpointsNLogN sorted_i (k + 1 ) index maximumIndex )
.

Definition maxAreaNLogN_entail_wit_9_6 :=
(
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (distanceToMaximum = distanceToMaximum)) (PreH3 : (distanceToMinimum <= INT_MAX)) (PreH4 : (maximumIndex <= INT_MAX)) (PreH5 : (minimumIndex <= INT_MAX)) (PreH6 : (currentHeight <= INT_MAX)) (PreH7 : (index <= INT_MAX)) (PreH8 : (k <= INT_MAX)) (PreH9 : (heightSize <= INT_MAX)) (PreH10 : ((width * currentHeight ) <= INT_MAX)) (PreH11 : (distanceToMinimum >= INT_MIN)) (PreH12 : (maximumIndex >= INT_MIN)) (PreH13 : (minimumIndex >= INT_MIN)) (PreH14 : (currentHeight >= INT_MIN)) (PreH15 : (index >= INT_MIN)) (PreH16 : (k >= INT_MIN)) (PreH17 : (heightSize >= INT_MIN)) (PreH18 : ((width * currentHeight ) >= INT_MIN)) (PreH19 : (index < minimumIndex)) (PreH20 : ((width * currentHeight ) > maximumArea)) (PreH21 : (2 <= heightSize)) (PreH22 : (heightSize <= 100000)) (PreH23 : (((@Zlength Z) (l)) = heightSize)) (PreH24 : (1 <= k)) (PreH25 : (k < heightSize)) (PreH26 : (index = (Znth k sorted_i 0))) (PreH27 : (currentHeight = (Znth k sorted_h 0))) (PreH28 : (currentHeight = (Znth index l 0))) (PreH29 : (0 <= index)) (PreH30 : (index < heightSize)) (PreH31 : (0 <= minimumIndex)) (PreH32 : (minimumIndex <= maximumIndex)) (PreH33 : (maximumIndex < heightSize)) (PreH34 : (0 <= currentHeight)) (PreH35 : (currentHeight <= 10000)) (PreH36 : (0 <= distanceToMinimum)) (PreH37 : (distanceToMinimum <= 99999)) (PreH38 : (0 <= distanceToMaximum)) (PreH39 : (distanceToMaximum <= 99999)) (PreH40 : (distanceToMinimum = (minimumIndex - index ))) (PreH41 : (distanceToMaximum = (maximumIndex - index ))) (PreH42 : (distanceToMinimum <= width)) (PreH43 : (distanceToMaximum <= width)) (PreH44 : (width = distanceToMinimum)) (PreH45 : (0 <= width)) (PreH46 : (width <= 99999)) (PreH47 : (0 <= maximumArea)) (PreH48 : (maximumArea <= 999990000)) (PreH49 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH50 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH51 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH52 : ((@Forall Z) (Z.le (0)) l )) (PreH53 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  EX (sorted_h_2: (@list Z))  (sorted_i_2: (@list Z))  (buffer_h_2: (@list Z))  (buffer_i_2: (@list Z)) ,
  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (1 <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= heightSize) ”
  &&  “ (0 <= index) ”
  &&  “ (index <= maximumIndex) ”
  &&  “ (maximumIndex < heightSize) ”
  &&  “ (0 <= (width * currentHeight )) ”
  &&  “ ((width * currentHeight ) <= 999990000) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2 ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i_2 (k + 1 ) index maximumIndex ) ”
  &&  “ (ProcessedContainerMaximumNLogN l sorted_i_2 (k + 1 ) (width * currentHeight ) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h_2 )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i_2 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2 )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2 )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
) \/
(
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (distanceToMinimum <= INT_MAX)) (PreH3 : (maximumIndex <= INT_MAX)) (PreH4 : (minimumIndex <= INT_MAX)) (PreH5 : (currentHeight <= INT_MAX)) (PreH6 : (index <= INT_MAX)) (PreH7 : (k <= INT_MAX)) (PreH8 : (heightSize <= INT_MAX)) (PreH9 : ((width * currentHeight ) <= INT_MAX)) (PreH10 : (distanceToMinimum >= INT_MIN)) (PreH11 : (maximumIndex >= INT_MIN)) (PreH12 : (minimumIndex >= INT_MIN)) (PreH13 : (currentHeight >= INT_MIN)) (PreH14 : (index >= INT_MIN)) (PreH15 : (k >= INT_MIN)) (PreH16 : (heightSize >= INT_MIN)) (PreH17 : ((width * currentHeight ) >= INT_MIN)) (PreH18 : (index < minimumIndex)) (PreH19 : ((width * currentHeight ) > maximumArea)) (PreH20 : (2 <= heightSize)) (PreH21 : (heightSize <= 100000)) (PreH22 : (((@Zlength Z) (l)) = heightSize)) (PreH23 : (1 <= k)) (PreH24 : (k < heightSize)) (PreH25 : (index = (Znth k sorted_i 0))) (PreH26 : (currentHeight = (Znth k sorted_h 0))) (PreH27 : (currentHeight = (Znth index l 0))) (PreH28 : (0 <= index)) (PreH29 : (index < heightSize)) (PreH30 : (0 <= minimumIndex)) (PreH31 : (minimumIndex <= maximumIndex)) (PreH32 : (maximumIndex < heightSize)) (PreH33 : (0 <= currentHeight)) (PreH34 : (currentHeight <= 10000)) (PreH35 : (0 <= distanceToMinimum)) (PreH36 : (distanceToMinimum <= 99999)) (PreH37 : (0 <= distanceToMaximum)) (PreH38 : (distanceToMaximum <= 99999)) (PreH39 : (distanceToMinimum = (minimumIndex - index ))) (PreH40 : (distanceToMaximum = (maximumIndex - index ))) (PreH41 : (distanceToMinimum <= width)) (PreH42 : (distanceToMaximum <= width)) (PreH43 : (width = distanceToMinimum)) (PreH44 : (0 <= width)) (PreH45 : (width <= 99999)) (PreH46 : (0 <= maximumArea)) (PreH47 : (maximumArea <= 999990000)) (PreH48 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH49 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH50 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH51 : ((@Forall Z) (Z.le (0)) l )) (PreH52 : ((@Forall Z) (Z.ge (10000)) l )),
  TT && emp 
|--
  “ (ProcessedContainerMaximumNLogN l sorted_i (k + 1 ) (distanceToMinimum * currentHeight ) ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i (k + 1 ) index maximumIndex ) ”
  &&  emp
).

Definition maxAreaNLogN_entail_wit_9_6_split_goal_1 :=
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (distanceToMinimum <= INT_MAX)) (PreH3 : (maximumIndex <= INT_MAX)) (PreH4 : (minimumIndex <= INT_MAX)) (PreH5 : (currentHeight <= INT_MAX)) (PreH6 : (index <= INT_MAX)) (PreH7 : (k <= INT_MAX)) (PreH8 : (heightSize <= INT_MAX)) (PreH9 : ((width * currentHeight ) <= INT_MAX)) (PreH10 : (distanceToMinimum >= INT_MIN)) (PreH11 : (maximumIndex >= INT_MIN)) (PreH12 : (minimumIndex >= INT_MIN)) (PreH13 : (currentHeight >= INT_MIN)) (PreH14 : (index >= INT_MIN)) (PreH15 : (k >= INT_MIN)) (PreH16 : (heightSize >= INT_MIN)) (PreH17 : ((width * currentHeight ) >= INT_MIN)) (PreH18 : (index < minimumIndex)) (PreH19 : ((width * currentHeight ) > maximumArea)) (PreH20 : (2 <= heightSize)) (PreH21 : (heightSize <= 100000)) (PreH22 : (((@Zlength Z) (l)) = heightSize)) (PreH23 : (1 <= k)) (PreH24 : (k < heightSize)) (PreH25 : (index = (Znth k sorted_i 0))) (PreH26 : (currentHeight = (Znth k sorted_h 0))) (PreH27 : (currentHeight = (Znth index l 0))) (PreH28 : (0 <= index)) (PreH29 : (index < heightSize)) (PreH30 : (0 <= minimumIndex)) (PreH31 : (minimumIndex <= maximumIndex)) (PreH32 : (maximumIndex < heightSize)) (PreH33 : (0 <= currentHeight)) (PreH34 : (currentHeight <= 10000)) (PreH35 : (0 <= distanceToMinimum)) (PreH36 : (distanceToMinimum <= 99999)) (PreH37 : (0 <= distanceToMaximum)) (PreH38 : (distanceToMaximum <= 99999)) (PreH39 : (distanceToMinimum = (minimumIndex - index ))) (PreH40 : (distanceToMaximum = (maximumIndex - index ))) (PreH41 : (distanceToMinimum <= width)) (PreH42 : (distanceToMaximum <= width)) (PreH43 : (width = distanceToMinimum)) (PreH44 : (0 <= width)) (PreH45 : (width <= 99999)) (PreH46 : (0 <= maximumArea)) (PreH47 : (maximumArea <= 999990000)) (PreH48 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH49 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH50 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH51 : ((@Forall Z) (Z.le (0)) l )) (PreH52 : ((@Forall Z) (Z.ge (10000)) l )),
  (ProcessedContainerMaximumNLogN l sorted_i (k + 1 ) (distanceToMinimum * currentHeight ) )
.

Definition maxAreaNLogN_entail_wit_9_6_split_goal_2 :=
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (distanceToMinimum <= INT_MAX)) (PreH3 : (maximumIndex <= INT_MAX)) (PreH4 : (minimumIndex <= INT_MAX)) (PreH5 : (currentHeight <= INT_MAX)) (PreH6 : (index <= INT_MAX)) (PreH7 : (k <= INT_MAX)) (PreH8 : (heightSize <= INT_MAX)) (PreH9 : ((width * currentHeight ) <= INT_MAX)) (PreH10 : (distanceToMinimum >= INT_MIN)) (PreH11 : (maximumIndex >= INT_MIN)) (PreH12 : (minimumIndex >= INT_MIN)) (PreH13 : (currentHeight >= INT_MIN)) (PreH14 : (index >= INT_MIN)) (PreH15 : (k >= INT_MIN)) (PreH16 : (heightSize >= INT_MIN)) (PreH17 : ((width * currentHeight ) >= INT_MIN)) (PreH18 : (index < minimumIndex)) (PreH19 : ((width * currentHeight ) > maximumArea)) (PreH20 : (2 <= heightSize)) (PreH21 : (heightSize <= 100000)) (PreH22 : (((@Zlength Z) (l)) = heightSize)) (PreH23 : (1 <= k)) (PreH24 : (k < heightSize)) (PreH25 : (index = (Znth k sorted_i 0))) (PreH26 : (currentHeight = (Znth k sorted_h 0))) (PreH27 : (currentHeight = (Znth index l 0))) (PreH28 : (0 <= index)) (PreH29 : (index < heightSize)) (PreH30 : (0 <= minimumIndex)) (PreH31 : (minimumIndex <= maximumIndex)) (PreH32 : (maximumIndex < heightSize)) (PreH33 : (0 <= currentHeight)) (PreH34 : (currentHeight <= 10000)) (PreH35 : (0 <= distanceToMinimum)) (PreH36 : (distanceToMinimum <= 99999)) (PreH37 : (0 <= distanceToMaximum)) (PreH38 : (distanceToMaximum <= 99999)) (PreH39 : (distanceToMinimum = (minimumIndex - index ))) (PreH40 : (distanceToMaximum = (maximumIndex - index ))) (PreH41 : (distanceToMinimum <= width)) (PreH42 : (distanceToMaximum <= width)) (PreH43 : (width = distanceToMinimum)) (PreH44 : (0 <= width)) (PreH45 : (width <= 99999)) (PreH46 : (0 <= maximumArea)) (PreH47 : (maximumArea <= 999990000)) (PreH48 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH49 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH50 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH51 : ((@Forall Z) (Z.le (0)) l )) (PreH52 : ((@Forall Z) (Z.ge (10000)) l )),
  (ProcessedIndexEndpointsNLogN sorted_i (k + 1 ) index maximumIndex )
.

Definition maxAreaNLogN_entail_wit_9_7 :=
(
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (distanceToMaximum = distanceToMaximum)) (PreH3 : (maximumArea <= INT_MAX)) (PreH4 : (distanceToMinimum <= INT_MAX)) (PreH5 : (maximumIndex <= INT_MAX)) (PreH6 : (minimumIndex <= INT_MAX)) (PreH7 : (currentHeight <= INT_MAX)) (PreH8 : (index <= INT_MAX)) (PreH9 : (k <= INT_MAX)) (PreH10 : (heightSize <= INT_MAX)) (PreH11 : ((width * currentHeight ) <= INT_MAX)) (PreH12 : (maximumArea >= INT_MIN)) (PreH13 : (distanceToMinimum >= INT_MIN)) (PreH14 : (maximumIndex >= INT_MIN)) (PreH15 : (minimumIndex >= INT_MIN)) (PreH16 : (currentHeight >= INT_MIN)) (PreH17 : (index >= INT_MIN)) (PreH18 : (k >= INT_MIN)) (PreH19 : (heightSize >= INT_MIN)) (PreH20 : ((width * currentHeight ) >= INT_MIN)) (PreH21 : (index < minimumIndex)) (PreH22 : ((width * currentHeight ) <= maximumArea)) (PreH23 : (2 <= heightSize)) (PreH24 : (heightSize <= 100000)) (PreH25 : (((@Zlength Z) (l)) = heightSize)) (PreH26 : (1 <= k)) (PreH27 : (k < heightSize)) (PreH28 : (index = (Znth k sorted_i 0))) (PreH29 : (currentHeight = (Znth k sorted_h 0))) (PreH30 : (currentHeight = (Znth index l 0))) (PreH31 : (0 <= index)) (PreH32 : (index < heightSize)) (PreH33 : (0 <= minimumIndex)) (PreH34 : (minimumIndex <= maximumIndex)) (PreH35 : (maximumIndex < heightSize)) (PreH36 : (0 <= currentHeight)) (PreH37 : (currentHeight <= 10000)) (PreH38 : (0 <= distanceToMinimum)) (PreH39 : (distanceToMinimum <= 99999)) (PreH40 : (0 <= distanceToMaximum)) (PreH41 : (distanceToMaximum <= 99999)) (PreH42 : (distanceToMinimum = (minimumIndex - index ))) (PreH43 : (distanceToMaximum = (maximumIndex - index ))) (PreH44 : (distanceToMinimum <= width)) (PreH45 : (distanceToMaximum <= width)) (PreH46 : (width = distanceToMaximum)) (PreH47 : (0 <= width)) (PreH48 : (width <= 99999)) (PreH49 : (0 <= maximumArea)) (PreH50 : (maximumArea <= 999990000)) (PreH51 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH52 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH53 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH54 : ((@Forall Z) (Z.le (0)) l )) (PreH55 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  EX (sorted_h_2: (@list Z))  (sorted_i_2: (@list Z))  (buffer_h_2: (@list Z))  (buffer_i_2: (@list Z)) ,
  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (1 <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= heightSize) ”
  &&  “ (0 <= index) ”
  &&  “ (index <= maximumIndex) ”
  &&  “ (maximumIndex < heightSize) ”
  &&  “ (0 <= maximumArea) ”
  &&  “ (maximumArea <= 999990000) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2 ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i_2 (k + 1 ) index maximumIndex ) ”
  &&  “ (ProcessedContainerMaximumNLogN l sorted_i_2 (k + 1 ) maximumArea ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h_2 )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i_2 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2 )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2 )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
) \/
(
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (maximumArea <= INT_MAX)) (PreH3 : (distanceToMinimum <= INT_MAX)) (PreH4 : (maximumIndex <= INT_MAX)) (PreH5 : (minimumIndex <= INT_MAX)) (PreH6 : (currentHeight <= INT_MAX)) (PreH7 : (index <= INT_MAX)) (PreH8 : (k <= INT_MAX)) (PreH9 : (heightSize <= INT_MAX)) (PreH10 : ((width * currentHeight ) <= INT_MAX)) (PreH11 : (maximumArea >= INT_MIN)) (PreH12 : (distanceToMinimum >= INT_MIN)) (PreH13 : (maximumIndex >= INT_MIN)) (PreH14 : (minimumIndex >= INT_MIN)) (PreH15 : (currentHeight >= INT_MIN)) (PreH16 : (index >= INT_MIN)) (PreH17 : (k >= INT_MIN)) (PreH18 : (heightSize >= INT_MIN)) (PreH19 : ((width * currentHeight ) >= INT_MIN)) (PreH20 : (index < minimumIndex)) (PreH21 : ((width * currentHeight ) <= maximumArea)) (PreH22 : (2 <= heightSize)) (PreH23 : (heightSize <= 100000)) (PreH24 : (((@Zlength Z) (l)) = heightSize)) (PreH25 : (1 <= k)) (PreH26 : (k < heightSize)) (PreH27 : (index = (Znth k sorted_i 0))) (PreH28 : (currentHeight = (Znth k sorted_h 0))) (PreH29 : (currentHeight = (Znth index l 0))) (PreH30 : (0 <= index)) (PreH31 : (index < heightSize)) (PreH32 : (0 <= minimumIndex)) (PreH33 : (minimumIndex <= maximumIndex)) (PreH34 : (maximumIndex < heightSize)) (PreH35 : (0 <= currentHeight)) (PreH36 : (currentHeight <= 10000)) (PreH37 : (0 <= distanceToMinimum)) (PreH38 : (distanceToMinimum <= 99999)) (PreH39 : (0 <= distanceToMaximum)) (PreH40 : (distanceToMaximum <= 99999)) (PreH41 : (distanceToMinimum = (minimumIndex - index ))) (PreH42 : (distanceToMaximum = (maximumIndex - index ))) (PreH43 : (distanceToMinimum <= width)) (PreH44 : (distanceToMaximum <= width)) (PreH45 : (width = distanceToMaximum)) (PreH46 : (0 <= width)) (PreH47 : (width <= 99999)) (PreH48 : (0 <= maximumArea)) (PreH49 : (maximumArea <= 999990000)) (PreH50 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH51 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH52 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH53 : ((@Forall Z) (Z.le (0)) l )) (PreH54 : ((@Forall Z) (Z.ge (10000)) l )),
  TT && emp 
|--
  “ (ProcessedContainerMaximumNLogN l sorted_i (k + 1 ) maximumArea ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i (k + 1 ) index maximumIndex ) ”
  &&  emp
).

Definition maxAreaNLogN_entail_wit_9_7_split_goal_1 :=
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (maximumArea <= INT_MAX)) (PreH3 : (distanceToMinimum <= INT_MAX)) (PreH4 : (maximumIndex <= INT_MAX)) (PreH5 : (minimumIndex <= INT_MAX)) (PreH6 : (currentHeight <= INT_MAX)) (PreH7 : (index <= INT_MAX)) (PreH8 : (k <= INT_MAX)) (PreH9 : (heightSize <= INT_MAX)) (PreH10 : ((width * currentHeight ) <= INT_MAX)) (PreH11 : (maximumArea >= INT_MIN)) (PreH12 : (distanceToMinimum >= INT_MIN)) (PreH13 : (maximumIndex >= INT_MIN)) (PreH14 : (minimumIndex >= INT_MIN)) (PreH15 : (currentHeight >= INT_MIN)) (PreH16 : (index >= INT_MIN)) (PreH17 : (k >= INT_MIN)) (PreH18 : (heightSize >= INT_MIN)) (PreH19 : ((width * currentHeight ) >= INT_MIN)) (PreH20 : (index < minimumIndex)) (PreH21 : ((width * currentHeight ) <= maximumArea)) (PreH22 : (2 <= heightSize)) (PreH23 : (heightSize <= 100000)) (PreH24 : (((@Zlength Z) (l)) = heightSize)) (PreH25 : (1 <= k)) (PreH26 : (k < heightSize)) (PreH27 : (index = (Znth k sorted_i 0))) (PreH28 : (currentHeight = (Znth k sorted_h 0))) (PreH29 : (currentHeight = (Znth index l 0))) (PreH30 : (0 <= index)) (PreH31 : (index < heightSize)) (PreH32 : (0 <= minimumIndex)) (PreH33 : (minimumIndex <= maximumIndex)) (PreH34 : (maximumIndex < heightSize)) (PreH35 : (0 <= currentHeight)) (PreH36 : (currentHeight <= 10000)) (PreH37 : (0 <= distanceToMinimum)) (PreH38 : (distanceToMinimum <= 99999)) (PreH39 : (0 <= distanceToMaximum)) (PreH40 : (distanceToMaximum <= 99999)) (PreH41 : (distanceToMinimum = (minimumIndex - index ))) (PreH42 : (distanceToMaximum = (maximumIndex - index ))) (PreH43 : (distanceToMinimum <= width)) (PreH44 : (distanceToMaximum <= width)) (PreH45 : (width = distanceToMaximum)) (PreH46 : (0 <= width)) (PreH47 : (width <= 99999)) (PreH48 : (0 <= maximumArea)) (PreH49 : (maximumArea <= 999990000)) (PreH50 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH51 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH52 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH53 : ((@Forall Z) (Z.le (0)) l )) (PreH54 : ((@Forall Z) (Z.ge (10000)) l )),
  (ProcessedContainerMaximumNLogN l sorted_i (k + 1 ) maximumArea )
.

Definition maxAreaNLogN_entail_wit_9_7_split_goal_2 :=
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (maximumArea <= INT_MAX)) (PreH3 : (distanceToMinimum <= INT_MAX)) (PreH4 : (maximumIndex <= INT_MAX)) (PreH5 : (minimumIndex <= INT_MAX)) (PreH6 : (currentHeight <= INT_MAX)) (PreH7 : (index <= INT_MAX)) (PreH8 : (k <= INT_MAX)) (PreH9 : (heightSize <= INT_MAX)) (PreH10 : ((width * currentHeight ) <= INT_MAX)) (PreH11 : (maximumArea >= INT_MIN)) (PreH12 : (distanceToMinimum >= INT_MIN)) (PreH13 : (maximumIndex >= INT_MIN)) (PreH14 : (minimumIndex >= INT_MIN)) (PreH15 : (currentHeight >= INT_MIN)) (PreH16 : (index >= INT_MIN)) (PreH17 : (k >= INT_MIN)) (PreH18 : (heightSize >= INT_MIN)) (PreH19 : ((width * currentHeight ) >= INT_MIN)) (PreH20 : (index < minimumIndex)) (PreH21 : ((width * currentHeight ) <= maximumArea)) (PreH22 : (2 <= heightSize)) (PreH23 : (heightSize <= 100000)) (PreH24 : (((@Zlength Z) (l)) = heightSize)) (PreH25 : (1 <= k)) (PreH26 : (k < heightSize)) (PreH27 : (index = (Znth k sorted_i 0))) (PreH28 : (currentHeight = (Znth k sorted_h 0))) (PreH29 : (currentHeight = (Znth index l 0))) (PreH30 : (0 <= index)) (PreH31 : (index < heightSize)) (PreH32 : (0 <= minimumIndex)) (PreH33 : (minimumIndex <= maximumIndex)) (PreH34 : (maximumIndex < heightSize)) (PreH35 : (0 <= currentHeight)) (PreH36 : (currentHeight <= 10000)) (PreH37 : (0 <= distanceToMinimum)) (PreH38 : (distanceToMinimum <= 99999)) (PreH39 : (0 <= distanceToMaximum)) (PreH40 : (distanceToMaximum <= 99999)) (PreH41 : (distanceToMinimum = (minimumIndex - index ))) (PreH42 : (distanceToMaximum = (maximumIndex - index ))) (PreH43 : (distanceToMinimum <= width)) (PreH44 : (distanceToMaximum <= width)) (PreH45 : (width = distanceToMaximum)) (PreH46 : (0 <= width)) (PreH47 : (width <= 99999)) (PreH48 : (0 <= maximumArea)) (PreH49 : (maximumArea <= 999990000)) (PreH50 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH51 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH52 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH53 : ((@Forall Z) (Z.le (0)) l )) (PreH54 : ((@Forall Z) (Z.ge (10000)) l )),
  (ProcessedIndexEndpointsNLogN sorted_i (k + 1 ) index maximumIndex )
.

Definition maxAreaNLogN_entail_wit_9_8 :=
(
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (distanceToMaximum = distanceToMaximum)) (PreH3 : (maximumArea <= INT_MAX)) (PreH4 : (distanceToMinimum <= INT_MAX)) (PreH5 : (maximumIndex <= INT_MAX)) (PreH6 : (minimumIndex <= INT_MAX)) (PreH7 : (currentHeight <= INT_MAX)) (PreH8 : (index <= INT_MAX)) (PreH9 : (k <= INT_MAX)) (PreH10 : (heightSize <= INT_MAX)) (PreH11 : ((width * currentHeight ) <= INT_MAX)) (PreH12 : (maximumArea >= INT_MIN)) (PreH13 : (distanceToMinimum >= INT_MIN)) (PreH14 : (maximumIndex >= INT_MIN)) (PreH15 : (minimumIndex >= INT_MIN)) (PreH16 : (currentHeight >= INT_MIN)) (PreH17 : (index >= INT_MIN)) (PreH18 : (k >= INT_MIN)) (PreH19 : (heightSize >= INT_MIN)) (PreH20 : ((width * currentHeight ) >= INT_MIN)) (PreH21 : (index < minimumIndex)) (PreH22 : ((width * currentHeight ) <= maximumArea)) (PreH23 : (2 <= heightSize)) (PreH24 : (heightSize <= 100000)) (PreH25 : (((@Zlength Z) (l)) = heightSize)) (PreH26 : (1 <= k)) (PreH27 : (k < heightSize)) (PreH28 : (index = (Znth k sorted_i 0))) (PreH29 : (currentHeight = (Znth k sorted_h 0))) (PreH30 : (currentHeight = (Znth index l 0))) (PreH31 : (0 <= index)) (PreH32 : (index < heightSize)) (PreH33 : (0 <= minimumIndex)) (PreH34 : (minimumIndex <= maximumIndex)) (PreH35 : (maximumIndex < heightSize)) (PreH36 : (0 <= currentHeight)) (PreH37 : (currentHeight <= 10000)) (PreH38 : (0 <= distanceToMinimum)) (PreH39 : (distanceToMinimum <= 99999)) (PreH40 : (0 <= distanceToMaximum)) (PreH41 : (distanceToMaximum <= 99999)) (PreH42 : (distanceToMinimum = (minimumIndex - index ))) (PreH43 : (distanceToMaximum = (maximumIndex - index ))) (PreH44 : (distanceToMinimum <= width)) (PreH45 : (distanceToMaximum <= width)) (PreH46 : (width = distanceToMinimum)) (PreH47 : (0 <= width)) (PreH48 : (width <= 99999)) (PreH49 : (0 <= maximumArea)) (PreH50 : (maximumArea <= 999990000)) (PreH51 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH52 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH53 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH54 : ((@Forall Z) (Z.le (0)) l )) (PreH55 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  EX (sorted_h_2: (@list Z))  (sorted_i_2: (@list Z))  (buffer_h_2: (@list Z))  (buffer_i_2: (@list Z)) ,
  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (1 <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= heightSize) ”
  &&  “ (0 <= index) ”
  &&  “ (index <= maximumIndex) ”
  &&  “ (maximumIndex < heightSize) ”
  &&  “ (0 <= maximumArea) ”
  &&  “ (maximumArea <= 999990000) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2 ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i_2 (k + 1 ) index maximumIndex ) ”
  &&  “ (ProcessedContainerMaximumNLogN l sorted_i_2 (k + 1 ) maximumArea ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h_2 )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i_2 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2 )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2 )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
) \/
(
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (maximumArea <= INT_MAX)) (PreH3 : (distanceToMinimum <= INT_MAX)) (PreH4 : (maximumIndex <= INT_MAX)) (PreH5 : (minimumIndex <= INT_MAX)) (PreH6 : (currentHeight <= INT_MAX)) (PreH7 : (index <= INT_MAX)) (PreH8 : (k <= INT_MAX)) (PreH9 : (heightSize <= INT_MAX)) (PreH10 : ((width * currentHeight ) <= INT_MAX)) (PreH11 : (maximumArea >= INT_MIN)) (PreH12 : (distanceToMinimum >= INT_MIN)) (PreH13 : (maximumIndex >= INT_MIN)) (PreH14 : (minimumIndex >= INT_MIN)) (PreH15 : (currentHeight >= INT_MIN)) (PreH16 : (index >= INT_MIN)) (PreH17 : (k >= INT_MIN)) (PreH18 : (heightSize >= INT_MIN)) (PreH19 : ((width * currentHeight ) >= INT_MIN)) (PreH20 : (index < minimumIndex)) (PreH21 : ((width * currentHeight ) <= maximumArea)) (PreH22 : (2 <= heightSize)) (PreH23 : (heightSize <= 100000)) (PreH24 : (((@Zlength Z) (l)) = heightSize)) (PreH25 : (1 <= k)) (PreH26 : (k < heightSize)) (PreH27 : (index = (Znth k sorted_i 0))) (PreH28 : (currentHeight = (Znth k sorted_h 0))) (PreH29 : (currentHeight = (Znth index l 0))) (PreH30 : (0 <= index)) (PreH31 : (index < heightSize)) (PreH32 : (0 <= minimumIndex)) (PreH33 : (minimumIndex <= maximumIndex)) (PreH34 : (maximumIndex < heightSize)) (PreH35 : (0 <= currentHeight)) (PreH36 : (currentHeight <= 10000)) (PreH37 : (0 <= distanceToMinimum)) (PreH38 : (distanceToMinimum <= 99999)) (PreH39 : (0 <= distanceToMaximum)) (PreH40 : (distanceToMaximum <= 99999)) (PreH41 : (distanceToMinimum = (minimumIndex - index ))) (PreH42 : (distanceToMaximum = (maximumIndex - index ))) (PreH43 : (distanceToMinimum <= width)) (PreH44 : (distanceToMaximum <= width)) (PreH45 : (width = distanceToMinimum)) (PreH46 : (0 <= width)) (PreH47 : (width <= 99999)) (PreH48 : (0 <= maximumArea)) (PreH49 : (maximumArea <= 999990000)) (PreH50 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH51 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH52 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH53 : ((@Forall Z) (Z.le (0)) l )) (PreH54 : ((@Forall Z) (Z.ge (10000)) l )),
  TT && emp 
|--
  “ (ProcessedContainerMaximumNLogN l sorted_i (k + 1 ) maximumArea ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i (k + 1 ) index maximumIndex ) ”
  &&  emp
).

Definition maxAreaNLogN_entail_wit_9_8_split_goal_1 :=
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (maximumArea <= INT_MAX)) (PreH3 : (distanceToMinimum <= INT_MAX)) (PreH4 : (maximumIndex <= INT_MAX)) (PreH5 : (minimumIndex <= INT_MAX)) (PreH6 : (currentHeight <= INT_MAX)) (PreH7 : (index <= INT_MAX)) (PreH8 : (k <= INT_MAX)) (PreH9 : (heightSize <= INT_MAX)) (PreH10 : ((width * currentHeight ) <= INT_MAX)) (PreH11 : (maximumArea >= INT_MIN)) (PreH12 : (distanceToMinimum >= INT_MIN)) (PreH13 : (maximumIndex >= INT_MIN)) (PreH14 : (minimumIndex >= INT_MIN)) (PreH15 : (currentHeight >= INT_MIN)) (PreH16 : (index >= INT_MIN)) (PreH17 : (k >= INT_MIN)) (PreH18 : (heightSize >= INT_MIN)) (PreH19 : ((width * currentHeight ) >= INT_MIN)) (PreH20 : (index < minimumIndex)) (PreH21 : ((width * currentHeight ) <= maximumArea)) (PreH22 : (2 <= heightSize)) (PreH23 : (heightSize <= 100000)) (PreH24 : (((@Zlength Z) (l)) = heightSize)) (PreH25 : (1 <= k)) (PreH26 : (k < heightSize)) (PreH27 : (index = (Znth k sorted_i 0))) (PreH28 : (currentHeight = (Znth k sorted_h 0))) (PreH29 : (currentHeight = (Znth index l 0))) (PreH30 : (0 <= index)) (PreH31 : (index < heightSize)) (PreH32 : (0 <= minimumIndex)) (PreH33 : (minimumIndex <= maximumIndex)) (PreH34 : (maximumIndex < heightSize)) (PreH35 : (0 <= currentHeight)) (PreH36 : (currentHeight <= 10000)) (PreH37 : (0 <= distanceToMinimum)) (PreH38 : (distanceToMinimum <= 99999)) (PreH39 : (0 <= distanceToMaximum)) (PreH40 : (distanceToMaximum <= 99999)) (PreH41 : (distanceToMinimum = (minimumIndex - index ))) (PreH42 : (distanceToMaximum = (maximumIndex - index ))) (PreH43 : (distanceToMinimum <= width)) (PreH44 : (distanceToMaximum <= width)) (PreH45 : (width = distanceToMinimum)) (PreH46 : (0 <= width)) (PreH47 : (width <= 99999)) (PreH48 : (0 <= maximumArea)) (PreH49 : (maximumArea <= 999990000)) (PreH50 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH51 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH52 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH53 : ((@Forall Z) (Z.le (0)) l )) (PreH54 : ((@Forall Z) (Z.ge (10000)) l )),
  (ProcessedContainerMaximumNLogN l sorted_i (k + 1 ) maximumArea )
.

Definition maxAreaNLogN_entail_wit_9_8_split_goal_2 :=
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (maximumArea <= INT_MAX)) (PreH3 : (distanceToMinimum <= INT_MAX)) (PreH4 : (maximumIndex <= INT_MAX)) (PreH5 : (minimumIndex <= INT_MAX)) (PreH6 : (currentHeight <= INT_MAX)) (PreH7 : (index <= INT_MAX)) (PreH8 : (k <= INT_MAX)) (PreH9 : (heightSize <= INT_MAX)) (PreH10 : ((width * currentHeight ) <= INT_MAX)) (PreH11 : (maximumArea >= INT_MIN)) (PreH12 : (distanceToMinimum >= INT_MIN)) (PreH13 : (maximumIndex >= INT_MIN)) (PreH14 : (minimumIndex >= INT_MIN)) (PreH15 : (currentHeight >= INT_MIN)) (PreH16 : (index >= INT_MIN)) (PreH17 : (k >= INT_MIN)) (PreH18 : (heightSize >= INT_MIN)) (PreH19 : ((width * currentHeight ) >= INT_MIN)) (PreH20 : (index < minimumIndex)) (PreH21 : ((width * currentHeight ) <= maximumArea)) (PreH22 : (2 <= heightSize)) (PreH23 : (heightSize <= 100000)) (PreH24 : (((@Zlength Z) (l)) = heightSize)) (PreH25 : (1 <= k)) (PreH26 : (k < heightSize)) (PreH27 : (index = (Znth k sorted_i 0))) (PreH28 : (currentHeight = (Znth k sorted_h 0))) (PreH29 : (currentHeight = (Znth index l 0))) (PreH30 : (0 <= index)) (PreH31 : (index < heightSize)) (PreH32 : (0 <= minimumIndex)) (PreH33 : (minimumIndex <= maximumIndex)) (PreH34 : (maximumIndex < heightSize)) (PreH35 : (0 <= currentHeight)) (PreH36 : (currentHeight <= 10000)) (PreH37 : (0 <= distanceToMinimum)) (PreH38 : (distanceToMinimum <= 99999)) (PreH39 : (0 <= distanceToMaximum)) (PreH40 : (distanceToMaximum <= 99999)) (PreH41 : (distanceToMinimum = (minimumIndex - index ))) (PreH42 : (distanceToMaximum = (maximumIndex - index ))) (PreH43 : (distanceToMinimum <= width)) (PreH44 : (distanceToMaximum <= width)) (PreH45 : (width = distanceToMinimum)) (PreH46 : (0 <= width)) (PreH47 : (width <= 99999)) (PreH48 : (0 <= maximumArea)) (PreH49 : (maximumArea <= 999990000)) (PreH50 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH51 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH52 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH53 : ((@Forall Z) (Z.le (0)) l )) (PreH54 : ((@Forall Z) (Z.ge (10000)) l )),
  (ProcessedIndexEndpointsNLogN sorted_i (k + 1 ) index maximumIndex )
.

Definition maxAreaNLogN_entail_wit_9_9 :=
(
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index ))) (PreH24 : (distanceToMaximum = (maximumIndex - index ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  EX (sorted_h_2: (@list Z))  (sorted_i_2: (@list Z))  (buffer_h_2: (@list Z))  (buffer_i_2: (@list Z)) ,
  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (1 <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= heightSize) ”
  &&  “ (0 <= minimumIndex) ”
  &&  “ (minimumIndex <= maximumIndex) ”
  &&  “ (maximumIndex < heightSize) ”
  &&  “ (0 <= (width * currentHeight )) ”
  &&  “ ((width * currentHeight ) <= 999990000) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2 ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i_2 (k + 1 ) minimumIndex maximumIndex ) ”
  &&  “ (ProcessedContainerMaximumNLogN l sorted_i_2 (k + 1 ) (width * currentHeight ) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h_2 )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i_2 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2 )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2 )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
) \/
(
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index ))) (PreH24 : (distanceToMaximum = (maximumIndex - index ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  TT && emp 
|--
  “ (ProcessedContainerMaximumNLogN l sorted_i (k + 1 ) (distanceToMaximum * currentHeight ) ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i (k + 1 ) minimumIndex maximumIndex ) ”
  &&  emp
).

Definition maxAreaNLogN_entail_wit_9_9_split_goal_1 :=
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index ))) (PreH24 : (distanceToMaximum = (maximumIndex - index ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  (ProcessedContainerMaximumNLogN l sorted_i (k + 1 ) (distanceToMaximum * currentHeight ) )
.

Definition maxAreaNLogN_entail_wit_9_9_split_goal_2 :=
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index ))) (PreH24 : (distanceToMaximum = (maximumIndex - index ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  (ProcessedIndexEndpointsNLogN sorted_i (k + 1 ) minimumIndex maximumIndex )
.

Definition maxAreaNLogN_entail_wit_9_10 :=
(
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index ))) (PreH24 : (distanceToMaximum = (maximumIndex - index ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  EX (sorted_h_2: (@list Z))  (sorted_i_2: (@list Z))  (buffer_h_2: (@list Z))  (buffer_i_2: (@list Z)) ,
  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (1 <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= heightSize) ”
  &&  “ (0 <= minimumIndex) ”
  &&  “ (minimumIndex <= maximumIndex) ”
  &&  “ (maximumIndex < heightSize) ”
  &&  “ (0 <= (width * currentHeight )) ”
  &&  “ ((width * currentHeight ) <= 999990000) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2 ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i_2 (k + 1 ) minimumIndex maximumIndex ) ”
  &&  “ (ProcessedContainerMaximumNLogN l sorted_i_2 (k + 1 ) (width * currentHeight ) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h_2 )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i_2 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2 )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2 )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
) \/
(
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index ))) (PreH24 : (distanceToMaximum = (maximumIndex - index ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  TT && emp 
|--
  “ (ProcessedContainerMaximumNLogN l sorted_i (k + 1 ) (distanceToMinimum * currentHeight ) ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i (k + 1 ) minimumIndex maximumIndex ) ”
  &&  emp
).

Definition maxAreaNLogN_entail_wit_9_10_split_goal_1 :=
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index ))) (PreH24 : (distanceToMaximum = (maximumIndex - index ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  (ProcessedContainerMaximumNLogN l sorted_i (k + 1 ) (distanceToMinimum * currentHeight ) )
.

Definition maxAreaNLogN_entail_wit_9_10_split_goal_2 :=
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index ))) (PreH24 : (distanceToMaximum = (maximumIndex - index ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  (ProcessedIndexEndpointsNLogN sorted_i (k + 1 ) minimumIndex maximumIndex )
.

Definition maxAreaNLogN_entail_wit_9_11 :=
(
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index ))) (PreH24 : (distanceToMaximum = (index - maximumIndex ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  EX (sorted_h_2: (@list Z))  (sorted_i_2: (@list Z))  (buffer_h_2: (@list Z))  (buffer_i_2: (@list Z)) ,
  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (1 <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= heightSize) ”
  &&  “ (0 <= minimumIndex) ”
  &&  “ (minimumIndex <= maximumIndex) ”
  &&  “ (maximumIndex < heightSize) ”
  &&  “ (0 <= (width * currentHeight )) ”
  &&  “ ((width * currentHeight ) <= 999990000) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2 ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i_2 (k + 1 ) minimumIndex maximumIndex ) ”
  &&  “ (ProcessedContainerMaximumNLogN l sorted_i_2 (k + 1 ) (width * currentHeight ) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h_2 )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i_2 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2 )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2 )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
) \/
(
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index ))) (PreH24 : (distanceToMaximum = (index - maximumIndex ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  TT && emp 
|--
  “ (ProcessedContainerMaximumNLogN l sorted_i (k + 1 ) (distanceToMaximum * currentHeight ) ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i (k + 1 ) minimumIndex maximumIndex ) ”
  &&  emp
).

Definition maxAreaNLogN_entail_wit_9_11_split_goal_1 :=
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index ))) (PreH24 : (distanceToMaximum = (index - maximumIndex ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  (ProcessedContainerMaximumNLogN l sorted_i (k + 1 ) (distanceToMaximum * currentHeight ) )
.

Definition maxAreaNLogN_entail_wit_9_11_split_goal_2 :=
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index ))) (PreH24 : (distanceToMaximum = (index - maximumIndex ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  (ProcessedIndexEndpointsNLogN sorted_i (k + 1 ) minimumIndex maximumIndex )
.

Definition maxAreaNLogN_entail_wit_9_12 :=
(
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index ))) (PreH24 : (distanceToMaximum = (index - maximumIndex ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  EX (sorted_h_2: (@list Z))  (sorted_i_2: (@list Z))  (buffer_h_2: (@list Z))  (buffer_i_2: (@list Z)) ,
  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (1 <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= heightSize) ”
  &&  “ (0 <= minimumIndex) ”
  &&  “ (minimumIndex <= maximumIndex) ”
  &&  “ (maximumIndex < heightSize) ”
  &&  “ (0 <= (width * currentHeight )) ”
  &&  “ ((width * currentHeight ) <= 999990000) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2 ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i_2 (k + 1 ) minimumIndex maximumIndex ) ”
  &&  “ (ProcessedContainerMaximumNLogN l sorted_i_2 (k + 1 ) (width * currentHeight ) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h_2 )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i_2 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2 )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2 )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
) \/
(
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index ))) (PreH24 : (distanceToMaximum = (index - maximumIndex ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  TT && emp 
|--
  “ (ProcessedContainerMaximumNLogN l sorted_i (k + 1 ) (distanceToMinimum * currentHeight ) ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i (k + 1 ) minimumIndex maximumIndex ) ”
  &&  emp
).

Definition maxAreaNLogN_entail_wit_9_12_split_goal_1 :=
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index ))) (PreH24 : (distanceToMaximum = (index - maximumIndex ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  (ProcessedContainerMaximumNLogN l sorted_i (k + 1 ) (distanceToMinimum * currentHeight ) )
.

Definition maxAreaNLogN_entail_wit_9_12_split_goal_2 :=
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index ))) (PreH24 : (distanceToMaximum = (index - maximumIndex ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  (ProcessedIndexEndpointsNLogN sorted_i (k + 1 ) minimumIndex maximumIndex )
.

Definition maxAreaNLogN_entail_wit_9_13 :=
(
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex ))) (PreH24 : (distanceToMaximum = (maximumIndex - index ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  EX (sorted_h_2: (@list Z))  (sorted_i_2: (@list Z))  (buffer_h_2: (@list Z))  (buffer_i_2: (@list Z)) ,
  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (1 <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= heightSize) ”
  &&  “ (0 <= minimumIndex) ”
  &&  “ (minimumIndex <= maximumIndex) ”
  &&  “ (maximumIndex < heightSize) ”
  &&  “ (0 <= (width * currentHeight )) ”
  &&  “ ((width * currentHeight ) <= 999990000) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2 ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i_2 (k + 1 ) minimumIndex maximumIndex ) ”
  &&  “ (ProcessedContainerMaximumNLogN l sorted_i_2 (k + 1 ) (width * currentHeight ) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h_2 )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i_2 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2 )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2 )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
) \/
(
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex ))) (PreH24 : (distanceToMaximum = (maximumIndex - index ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  TT && emp 
|--
  “ (ProcessedContainerMaximumNLogN l sorted_i (k + 1 ) (distanceToMaximum * currentHeight ) ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i (k + 1 ) minimumIndex maximumIndex ) ”
  &&  emp
).

Definition maxAreaNLogN_entail_wit_9_13_split_goal_1 :=
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex ))) (PreH24 : (distanceToMaximum = (maximumIndex - index ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  (ProcessedContainerMaximumNLogN l sorted_i (k + 1 ) (distanceToMaximum * currentHeight ) )
.

Definition maxAreaNLogN_entail_wit_9_13_split_goal_2 :=
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex ))) (PreH24 : (distanceToMaximum = (maximumIndex - index ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  (ProcessedIndexEndpointsNLogN sorted_i (k + 1 ) minimumIndex maximumIndex )
.

Definition maxAreaNLogN_entail_wit_9_14 :=
(
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex ))) (PreH24 : (distanceToMaximum = (maximumIndex - index ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  EX (sorted_h_2: (@list Z))  (sorted_i_2: (@list Z))  (buffer_h_2: (@list Z))  (buffer_i_2: (@list Z)) ,
  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (1 <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= heightSize) ”
  &&  “ (0 <= minimumIndex) ”
  &&  “ (minimumIndex <= maximumIndex) ”
  &&  “ (maximumIndex < heightSize) ”
  &&  “ (0 <= (width * currentHeight )) ”
  &&  “ ((width * currentHeight ) <= 999990000) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2 ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i_2 (k + 1 ) minimumIndex maximumIndex ) ”
  &&  “ (ProcessedContainerMaximumNLogN l sorted_i_2 (k + 1 ) (width * currentHeight ) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h_2 )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i_2 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2 )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2 )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
) \/
(
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex ))) (PreH24 : (distanceToMaximum = (maximumIndex - index ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  TT && emp 
|--
  “ (ProcessedContainerMaximumNLogN l sorted_i (k + 1 ) (distanceToMinimum * currentHeight ) ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i (k + 1 ) minimumIndex maximumIndex ) ”
  &&  emp
).

Definition maxAreaNLogN_entail_wit_9_14_split_goal_1 :=
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex ))) (PreH24 : (distanceToMaximum = (maximumIndex - index ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  (ProcessedContainerMaximumNLogN l sorted_i (k + 1 ) (distanceToMinimum * currentHeight ) )
.

Definition maxAreaNLogN_entail_wit_9_14_split_goal_2 :=
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex ))) (PreH24 : (distanceToMaximum = (maximumIndex - index ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  (ProcessedIndexEndpointsNLogN sorted_i (k + 1 ) minimumIndex maximumIndex )
.

Definition maxAreaNLogN_entail_wit_9_15 :=
(
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex ))) (PreH24 : (distanceToMaximum = (index - maximumIndex ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  EX (sorted_h_2: (@list Z))  (sorted_i_2: (@list Z))  (buffer_h_2: (@list Z))  (buffer_i_2: (@list Z)) ,
  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (1 <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= heightSize) ”
  &&  “ (0 <= minimumIndex) ”
  &&  “ (minimumIndex <= maximumIndex) ”
  &&  “ (maximumIndex < heightSize) ”
  &&  “ (0 <= (width * currentHeight )) ”
  &&  “ ((width * currentHeight ) <= 999990000) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2 ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i_2 (k + 1 ) minimumIndex maximumIndex ) ”
  &&  “ (ProcessedContainerMaximumNLogN l sorted_i_2 (k + 1 ) (width * currentHeight ) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h_2 )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i_2 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2 )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2 )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
) \/
(
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex ))) (PreH24 : (distanceToMaximum = (index - maximumIndex ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  TT && emp 
|--
  “ (ProcessedContainerMaximumNLogN l sorted_i (k + 1 ) (distanceToMaximum * currentHeight ) ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i (k + 1 ) minimumIndex maximumIndex ) ”
  &&  emp
).

Definition maxAreaNLogN_entail_wit_9_15_split_goal_1 :=
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex ))) (PreH24 : (distanceToMaximum = (index - maximumIndex ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  (ProcessedContainerMaximumNLogN l sorted_i (k + 1 ) (distanceToMaximum * currentHeight ) )
.

Definition maxAreaNLogN_entail_wit_9_15_split_goal_2 :=
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex ))) (PreH24 : (distanceToMaximum = (index - maximumIndex ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  (ProcessedIndexEndpointsNLogN sorted_i (k + 1 ) minimumIndex maximumIndex )
.

Definition maxAreaNLogN_entail_wit_9_16 :=
(
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex ))) (PreH24 : (distanceToMaximum = (index - maximumIndex ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  EX (sorted_h_2: (@list Z))  (sorted_i_2: (@list Z))  (buffer_h_2: (@list Z))  (buffer_i_2: (@list Z)) ,
  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (1 <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= heightSize) ”
  &&  “ (0 <= minimumIndex) ”
  &&  “ (minimumIndex <= maximumIndex) ”
  &&  “ (maximumIndex < heightSize) ”
  &&  “ (0 <= (width * currentHeight )) ”
  &&  “ ((width * currentHeight ) <= 999990000) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2 ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i_2 (k + 1 ) minimumIndex maximumIndex ) ”
  &&  “ (ProcessedContainerMaximumNLogN l sorted_i_2 (k + 1 ) (width * currentHeight ) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h_2 )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i_2 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2 )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2 )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
) \/
(
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex ))) (PreH24 : (distanceToMaximum = (index - maximumIndex ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  TT && emp 
|--
  “ (ProcessedContainerMaximumNLogN l sorted_i (k + 1 ) (distanceToMinimum * currentHeight ) ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i (k + 1 ) minimumIndex maximumIndex ) ”
  &&  emp
).

Definition maxAreaNLogN_entail_wit_9_16_split_goal_1 :=
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex ))) (PreH24 : (distanceToMaximum = (index - maximumIndex ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  (ProcessedContainerMaximumNLogN l sorted_i (k + 1 ) (distanceToMinimum * currentHeight ) )
.

Definition maxAreaNLogN_entail_wit_9_16_split_goal_2 :=
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex ))) (PreH24 : (distanceToMaximum = (index - maximumIndex ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  (ProcessedIndexEndpointsNLogN sorted_i (k + 1 ) minimumIndex maximumIndex )
.

Definition maxAreaNLogN_entail_wit_9_17 :=
(
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index ))) (PreH24 : (distanceToMaximum = (maximumIndex - index ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  EX (sorted_h_2: (@list Z))  (sorted_i_2: (@list Z))  (buffer_h_2: (@list Z))  (buffer_i_2: (@list Z)) ,
  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (1 <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= heightSize) ”
  &&  “ (0 <= minimumIndex) ”
  &&  “ (minimumIndex <= maximumIndex) ”
  &&  “ (maximumIndex < heightSize) ”
  &&  “ (0 <= maximumArea) ”
  &&  “ (maximumArea <= 999990000) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2 ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i_2 (k + 1 ) minimumIndex maximumIndex ) ”
  &&  “ (ProcessedContainerMaximumNLogN l sorted_i_2 (k + 1 ) maximumArea ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h_2 )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i_2 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2 )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2 )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
) \/
(
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index ))) (PreH24 : (distanceToMaximum = (maximumIndex - index ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  TT && emp 
|--
  “ (ProcessedContainerMaximumNLogN l sorted_i (k + 1 ) maximumArea ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i (k + 1 ) minimumIndex maximumIndex ) ”
  &&  emp
).

Definition maxAreaNLogN_entail_wit_9_17_split_goal_1 :=
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index ))) (PreH24 : (distanceToMaximum = (maximumIndex - index ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  (ProcessedContainerMaximumNLogN l sorted_i (k + 1 ) maximumArea )
.

Definition maxAreaNLogN_entail_wit_9_17_split_goal_2 :=
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index ))) (PreH24 : (distanceToMaximum = (maximumIndex - index ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  (ProcessedIndexEndpointsNLogN sorted_i (k + 1 ) minimumIndex maximumIndex )
.

Definition maxAreaNLogN_entail_wit_9_18 :=
(
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index ))) (PreH24 : (distanceToMaximum = (maximumIndex - index ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  EX (sorted_h_2: (@list Z))  (sorted_i_2: (@list Z))  (buffer_h_2: (@list Z))  (buffer_i_2: (@list Z)) ,
  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (1 <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= heightSize) ”
  &&  “ (0 <= minimumIndex) ”
  &&  “ (minimumIndex <= maximumIndex) ”
  &&  “ (maximumIndex < heightSize) ”
  &&  “ (0 <= maximumArea) ”
  &&  “ (maximumArea <= 999990000) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2 ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i_2 (k + 1 ) minimumIndex maximumIndex ) ”
  &&  “ (ProcessedContainerMaximumNLogN l sorted_i_2 (k + 1 ) maximumArea ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h_2 )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i_2 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2 )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2 )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
) \/
(
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index ))) (PreH24 : (distanceToMaximum = (maximumIndex - index ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  TT && emp 
|--
  “ (ProcessedContainerMaximumNLogN l sorted_i (k + 1 ) maximumArea ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i (k + 1 ) minimumIndex maximumIndex ) ”
  &&  emp
).

Definition maxAreaNLogN_entail_wit_9_18_split_goal_1 :=
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index ))) (PreH24 : (distanceToMaximum = (maximumIndex - index ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  (ProcessedContainerMaximumNLogN l sorted_i (k + 1 ) maximumArea )
.

Definition maxAreaNLogN_entail_wit_9_18_split_goal_2 :=
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index ))) (PreH24 : (distanceToMaximum = (maximumIndex - index ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  (ProcessedIndexEndpointsNLogN sorted_i (k + 1 ) minimumIndex maximumIndex )
.

Definition maxAreaNLogN_entail_wit_9_19 :=
(
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index ))) (PreH24 : (distanceToMaximum = (index - maximumIndex ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  EX (sorted_h_2: (@list Z))  (sorted_i_2: (@list Z))  (buffer_h_2: (@list Z))  (buffer_i_2: (@list Z)) ,
  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (1 <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= heightSize) ”
  &&  “ (0 <= minimumIndex) ”
  &&  “ (minimumIndex <= maximumIndex) ”
  &&  “ (maximumIndex < heightSize) ”
  &&  “ (0 <= maximumArea) ”
  &&  “ (maximumArea <= 999990000) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2 ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i_2 (k + 1 ) minimumIndex maximumIndex ) ”
  &&  “ (ProcessedContainerMaximumNLogN l sorted_i_2 (k + 1 ) maximumArea ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h_2 )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i_2 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2 )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2 )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
) \/
(
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index ))) (PreH24 : (distanceToMaximum = (index - maximumIndex ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  TT && emp 
|--
  “ (ProcessedContainerMaximumNLogN l sorted_i (k + 1 ) maximumArea ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i (k + 1 ) minimumIndex maximumIndex ) ”
  &&  emp
).

Definition maxAreaNLogN_entail_wit_9_19_split_goal_1 :=
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index ))) (PreH24 : (distanceToMaximum = (index - maximumIndex ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  (ProcessedContainerMaximumNLogN l sorted_i (k + 1 ) maximumArea )
.

Definition maxAreaNLogN_entail_wit_9_19_split_goal_2 :=
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index ))) (PreH24 : (distanceToMaximum = (index - maximumIndex ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  (ProcessedIndexEndpointsNLogN sorted_i (k + 1 ) minimumIndex maximumIndex )
.

Definition maxAreaNLogN_entail_wit_9_20 :=
(
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index ))) (PreH24 : (distanceToMaximum = (index - maximumIndex ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  EX (sorted_h_2: (@list Z))  (sorted_i_2: (@list Z))  (buffer_h_2: (@list Z))  (buffer_i_2: (@list Z)) ,
  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (1 <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= heightSize) ”
  &&  “ (0 <= minimumIndex) ”
  &&  “ (minimumIndex <= maximumIndex) ”
  &&  “ (maximumIndex < heightSize) ”
  &&  “ (0 <= maximumArea) ”
  &&  “ (maximumArea <= 999990000) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2 ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i_2 (k + 1 ) minimumIndex maximumIndex ) ”
  &&  “ (ProcessedContainerMaximumNLogN l sorted_i_2 (k + 1 ) maximumArea ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h_2 )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i_2 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2 )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2 )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
) \/
(
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index ))) (PreH24 : (distanceToMaximum = (index - maximumIndex ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  TT && emp 
|--
  “ (ProcessedContainerMaximumNLogN l sorted_i (k + 1 ) maximumArea ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i (k + 1 ) minimumIndex maximumIndex ) ”
  &&  emp
).

Definition maxAreaNLogN_entail_wit_9_20_split_goal_1 :=
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index ))) (PreH24 : (distanceToMaximum = (index - maximumIndex ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  (ProcessedContainerMaximumNLogN l sorted_i (k + 1 ) maximumArea )
.

Definition maxAreaNLogN_entail_wit_9_20_split_goal_2 :=
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index ))) (PreH24 : (distanceToMaximum = (index - maximumIndex ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  (ProcessedIndexEndpointsNLogN sorted_i (k + 1 ) minimumIndex maximumIndex )
.

Definition maxAreaNLogN_entail_wit_9_21 :=
(
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex ))) (PreH24 : (distanceToMaximum = (maximumIndex - index ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  EX (sorted_h_2: (@list Z))  (sorted_i_2: (@list Z))  (buffer_h_2: (@list Z))  (buffer_i_2: (@list Z)) ,
  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (1 <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= heightSize) ”
  &&  “ (0 <= minimumIndex) ”
  &&  “ (minimumIndex <= maximumIndex) ”
  &&  “ (maximumIndex < heightSize) ”
  &&  “ (0 <= maximumArea) ”
  &&  “ (maximumArea <= 999990000) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2 ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i_2 (k + 1 ) minimumIndex maximumIndex ) ”
  &&  “ (ProcessedContainerMaximumNLogN l sorted_i_2 (k + 1 ) maximumArea ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h_2 )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i_2 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2 )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2 )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
) \/
(
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex ))) (PreH24 : (distanceToMaximum = (maximumIndex - index ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  TT && emp 
|--
  “ (ProcessedContainerMaximumNLogN l sorted_i (k + 1 ) maximumArea ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i (k + 1 ) minimumIndex maximumIndex ) ”
  &&  emp
).

Definition maxAreaNLogN_entail_wit_9_21_split_goal_1 :=
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex ))) (PreH24 : (distanceToMaximum = (maximumIndex - index ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  (ProcessedContainerMaximumNLogN l sorted_i (k + 1 ) maximumArea )
.

Definition maxAreaNLogN_entail_wit_9_21_split_goal_2 :=
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex ))) (PreH24 : (distanceToMaximum = (maximumIndex - index ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  (ProcessedIndexEndpointsNLogN sorted_i (k + 1 ) minimumIndex maximumIndex )
.

Definition maxAreaNLogN_entail_wit_9_22 :=
(
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex ))) (PreH24 : (distanceToMaximum = (maximumIndex - index ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  EX (sorted_h_2: (@list Z))  (sorted_i_2: (@list Z))  (buffer_h_2: (@list Z))  (buffer_i_2: (@list Z)) ,
  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (1 <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= heightSize) ”
  &&  “ (0 <= minimumIndex) ”
  &&  “ (minimumIndex <= maximumIndex) ”
  &&  “ (maximumIndex < heightSize) ”
  &&  “ (0 <= maximumArea) ”
  &&  “ (maximumArea <= 999990000) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2 ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i_2 (k + 1 ) minimumIndex maximumIndex ) ”
  &&  “ (ProcessedContainerMaximumNLogN l sorted_i_2 (k + 1 ) maximumArea ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h_2 )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i_2 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2 )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2 )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
) \/
(
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex ))) (PreH24 : (distanceToMaximum = (maximumIndex - index ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  TT && emp 
|--
  “ (ProcessedContainerMaximumNLogN l sorted_i (k + 1 ) maximumArea ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i (k + 1 ) minimumIndex maximumIndex ) ”
  &&  emp
).

Definition maxAreaNLogN_entail_wit_9_22_split_goal_1 :=
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex ))) (PreH24 : (distanceToMaximum = (maximumIndex - index ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  (ProcessedContainerMaximumNLogN l sorted_i (k + 1 ) maximumArea )
.

Definition maxAreaNLogN_entail_wit_9_22_split_goal_2 :=
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex ))) (PreH24 : (distanceToMaximum = (maximumIndex - index ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  (ProcessedIndexEndpointsNLogN sorted_i (k + 1 ) minimumIndex maximumIndex )
.

Definition maxAreaNLogN_entail_wit_9_23 :=
(
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex ))) (PreH24 : (distanceToMaximum = (index - maximumIndex ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  EX (sorted_h_2: (@list Z))  (sorted_i_2: (@list Z))  (buffer_h_2: (@list Z))  (buffer_i_2: (@list Z)) ,
  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (1 <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= heightSize) ”
  &&  “ (0 <= minimumIndex) ”
  &&  “ (minimumIndex <= maximumIndex) ”
  &&  “ (maximumIndex < heightSize) ”
  &&  “ (0 <= maximumArea) ”
  &&  “ (maximumArea <= 999990000) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2 ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i_2 (k + 1 ) minimumIndex maximumIndex ) ”
  &&  “ (ProcessedContainerMaximumNLogN l sorted_i_2 (k + 1 ) maximumArea ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h_2 )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i_2 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2 )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2 )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
) \/
(
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex ))) (PreH24 : (distanceToMaximum = (index - maximumIndex ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  TT && emp 
|--
  “ (ProcessedContainerMaximumNLogN l sorted_i (k + 1 ) maximumArea ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i (k + 1 ) minimumIndex maximumIndex ) ”
  &&  emp
).

Definition maxAreaNLogN_entail_wit_9_23_split_goal_1 :=
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex ))) (PreH24 : (distanceToMaximum = (index - maximumIndex ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  (ProcessedContainerMaximumNLogN l sorted_i (k + 1 ) maximumArea )
.

Definition maxAreaNLogN_entail_wit_9_23_split_goal_2 :=
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex ))) (PreH24 : (distanceToMaximum = (index - maximumIndex ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  (ProcessedIndexEndpointsNLogN sorted_i (k + 1 ) minimumIndex maximumIndex )
.

Definition maxAreaNLogN_entail_wit_9_24 :=
(
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex ))) (PreH24 : (distanceToMaximum = (index - maximumIndex ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  EX (sorted_h_2: (@list Z))  (sorted_i_2: (@list Z))  (buffer_h_2: (@list Z))  (buffer_i_2: (@list Z)) ,
  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (1 <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= heightSize) ”
  &&  “ (0 <= minimumIndex) ”
  &&  “ (minimumIndex <= maximumIndex) ”
  &&  “ (maximumIndex < heightSize) ”
  &&  “ (0 <= maximumArea) ”
  &&  “ (maximumArea <= 999990000) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2 ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i_2 (k + 1 ) minimumIndex maximumIndex ) ”
  &&  “ (ProcessedContainerMaximumNLogN l sorted_i_2 (k + 1 ) maximumArea ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h_2 )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i_2 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2 )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2 )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
) \/
(
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex ))) (PreH24 : (distanceToMaximum = (index - maximumIndex ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  TT && emp 
|--
  “ (ProcessedContainerMaximumNLogN l sorted_i (k + 1 ) maximumArea ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i (k + 1 ) minimumIndex maximumIndex ) ”
  &&  emp
).

Definition maxAreaNLogN_entail_wit_9_24_split_goal_1 :=
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex ))) (PreH24 : (distanceToMaximum = (index - maximumIndex ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  (ProcessedContainerMaximumNLogN l sorted_i (k + 1 ) maximumArea )
.

Definition maxAreaNLogN_entail_wit_9_24_split_goal_2 :=
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (k: Z) (index: Z) (currentHeight: Z) (minimumIndex: Z) (maximumIndex: Z) (distanceToMinimum: Z) (distanceToMaximum: Z) (width: Z) (maximumArea: Z)  (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight ) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i 0))) (PreH10 : (currentHeight = (Znth k sorted_h 0))) (PreH11 : (currentHeight = (Znth index l 0))) (PreH12 : (0 <= index)) (PreH13 : (index < heightSize)) (PreH14 : (0 <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : (0 <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : (0 <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : (0 <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex ))) (PreH24 : (distanceToMaximum = (index - maximumIndex ))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : (0 <= width)) (PreH29 : (width <= 99999)) (PreH30 : (0 <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH35 : ((@Forall Z) (Z.le (0)) l )) (PreH36 : ((@Forall Z) (Z.ge (10000)) l )),
  (ProcessedIndexEndpointsNLogN sorted_i (k + 1 ) minimumIndex maximumIndex )
.

Definition maxAreaNLogN_entail_wit_10 :=
(
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (minimumIndex: Z) (maximumIndex: Z) (maximumArea: Z)  (PreH1 : (k >= heightSize)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = heightSize)) (PreH5 : (1 <= k)) (PreH6 : (k <= heightSize)) (PreH7 : (0 <= minimumIndex)) (PreH8 : (minimumIndex <= maximumIndex)) (PreH9 : (maximumIndex < heightSize)) (PreH10 : (0 <= maximumArea)) (PreH11 : (maximumArea <= 999990000)) (PreH12 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH13 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH14 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH15 : ((@Forall Z) (Z.le (0)) l )) (PreH16 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "minimumIndex" ) )) # Int  |-> minimumIndex)
  **  ((( &( "maximumIndex" ) )) # Int  |-> maximumIndex)
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ (MaximumContainerArea l maximumArea ) ”
  &&  (IntArray.full height heightSize l )
  **  (IntArray.undef_full ( &( "workHeight" ) ) 100000 )
  **  (IntArray.undef_full ( &( "workIndex" ) ) 100000 )
  **  (IntArray.undef_full ( &( "bufferHeight" ) ) 100000 )
  **  (IntArray.undef_full ( &( "bufferIndex" ) ) 100000 )
  **  ((( &( "minimumIndex" ) )) # Int  |->_)
  **  ((( &( "maximumIndex" ) )) # Int  |->_)
) \/
(
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (minimumIndex: Z) (maximumIndex: Z) (maximumArea: Z)  (PreH1 : (k >= heightSize)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = heightSize)) (PreH5 : (1 <= k)) (PreH6 : (k <= heightSize)) (PreH7 : (0 <= minimumIndex)) (PreH8 : (minimumIndex <= maximumIndex)) (PreH9 : (maximumIndex < heightSize)) (PreH10 : (0 <= maximumArea)) (PreH11 : (maximumArea <= 999990000)) (PreH12 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH13 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH14 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH15 : ((@Forall Z) (Z.le (0)) l )) (PreH16 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ (MaximumContainerArea l maximumArea ) ”
  &&  (IntArray.undef_full ( &( "workHeight" ) ) 100000 )
  **  (IntArray.undef_full ( &( "workIndex" ) ) 100000 )
  **  (IntArray.undef_full ( &( "bufferHeight" ) ) 100000 )
  **  (IntArray.undef_full ( &( "bufferIndex" ) ) 100000 )
).

Definition maxAreaNLogN_entail_wit_10_split_goal_1 :=
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (minimumIndex: Z) (maximumIndex: Z) (maximumArea: Z)  (PreH1 : (k >= heightSize)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = heightSize)) (PreH5 : (1 <= k)) (PreH6 : (k <= heightSize)) (PreH7 : (0 <= minimumIndex)) (PreH8 : (minimumIndex <= maximumIndex)) (PreH9 : (maximumIndex < heightSize)) (PreH10 : (0 <= maximumArea)) (PreH11 : (maximumArea <= 999990000)) (PreH12 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH13 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH14 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH15 : ((@Forall Z) (Z.le (0)) l )) (PreH16 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ (MaximumContainerArea l maximumArea ) ”
.

Definition maxAreaNLogN_entail_wit_10_split_goal_spatial :=
forall (l: (@list Z)) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (minimumIndex: Z) (maximumIndex: Z) (maximumArea: Z)  (PreH1 : (k >= heightSize)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = heightSize)) (PreH5 : (1 <= k)) (PreH6 : (k <= heightSize)) (PreH7 : (0 <= minimumIndex)) (PreH8 : (minimumIndex <= maximumIndex)) (PreH9 : (maximumIndex < heightSize)) (PreH10 : (0 <= maximumArea)) (PreH11 : (maximumArea <= 999990000)) (PreH12 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH13 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH14 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH15 : ((@Forall Z) (Z.le (0)) l )) (PreH16 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  (IntArray.undef_full ( &( "workHeight" ) ) 100000 )
  **  (IntArray.undef_full ( &( "workIndex" ) ) 100000 )
  **  (IntArray.undef_full ( &( "bufferHeight" ) ) 100000 )
  **  (IntArray.undef_full ( &( "bufferIndex" ) ) 100000 )
.

Definition maxAreaNLogN_return_wit_1 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (maximumArea: Z)  (PreH1 : (MaximumContainerArea l maximumArea )),
  (IntArray.full height heightSize l )
|--
  “ (MaximumContainerArea l maximumArea ) ”
  &&  (IntArray.full height heightSize l )
.

Definition maxAreaNLogN_partial_solve_wit_1 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (work_h: (@list Z)) (work_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z)  (PreH1 : (k < heightSize)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = heightSize)) (PreH5 : (0 <= k)) (PreH6 : (k <= heightSize)) (PreH7 : (((@Zlength Z) (work_h)) = k)) (PreH8 : (((@Zlength Z) (work_i)) = k)) (PreH9 : (((@Zlength Z) (buffer_h)) = k)) (PreH10 : (((@Zlength Z) (buffer_i)) = k)) (PreH11 : (WorkspacePrefixNLogN l work_h work_i k )) (PreH12 : (WorkspacePrefixNLogN l buffer_h buffer_i k )) (PreH13 : ((@Forall Z) (Z.le (0)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) k work_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) k heightSize )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) k work_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) k heightSize )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) k buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) k heightSize )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) k buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) k heightSize )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ (k < heightSize) ”
  &&  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= heightSize) ”
  &&  “ (((@Zlength Z) (work_h)) = k) ”
  &&  “ (((@Zlength Z) (work_i)) = k) ”
  &&  “ (((@Zlength Z) (buffer_h)) = k) ”
  &&  “ (((@Zlength Z) (buffer_i)) = k) ”
  &&  “ (WorkspacePrefixNLogN l work_h work_i k ) ”
  &&  “ (WorkspacePrefixNLogN l buffer_h buffer_i k ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (((height + (k * sizeof(INT)))) # Int  |-> (Znth k l 0))
  **  (IntArray.missing_i height k 0 heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) k work_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) k heightSize )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) k work_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) k heightSize )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) k buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) k heightSize )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) k buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) k heightSize )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
.

Definition maxAreaNLogN_partial_solve_wit_2 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (work_h: (@list Z)) (work_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z)  (PreH1 : (k < heightSize)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = heightSize)) (PreH5 : (0 <= k)) (PreH6 : (k <= heightSize)) (PreH7 : (((@Zlength Z) (work_h)) = k)) (PreH8 : (((@Zlength Z) (work_i)) = k)) (PreH9 : (((@Zlength Z) (buffer_h)) = k)) (PreH10 : (((@Zlength Z) (buffer_i)) = k)) (PreH11 : (WorkspacePrefixNLogN l work_h work_i k )) (PreH12 : (WorkspacePrefixNLogN l buffer_h buffer_i k )) (PreH13 : ((@Forall Z) (Z.le (0)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) k work_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) k heightSize )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) k work_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) k heightSize )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) k buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) k heightSize )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) k buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) k heightSize )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ (k < heightSize) ”
  &&  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= heightSize) ”
  &&  “ (((@Zlength Z) (work_h)) = k) ”
  &&  “ (((@Zlength Z) (work_i)) = k) ”
  &&  “ (((@Zlength Z) (buffer_h)) = k) ”
  &&  “ (((@Zlength Z) (buffer_i)) = k) ”
  &&  “ (WorkspacePrefixNLogN l work_h work_i k ) ”
  &&  “ (WorkspacePrefixNLogN l buffer_h buffer_i k ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (((( &( "workHeight" ) ) + (k * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ( &( "workHeight" ) ) (k + 1 ) heightSize )
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) k work_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) k work_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) k heightSize )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) k buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) k heightSize )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) k buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) k heightSize )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
.

Definition maxAreaNLogN_partial_solve_wit_3 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (work_h: (@list Z)) (work_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z)  (PreH1 : (k < heightSize)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = heightSize)) (PreH5 : (0 <= k)) (PreH6 : (k <= heightSize)) (PreH7 : (((@Zlength Z) (work_h)) = k)) (PreH8 : (((@Zlength Z) (work_i)) = k)) (PreH9 : (((@Zlength Z) (buffer_h)) = k)) (PreH10 : (((@Zlength Z) (buffer_i)) = k)) (PreH11 : (WorkspacePrefixNLogN l work_h work_i k )) (PreH12 : (WorkspacePrefixNLogN l buffer_h buffer_i k )) (PreH13 : ((@Forall Z) (Z.le (0)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full ( &( "workHeight" ) ) (k + 1 ) ((@app Z) (work_h) (((@cons Z) ((Znth k l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) (k + 1 ) heightSize )
  **  (IntArray.full height heightSize l )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) k work_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) k heightSize )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) k buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) k heightSize )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) k buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) k heightSize )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ (k < heightSize) ”
  &&  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= heightSize) ”
  &&  “ (((@Zlength Z) (work_h)) = k) ”
  &&  “ (((@Zlength Z) (work_i)) = k) ”
  &&  “ (((@Zlength Z) (buffer_h)) = k) ”
  &&  “ (((@Zlength Z) (buffer_i)) = k) ”
  &&  “ (WorkspacePrefixNLogN l work_h work_i k ) ”
  &&  “ (WorkspacePrefixNLogN l buffer_h buffer_i k ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (((( &( "workIndex" ) ) + (k * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ( &( "workIndex" ) ) (k + 1 ) heightSize )
  **  (IntArray.full ( &( "workHeight" ) ) (k + 1 ) ((@app Z) (work_h) (((@cons Z) ((Znth k l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) (k + 1 ) heightSize )
  **  (IntArray.full height heightSize l )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) k work_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) k buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) k heightSize )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) k buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) k heightSize )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
.

Definition maxAreaNLogN_partial_solve_wit_4 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (work_h: (@list Z)) (work_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z)  (PreH1 : (k < heightSize)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = heightSize)) (PreH5 : (0 <= k)) (PreH6 : (k <= heightSize)) (PreH7 : (((@Zlength Z) (work_h)) = k)) (PreH8 : (((@Zlength Z) (work_i)) = k)) (PreH9 : (((@Zlength Z) (buffer_h)) = k)) (PreH10 : (((@Zlength Z) (buffer_i)) = k)) (PreH11 : (WorkspacePrefixNLogN l work_h work_i k )) (PreH12 : (WorkspacePrefixNLogN l buffer_h buffer_i k )) (PreH13 : ((@Forall Z) (Z.le (0)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full ( &( "workIndex" ) ) (k + 1 ) ((@app Z) (work_i) (((@cons Z) (k) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) (k + 1 ) heightSize )
  **  (IntArray.full ( &( "workHeight" ) ) (k + 1 ) ((@app Z) (work_h) (((@cons Z) ((Znth k l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) (k + 1 ) heightSize )
  **  (IntArray.full height heightSize l )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) k buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) k heightSize )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) k buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) k heightSize )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ (k < heightSize) ”
  &&  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= heightSize) ”
  &&  “ (((@Zlength Z) (work_h)) = k) ”
  &&  “ (((@Zlength Z) (work_i)) = k) ”
  &&  “ (((@Zlength Z) (buffer_h)) = k) ”
  &&  “ (((@Zlength Z) (buffer_i)) = k) ”
  &&  “ (WorkspacePrefixNLogN l work_h work_i k ) ”
  &&  “ (WorkspacePrefixNLogN l buffer_h buffer_i k ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (((( &( "bufferHeight" ) ) + (k * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) (k + 1 ) heightSize )
  **  (IntArray.full ( &( "workIndex" ) ) (k + 1 ) ((@app Z) (work_i) (((@cons Z) (k) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) (k + 1 ) heightSize )
  **  (IntArray.full ( &( "workHeight" ) ) (k + 1 ) ((@app Z) (work_h) (((@cons Z) ((Znth k l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) (k + 1 ) heightSize )
  **  (IntArray.full height heightSize l )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) k buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) k buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) k heightSize )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
.

Definition maxAreaNLogN_partial_solve_wit_5 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (work_h: (@list Z)) (work_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z)  (PreH1 : (k < heightSize)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = heightSize)) (PreH5 : (0 <= k)) (PreH6 : (k <= heightSize)) (PreH7 : (((@Zlength Z) (work_h)) = k)) (PreH8 : (((@Zlength Z) (work_i)) = k)) (PreH9 : (((@Zlength Z) (buffer_h)) = k)) (PreH10 : (((@Zlength Z) (buffer_i)) = k)) (PreH11 : (WorkspacePrefixNLogN l work_h work_i k )) (PreH12 : (WorkspacePrefixNLogN l buffer_h buffer_i k )) (PreH13 : ((@Forall Z) (Z.le (0)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full ( &( "bufferHeight" ) ) (k + 1 ) ((@app Z) (buffer_h) (((@cons Z) ((Znth k l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) (k + 1 ) heightSize )
  **  (IntArray.full ( &( "workIndex" ) ) (k + 1 ) ((@app Z) (work_i) (((@cons Z) (k) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) (k + 1 ) heightSize )
  **  (IntArray.full ( &( "workHeight" ) ) (k + 1 ) ((@app Z) (work_h) (((@cons Z) ((Znth k l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) (k + 1 ) heightSize )
  **  (IntArray.full height heightSize l )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) k buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) k heightSize )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ (k < heightSize) ”
  &&  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= heightSize) ”
  &&  “ (((@Zlength Z) (work_h)) = k) ”
  &&  “ (((@Zlength Z) (work_i)) = k) ”
  &&  “ (((@Zlength Z) (buffer_h)) = k) ”
  &&  “ (((@Zlength Z) (buffer_i)) = k) ”
  &&  “ (WorkspacePrefixNLogN l work_h work_i k ) ”
  &&  “ (WorkspacePrefixNLogN l buffer_h buffer_i k ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (((( &( "bufferIndex" ) ) + (k * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) (k + 1 ) heightSize )
  **  (IntArray.full ( &( "bufferHeight" ) ) (k + 1 ) ((@app Z) (buffer_h) (((@cons Z) ((Znth k l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) (k + 1 ) heightSize )
  **  (IntArray.full ( &( "workIndex" ) ) (k + 1 ) ((@app Z) (work_i) (((@cons Z) (k) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) (k + 1 ) heightSize )
  **  (IntArray.full ( &( "workHeight" ) ) (k + 1 ) ((@app Z) (work_h) (((@cons Z) ((Znth k l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) (k + 1 ) heightSize )
  **  (IntArray.full height heightSize l )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) k buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
.

Definition maxAreaNLogN_partial_solve_wit_6 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (work0_h: (@list Z)) (work0_i: (@list Z)) (buffer0_h: (@list Z)) (buffer0_i: (@list Z))  (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Z) (l)) = heightSize)) (PreH4 : (((@Zlength Z) (work0_h)) = heightSize)) (PreH5 : (((@Zlength Z) (work0_i)) = heightSize)) (PreH6 : (((@Zlength Z) (buffer0_h)) = heightSize)) (PreH7 : (((@Zlength Z) (buffer0_i)) = heightSize)) (PreH8 : (WorkspacePrefixNLogN l work0_h work0_i heightSize )) (PreH9 : (WorkspacePrefixNLogN l buffer0_h buffer0_i heightSize )) (PreH10 : ((@Forall Z) (Z.le (0)) l )) (PreH11 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full height heightSize l )
  **  (IntArray.full (( &( "workHeight" ) ) + (0 * sizeof(INT))) heightSize work0_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full (( &( "workIndex" ) ) + (0 * sizeof(INT))) heightSize work0_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full (( &( "bufferHeight" ) ) + (0 * sizeof(INT))) heightSize buffer0_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full (( &( "bufferIndex" ) ) + (0 * sizeof(INT))) heightSize buffer0_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ (((@Zlength Z) (work0_h)) = heightSize) ”
  &&  “ (((@Zlength Z) (work0_i)) = heightSize) ”
  &&  “ (((@Zlength Z) (buffer0_h)) = heightSize) ”
  &&  “ (((@Zlength Z) (buffer0_i)) = heightSize) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= heightSize) ”
  &&  “ (heightSize <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (((@Zlength Z) (work0_h)) = heightSize) ”
  &&  “ (((@Zlength Z) (work0_i)) = heightSize) ”
  &&  “ (((@Zlength Z) (buffer0_h)) = heightSize) ”
  &&  “ (((@Zlength Z) (buffer0_i)) = heightSize) ”
  &&  “ (WorkspacePrefixNLogN l work0_h work0_i heightSize ) ”
  &&  “ (WorkspacePrefixNLogN l buffer0_h buffer0_i heightSize ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full (( &( "workHeight" ) ) + (0 * sizeof(INT))) heightSize work0_h )
  **  (IntArray.full (( &( "workIndex" ) ) + (0 * sizeof(INT))) heightSize work0_i )
  **  (IntArray.full (( &( "bufferHeight" ) ) + (0 * sizeof(INT))) heightSize buffer0_h )
  **  (IntArray.full (( &( "bufferIndex" ) ) + (0 * sizeof(INT))) heightSize buffer0_i )
  **  (IntArray.full height heightSize l )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
.

Definition maxAreaNLogN_partial_solve_wit_7 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z))  (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Z) (l)) = heightSize)) (PreH4 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH5 : ((@Forall Z) (Z.le (0)) l )) (PreH6 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (((( &( "workIndex" ) ) + (0 * sizeof(INT)))) # Int  |-> (Znth 0 sorted_i 0))
  **  (IntArray.missing_i ( &( "workIndex" ) ) 0 0 heightSize sorted_i )
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
.

Definition maxAreaNLogN_partial_solve_wit_8 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z))  (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Z) (l)) = heightSize)) (PreH4 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH5 : ((@Forall Z) (Z.le (0)) l )) (PreH6 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (((( &( "workIndex" ) ) + (0 * sizeof(INT)))) # Int  |-> (Znth 0 sorted_i 0))
  **  (IntArray.missing_i ( &( "workIndex" ) ) 0 0 heightSize sorted_i )
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
.

Definition maxAreaNLogN_partial_solve_wit_9 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (minimumIndex: Z) (maximumIndex: Z) (maximumArea: Z)  (PreH1 : (k < heightSize)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = heightSize)) (PreH5 : (1 <= k)) (PreH6 : (k <= heightSize)) (PreH7 : (0 <= minimumIndex)) (PreH8 : (minimumIndex <= maximumIndex)) (PreH9 : (maximumIndex < heightSize)) (PreH10 : (0 <= maximumArea)) (PreH11 : (maximumArea <= 999990000)) (PreH12 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH13 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH14 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH15 : ((@Forall Z) (Z.le (0)) l )) (PreH16 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ (k < heightSize) ”
  &&  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= heightSize) ”
  &&  “ (0 <= minimumIndex) ”
  &&  “ (minimumIndex <= maximumIndex) ”
  &&  “ (maximumIndex < heightSize) ”
  &&  “ (0 <= maximumArea) ”
  &&  “ (maximumArea <= 999990000) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex ) ”
  &&  “ (ProcessedContainerMaximumNLogN l sorted_i k maximumArea ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (((( &( "workIndex" ) ) + (k * sizeof(INT)))) # Int  |-> (Znth k sorted_i 0))
  **  (IntArray.missing_i ( &( "workIndex" ) ) k 0 heightSize sorted_i )
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
.

Definition maxAreaNLogN_partial_solve_wit_10 :=
forall (l: (@list Z)) (height: Z) (heightSize: Z) (sorted_h: (@list Z)) (sorted_i: (@list Z)) (buffer_h: (@list Z)) (buffer_i: (@list Z)) (k: Z) (minimumIndex: Z) (maximumIndex: Z) (maximumArea: Z)  (PreH1 : (k < heightSize)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = heightSize)) (PreH5 : (1 <= k)) (PreH6 : (k <= heightSize)) (PreH7 : (0 <= minimumIndex)) (PreH8 : (minimumIndex <= maximumIndex)) (PreH9 : (maximumIndex < heightSize)) (PreH10 : (0 <= maximumArea)) (PreH11 : (maximumArea <= 999990000)) (PreH12 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i )) (PreH13 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex )) (PreH14 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea )) (PreH15 : ((@Forall Z) (Z.le (0)) l )) (PreH16 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.full height heightSize l )
  **  (IntArray.full ( &( "workHeight" ) ) heightSize sorted_h )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
|--
  “ (k < heightSize) ”
  &&  “ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= heightSize) ”
  &&  “ (0 <= minimumIndex) ”
  &&  “ (minimumIndex <= maximumIndex) ”
  &&  “ (maximumIndex < heightSize) ”
  &&  “ (0 <= maximumArea) ”
  &&  “ (maximumArea <= 999990000) ”
  &&  “ (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i ) ”
  &&  “ (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex ) ”
  &&  “ (ProcessedContainerMaximumNLogN l sorted_i k maximumArea ) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (((( &( "workHeight" ) ) + (k * sizeof(INT)))) # Int  |-> (Znth k sorted_h 0))
  **  (IntArray.missing_i ( &( "workHeight" ) ) k 0 heightSize sorted_h )
  **  (IntArray.full ( &( "workIndex" ) ) heightSize sorted_i )
  **  (IntArray.full height heightSize l )
  **  (IntArray.undef_seg ( &( "workHeight" ) ) heightSize 100000 )
  **  (IntArray.undef_seg ( &( "workIndex" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferHeight" ) ) heightSize buffer_h )
  **  (IntArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000 )
  **  (IntArray.full ( &( "bufferIndex" ) ) heightSize buffer_i )
  **  (IntArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000 )
.

Module Type VC_Correct.


Axiom proof_of_mergeHeightIndexRunsNLogN_safety_wit_1 : mergeHeightIndexRunsNLogN_safety_wit_1.
Axiom proof_of_mergeHeightIndexRunsNLogN_safety_wit_2 : mergeHeightIndexRunsNLogN_safety_wit_2.
Axiom proof_of_mergeHeightIndexRunsNLogN_safety_wit_3 : mergeHeightIndexRunsNLogN_safety_wit_3.
Axiom proof_of_mergeHeightIndexRunsNLogN_safety_wit_4 : mergeHeightIndexRunsNLogN_safety_wit_4.
Axiom proof_of_mergeHeightIndexRunsNLogN_safety_wit_5 : mergeHeightIndexRunsNLogN_safety_wit_5.
Axiom proof_of_mergeHeightIndexRunsNLogN_safety_wit_6 : mergeHeightIndexRunsNLogN_safety_wit_6.
Axiom proof_of_mergeHeightIndexRunsNLogN_safety_wit_7 : mergeHeightIndexRunsNLogN_safety_wit_7.
Axiom proof_of_mergeHeightIndexRunsNLogN_safety_wit_8 : mergeHeightIndexRunsNLogN_safety_wit_8.
Axiom proof_of_mergeHeightIndexRunsNLogN_safety_wit_9 : mergeHeightIndexRunsNLogN_safety_wit_9.
Axiom proof_of_mergeHeightIndexRunsNLogN_entail_wit_1 : mergeHeightIndexRunsNLogN_entail_wit_1.
Axiom proof_of_mergeHeightIndexRunsNLogN_entail_wit_2_1 : mergeHeightIndexRunsNLogN_entail_wit_2_1.
Axiom proof_of_mergeHeightIndexRunsNLogN_entail_wit_2_2 : mergeHeightIndexRunsNLogN_entail_wit_2_2.
Axiom proof_of_mergeHeightIndexRunsNLogN_entail_wit_3_1 : mergeHeightIndexRunsNLogN_entail_wit_3_1.
Axiom proof_of_mergeHeightIndexRunsNLogN_entail_wit_3_2 : mergeHeightIndexRunsNLogN_entail_wit_3_2.
Axiom proof_of_mergeHeightIndexRunsNLogN_entail_wit_4 : mergeHeightIndexRunsNLogN_entail_wit_4.
Axiom proof_of_mergeHeightIndexRunsNLogN_entail_wit_5_1 : mergeHeightIndexRunsNLogN_entail_wit_5_1.
Axiom proof_of_mergeHeightIndexRunsNLogN_entail_wit_5_2 : mergeHeightIndexRunsNLogN_entail_wit_5_2.
Axiom proof_of_mergeHeightIndexRunsNLogN_entail_wit_6 : mergeHeightIndexRunsNLogN_entail_wit_6.
Axiom proof_of_mergeHeightIndexRunsNLogN_return_wit_1 : mergeHeightIndexRunsNLogN_return_wit_1.
Axiom proof_of_mergeHeightIndexRunsNLogN_partial_solve_wit_1 : mergeHeightIndexRunsNLogN_partial_solve_wit_1.
Axiom proof_of_mergeHeightIndexRunsNLogN_partial_solve_wit_2 : mergeHeightIndexRunsNLogN_partial_solve_wit_2.
Axiom proof_of_mergeHeightIndexRunsNLogN_partial_solve_wit_3 : mergeHeightIndexRunsNLogN_partial_solve_wit_3.
Axiom proof_of_mergeHeightIndexRunsNLogN_partial_solve_wit_4 : mergeHeightIndexRunsNLogN_partial_solve_wit_4.
Axiom proof_of_mergeHeightIndexRunsNLogN_partial_solve_wit_5 : mergeHeightIndexRunsNLogN_partial_solve_wit_5.
Axiom proof_of_mergeHeightIndexRunsNLogN_partial_solve_wit_6 : mergeHeightIndexRunsNLogN_partial_solve_wit_6.
Axiom proof_of_mergeHeightIndexRunsNLogN_partial_solve_wit_7 : mergeHeightIndexRunsNLogN_partial_solve_wit_7.
Axiom proof_of_mergeHeightIndexRunsNLogN_partial_solve_wit_8 : mergeHeightIndexRunsNLogN_partial_solve_wit_8.
Axiom proof_of_mergeHeightIndexRunsNLogN_partial_solve_wit_9 : mergeHeightIndexRunsNLogN_partial_solve_wit_9.
Axiom proof_of_mergeHeightIndexRunsNLogN_partial_solve_wit_10 : mergeHeightIndexRunsNLogN_partial_solve_wit_10.
Axiom proof_of_mergeHeightIndexRunsNLogN_partial_solve_wit_11 : mergeHeightIndexRunsNLogN_partial_solve_wit_11.
Axiom proof_of_mergeHeightIndexRunsNLogN_partial_solve_wit_12 : mergeHeightIndexRunsNLogN_partial_solve_wit_12.
Axiom proof_of_mergeHeightIndexRunsNLogN_partial_solve_wit_13 : mergeHeightIndexRunsNLogN_partial_solve_wit_13.
Axiom proof_of_mergeHeightIndexRunsNLogN_partial_solve_wit_14 : mergeHeightIndexRunsNLogN_partial_solve_wit_14.
Axiom proof_of_mergeHeightIndexRunsNLogN_partial_solve_wit_15 : mergeHeightIndexRunsNLogN_partial_solve_wit_15.
Axiom proof_of_mergeHeightIndexRunsNLogN_partial_solve_wit_16 : mergeHeightIndexRunsNLogN_partial_solve_wit_16.
Axiom proof_of_mergeHeightIndexRunsNLogN_partial_solve_wit_17 : mergeHeightIndexRunsNLogN_partial_solve_wit_17.
Axiom proof_of_mergeHeightIndexRunsNLogN_partial_solve_wit_18 : mergeHeightIndexRunsNLogN_partial_solve_wit_18.
Axiom proof_of_sortHeightIndexRangeNLogN_safety_wit_1 : sortHeightIndexRangeNLogN_safety_wit_1.
Axiom proof_of_sortHeightIndexRangeNLogN_safety_wit_2 : sortHeightIndexRangeNLogN_safety_wit_2.
Axiom proof_of_sortHeightIndexRangeNLogN_safety_wit_3 : sortHeightIndexRangeNLogN_safety_wit_3.
Axiom proof_of_sortHeightIndexRangeNLogN_safety_wit_4 : sortHeightIndexRangeNLogN_safety_wit_4.
Axiom proof_of_sortHeightIndexRangeNLogN_safety_wit_5 : sortHeightIndexRangeNLogN_safety_wit_5.
Axiom proof_of_sortHeightIndexRangeNLogN_safety_wit_6 : sortHeightIndexRangeNLogN_safety_wit_6.
Axiom proof_of_sortHeightIndexRangeNLogN_safety_wit_7 : sortHeightIndexRangeNLogN_safety_wit_7.
Axiom proof_of_sortHeightIndexRangeNLogN_entail_wit_1 : sortHeightIndexRangeNLogN_entail_wit_1.
Axiom proof_of_sortHeightIndexRangeNLogN_entail_wit_2 : sortHeightIndexRangeNLogN_entail_wit_2.
Axiom proof_of_sortHeightIndexRangeNLogN_return_wit_1 : sortHeightIndexRangeNLogN_return_wit_1.
Axiom proof_of_sortHeightIndexRangeNLogN_return_wit_2 : sortHeightIndexRangeNLogN_return_wit_2.
Axiom proof_of_sortHeightIndexRangeNLogN_partial_solve_wit_1_pure : sortHeightIndexRangeNLogN_partial_solve_wit_1_pure.
Axiom proof_of_sortHeightIndexRangeNLogN_partial_solve_wit_1 : sortHeightIndexRangeNLogN_partial_solve_wit_1.
Axiom proof_of_sortHeightIndexRangeNLogN_partial_solve_wit_2_pure : sortHeightIndexRangeNLogN_partial_solve_wit_2_pure.
Axiom proof_of_sortHeightIndexRangeNLogN_partial_solve_wit_2 : sortHeightIndexRangeNLogN_partial_solve_wit_2.
Axiom proof_of_sortHeightIndexRangeNLogN_partial_solve_wit_3_pure : sortHeightIndexRangeNLogN_partial_solve_wit_3_pure.
Axiom proof_of_sortHeightIndexRangeNLogN_partial_solve_wit_3 : sortHeightIndexRangeNLogN_partial_solve_wit_3.
Axiom proof_of_sortHeightIndexRangeNLogN_partial_solve_wit_4 : sortHeightIndexRangeNLogN_partial_solve_wit_4.
Axiom proof_of_sortHeightIndexRangeNLogN_partial_solve_wit_5 : sortHeightIndexRangeNLogN_partial_solve_wit_5.
Axiom proof_of_sortHeightIndexRangeNLogN_partial_solve_wit_6 : sortHeightIndexRangeNLogN_partial_solve_wit_6.
Axiom proof_of_sortHeightIndexRangeNLogN_partial_solve_wit_7 : sortHeightIndexRangeNLogN_partial_solve_wit_7.
Axiom proof_of_maxAreaNLogN_safety_wit_1 : maxAreaNLogN_safety_wit_1.
Axiom proof_of_maxAreaNLogN_safety_wit_2 : maxAreaNLogN_safety_wit_2.
Axiom proof_of_maxAreaNLogN_safety_wit_3 : maxAreaNLogN_safety_wit_3.
Axiom proof_of_maxAreaNLogN_safety_wit_4 : maxAreaNLogN_safety_wit_4.
Axiom proof_of_maxAreaNLogN_safety_wit_5 : maxAreaNLogN_safety_wit_5.
Axiom proof_of_maxAreaNLogN_safety_wit_6 : maxAreaNLogN_safety_wit_6.
Axiom proof_of_maxAreaNLogN_safety_wit_7 : maxAreaNLogN_safety_wit_7.
Axiom proof_of_maxAreaNLogN_safety_wit_8 : maxAreaNLogN_safety_wit_8.
Axiom proof_of_maxAreaNLogN_safety_wit_9 : maxAreaNLogN_safety_wit_9.
Axiom proof_of_maxAreaNLogN_safety_wit_10 : maxAreaNLogN_safety_wit_10.
Axiom proof_of_maxAreaNLogN_safety_wit_11 : maxAreaNLogN_safety_wit_11.
Axiom proof_of_maxAreaNLogN_safety_wit_12 : maxAreaNLogN_safety_wit_12.
Axiom proof_of_maxAreaNLogN_safety_wit_13 : maxAreaNLogN_safety_wit_13.
Axiom proof_of_maxAreaNLogN_safety_wit_14 : maxAreaNLogN_safety_wit_14.
Axiom proof_of_maxAreaNLogN_safety_wit_15 : maxAreaNLogN_safety_wit_15.
Axiom proof_of_maxAreaNLogN_safety_wit_16 : maxAreaNLogN_safety_wit_16.
Axiom proof_of_maxAreaNLogN_safety_wit_17 : maxAreaNLogN_safety_wit_17.
Axiom proof_of_maxAreaNLogN_safety_wit_18 : maxAreaNLogN_safety_wit_18.
Axiom proof_of_maxAreaNLogN_safety_wit_19 : maxAreaNLogN_safety_wit_19.
Axiom proof_of_maxAreaNLogN_safety_wit_20 : maxAreaNLogN_safety_wit_20.
Axiom proof_of_maxAreaNLogN_safety_wit_21 : maxAreaNLogN_safety_wit_21.
Axiom proof_of_maxAreaNLogN_safety_wit_22 : maxAreaNLogN_safety_wit_22.
Axiom proof_of_maxAreaNLogN_safety_wit_23 : maxAreaNLogN_safety_wit_23.
Axiom proof_of_maxAreaNLogN_safety_wit_24 : maxAreaNLogN_safety_wit_24.
Axiom proof_of_maxAreaNLogN_safety_wit_25 : maxAreaNLogN_safety_wit_25.
Axiom proof_of_maxAreaNLogN_safety_wit_26 : maxAreaNLogN_safety_wit_26.
Axiom proof_of_maxAreaNLogN_safety_wit_27 : maxAreaNLogN_safety_wit_27.
Axiom proof_of_maxAreaNLogN_safety_wit_28 : maxAreaNLogN_safety_wit_28.
Axiom proof_of_maxAreaNLogN_safety_wit_29 : maxAreaNLogN_safety_wit_29.
Axiom proof_of_maxAreaNLogN_safety_wit_30 : maxAreaNLogN_safety_wit_30.
Axiom proof_of_maxAreaNLogN_safety_wit_31 : maxAreaNLogN_safety_wit_31.
Axiom proof_of_maxAreaNLogN_safety_wit_32 : maxAreaNLogN_safety_wit_32.
Axiom proof_of_maxAreaNLogN_safety_wit_33 : maxAreaNLogN_safety_wit_33.
Axiom proof_of_maxAreaNLogN_safety_wit_34 : maxAreaNLogN_safety_wit_34.
Axiom proof_of_maxAreaNLogN_safety_wit_35 : maxAreaNLogN_safety_wit_35.
Axiom proof_of_maxAreaNLogN_safety_wit_36 : maxAreaNLogN_safety_wit_36.
Axiom proof_of_maxAreaNLogN_safety_wit_37 : maxAreaNLogN_safety_wit_37.
Axiom proof_of_maxAreaNLogN_safety_wit_38 : maxAreaNLogN_safety_wit_38.
Axiom proof_of_maxAreaNLogN_safety_wit_39 : maxAreaNLogN_safety_wit_39.
Axiom proof_of_maxAreaNLogN_safety_wit_40 : maxAreaNLogN_safety_wit_40.
Axiom proof_of_maxAreaNLogN_safety_wit_41 : maxAreaNLogN_safety_wit_41.
Axiom proof_of_maxAreaNLogN_safety_wit_42 : maxAreaNLogN_safety_wit_42.
Axiom proof_of_maxAreaNLogN_safety_wit_43 : maxAreaNLogN_safety_wit_43.
Axiom proof_of_maxAreaNLogN_safety_wit_44 : maxAreaNLogN_safety_wit_44.
Axiom proof_of_maxAreaNLogN_safety_wit_45 : maxAreaNLogN_safety_wit_45.
Axiom proof_of_maxAreaNLogN_safety_wit_46 : maxAreaNLogN_safety_wit_46.
Axiom proof_of_maxAreaNLogN_safety_wit_47 : maxAreaNLogN_safety_wit_47.
Axiom proof_of_maxAreaNLogN_safety_wit_48 : maxAreaNLogN_safety_wit_48.
Axiom proof_of_maxAreaNLogN_safety_wit_49 : maxAreaNLogN_safety_wit_49.
Axiom proof_of_maxAreaNLogN_safety_wit_50 : maxAreaNLogN_safety_wit_50.
Axiom proof_of_maxAreaNLogN_safety_wit_51 : maxAreaNLogN_safety_wit_51.
Axiom proof_of_maxAreaNLogN_safety_wit_52 : maxAreaNLogN_safety_wit_52.
Axiom proof_of_maxAreaNLogN_safety_wit_53 : maxAreaNLogN_safety_wit_53.
Axiom proof_of_maxAreaNLogN_safety_wit_54 : maxAreaNLogN_safety_wit_54.
Axiom proof_of_maxAreaNLogN_safety_wit_55 : maxAreaNLogN_safety_wit_55.
Axiom proof_of_maxAreaNLogN_safety_wit_56 : maxAreaNLogN_safety_wit_56.
Axiom proof_of_maxAreaNLogN_safety_wit_57 : maxAreaNLogN_safety_wit_57.
Axiom proof_of_maxAreaNLogN_safety_wit_58 : maxAreaNLogN_safety_wit_58.
Axiom proof_of_maxAreaNLogN_safety_wit_59 : maxAreaNLogN_safety_wit_59.
Axiom proof_of_maxAreaNLogN_safety_wit_60 : maxAreaNLogN_safety_wit_60.
Axiom proof_of_maxAreaNLogN_safety_wit_61 : maxAreaNLogN_safety_wit_61.
Axiom proof_of_maxAreaNLogN_safety_wit_62 : maxAreaNLogN_safety_wit_62.
Axiom proof_of_maxAreaNLogN_safety_wit_63 : maxAreaNLogN_safety_wit_63.
Axiom proof_of_maxAreaNLogN_safety_wit_64 : maxAreaNLogN_safety_wit_64.
Axiom proof_of_maxAreaNLogN_safety_wit_65 : maxAreaNLogN_safety_wit_65.
Axiom proof_of_maxAreaNLogN_safety_wit_66 : maxAreaNLogN_safety_wit_66.
Axiom proof_of_maxAreaNLogN_safety_wit_67 : maxAreaNLogN_safety_wit_67.
Axiom proof_of_maxAreaNLogN_safety_wit_68 : maxAreaNLogN_safety_wit_68.
Axiom proof_of_maxAreaNLogN_safety_wit_69 : maxAreaNLogN_safety_wit_69.
Axiom proof_of_maxAreaNLogN_safety_wit_70 : maxAreaNLogN_safety_wit_70.
Axiom proof_of_maxAreaNLogN_safety_wit_71 : maxAreaNLogN_safety_wit_71.
Axiom proof_of_maxAreaNLogN_safety_wit_72 : maxAreaNLogN_safety_wit_72.
Axiom proof_of_maxAreaNLogN_safety_wit_73 : maxAreaNLogN_safety_wit_73.
Axiom proof_of_maxAreaNLogN_safety_wit_74 : maxAreaNLogN_safety_wit_74.
Axiom proof_of_maxAreaNLogN_safety_wit_75 : maxAreaNLogN_safety_wit_75.
Axiom proof_of_maxAreaNLogN_safety_wit_76 : maxAreaNLogN_safety_wit_76.
Axiom proof_of_maxAreaNLogN_safety_wit_77 : maxAreaNLogN_safety_wit_77.
Axiom proof_of_maxAreaNLogN_safety_wit_78 : maxAreaNLogN_safety_wit_78.
Axiom proof_of_maxAreaNLogN_safety_wit_79 : maxAreaNLogN_safety_wit_79.
Axiom proof_of_maxAreaNLogN_safety_wit_80 : maxAreaNLogN_safety_wit_80.
Axiom proof_of_maxAreaNLogN_entail_wit_1 : maxAreaNLogN_entail_wit_1.
Axiom proof_of_maxAreaNLogN_entail_wit_2 : maxAreaNLogN_entail_wit_2.
Axiom proof_of_maxAreaNLogN_entail_wit_3 : maxAreaNLogN_entail_wit_3.
Axiom proof_of_maxAreaNLogN_entail_wit_4 : maxAreaNLogN_entail_wit_4.
Axiom proof_of_maxAreaNLogN_entail_wit_5 : maxAreaNLogN_entail_wit_5.
Axiom proof_of_maxAreaNLogN_entail_wit_6_1 : maxAreaNLogN_entail_wit_6_1.
Axiom proof_of_maxAreaNLogN_entail_wit_6_2 : maxAreaNLogN_entail_wit_6_2.
Axiom proof_of_maxAreaNLogN_entail_wit_6_3 : maxAreaNLogN_entail_wit_6_3.
Axiom proof_of_maxAreaNLogN_entail_wit_6_4 : maxAreaNLogN_entail_wit_6_4.
Axiom proof_of_maxAreaNLogN_entail_wit_6_5 : maxAreaNLogN_entail_wit_6_5.
Axiom proof_of_maxAreaNLogN_entail_wit_7_1 : maxAreaNLogN_entail_wit_7_1.
Axiom proof_of_maxAreaNLogN_entail_wit_7_2 : maxAreaNLogN_entail_wit_7_2.
Axiom proof_of_maxAreaNLogN_entail_wit_7_3 : maxAreaNLogN_entail_wit_7_3.
Axiom proof_of_maxAreaNLogN_entail_wit_7_4 : maxAreaNLogN_entail_wit_7_4.
Axiom proof_of_maxAreaNLogN_entail_wit_8_1 : maxAreaNLogN_entail_wit_8_1.
Axiom proof_of_maxAreaNLogN_entail_wit_8_2 : maxAreaNLogN_entail_wit_8_2.
Axiom proof_of_maxAreaNLogN_entail_wit_8_3 : maxAreaNLogN_entail_wit_8_3.
Axiom proof_of_maxAreaNLogN_entail_wit_8_4 : maxAreaNLogN_entail_wit_8_4.
Axiom proof_of_maxAreaNLogN_entail_wit_9_1 : maxAreaNLogN_entail_wit_9_1.
Axiom proof_of_maxAreaNLogN_entail_wit_9_2 : maxAreaNLogN_entail_wit_9_2.
Axiom proof_of_maxAreaNLogN_entail_wit_9_3 : maxAreaNLogN_entail_wit_9_3.
Axiom proof_of_maxAreaNLogN_entail_wit_9_4 : maxAreaNLogN_entail_wit_9_4.
Axiom proof_of_maxAreaNLogN_entail_wit_9_5 : maxAreaNLogN_entail_wit_9_5.
Axiom proof_of_maxAreaNLogN_entail_wit_9_6 : maxAreaNLogN_entail_wit_9_6.
Axiom proof_of_maxAreaNLogN_entail_wit_9_7 : maxAreaNLogN_entail_wit_9_7.
Axiom proof_of_maxAreaNLogN_entail_wit_9_8 : maxAreaNLogN_entail_wit_9_8.
Axiom proof_of_maxAreaNLogN_entail_wit_9_9 : maxAreaNLogN_entail_wit_9_9.
Axiom proof_of_maxAreaNLogN_entail_wit_9_10 : maxAreaNLogN_entail_wit_9_10.
Axiom proof_of_maxAreaNLogN_entail_wit_9_11 : maxAreaNLogN_entail_wit_9_11.
Axiom proof_of_maxAreaNLogN_entail_wit_9_12 : maxAreaNLogN_entail_wit_9_12.
Axiom proof_of_maxAreaNLogN_entail_wit_9_13 : maxAreaNLogN_entail_wit_9_13.
Axiom proof_of_maxAreaNLogN_entail_wit_9_14 : maxAreaNLogN_entail_wit_9_14.
Axiom proof_of_maxAreaNLogN_entail_wit_9_15 : maxAreaNLogN_entail_wit_9_15.
Axiom proof_of_maxAreaNLogN_entail_wit_9_16 : maxAreaNLogN_entail_wit_9_16.
Axiom proof_of_maxAreaNLogN_entail_wit_9_17 : maxAreaNLogN_entail_wit_9_17.
Axiom proof_of_maxAreaNLogN_entail_wit_9_18 : maxAreaNLogN_entail_wit_9_18.
Axiom proof_of_maxAreaNLogN_entail_wit_9_19 : maxAreaNLogN_entail_wit_9_19.
Axiom proof_of_maxAreaNLogN_entail_wit_9_20 : maxAreaNLogN_entail_wit_9_20.
Axiom proof_of_maxAreaNLogN_entail_wit_9_21 : maxAreaNLogN_entail_wit_9_21.
Axiom proof_of_maxAreaNLogN_entail_wit_9_22 : maxAreaNLogN_entail_wit_9_22.
Axiom proof_of_maxAreaNLogN_entail_wit_9_23 : maxAreaNLogN_entail_wit_9_23.
Axiom proof_of_maxAreaNLogN_entail_wit_9_24 : maxAreaNLogN_entail_wit_9_24.
Axiom proof_of_maxAreaNLogN_entail_wit_10 : maxAreaNLogN_entail_wit_10.
Axiom proof_of_maxAreaNLogN_return_wit_1 : maxAreaNLogN_return_wit_1.
Axiom proof_of_maxAreaNLogN_partial_solve_wit_1 : maxAreaNLogN_partial_solve_wit_1.
Axiom proof_of_maxAreaNLogN_partial_solve_wit_2 : maxAreaNLogN_partial_solve_wit_2.
Axiom proof_of_maxAreaNLogN_partial_solve_wit_3 : maxAreaNLogN_partial_solve_wit_3.
Axiom proof_of_maxAreaNLogN_partial_solve_wit_4 : maxAreaNLogN_partial_solve_wit_4.
Axiom proof_of_maxAreaNLogN_partial_solve_wit_5 : maxAreaNLogN_partial_solve_wit_5.
Axiom proof_of_maxAreaNLogN_partial_solve_wit_6 : maxAreaNLogN_partial_solve_wit_6.
Axiom proof_of_maxAreaNLogN_partial_solve_wit_7 : maxAreaNLogN_partial_solve_wit_7.
Axiom proof_of_maxAreaNLogN_partial_solve_wit_8 : maxAreaNLogN_partial_solve_wit_8.
Axiom proof_of_maxAreaNLogN_partial_solve_wit_9 : maxAreaNLogN_partial_solve_wit_9.
Axiom proof_of_maxAreaNLogN_partial_solve_wit_10 : maxAreaNLogN_partial_solve_wit_10.

End VC_Correct.
