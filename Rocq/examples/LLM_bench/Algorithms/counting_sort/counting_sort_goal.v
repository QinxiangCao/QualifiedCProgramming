From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_lib.
Local Open Scope sac.

Module Specs.
Module sort.
Definition default : naive_C_Rules.Spec ([ * i32; i32], void)%ctype :=
  fun F =>
ALL (input: (@list Z)),
HoareFun ([ * i32; i32], void)%ctype
  (fun '((_ as a), (_ as n)) =>
  (“ (0 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.gt (100)) input ) ”
  &&  (IntArray.full a n input )))
  (fun '((_ as a), (_ as n)) (_ : unit) =>
  (EX (output: (@list Z)) ,
  “ (Permutation input output ) ”
  &&  “ (increasing output ) ”
  &&  (IntArray.full a n output )))
  F.
End sort.
End Specs.

Module FnPtrSpec.
Module sort.
Definition default : Assertion :=
  func_ptr_spec ( &( "sort" ) ) Specs.sort.default.
End sort.
End FnPtrSpec.

(*----- Function sort -----*)

Definition sort_safety_wit_1 :=
forall (input: (@list Z)) (a: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= 100)) (PreH3 : (((@Zlength Z) (input)) = n)) (PreH4 : ((@Forall Z) (Z.le (0)) input )) (PreH5 : ((@Forall Z) (Z.gt (100)) input )),
  ((( &( "value" ) )) # Int  |->_)
  **  (IntArray.undef_full ( &( "output" ) ) 100 )
  **  (IntArray.undef_full ( &( "count" ) ) 100 )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full a n input )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition sort_safety_wit_2 :=
forall (input: (@list Z)) (a: Z) (n: Z) (output_mixed: (@list (@option Z))) (count_mixed: (@list (@option Z))) (value: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= 100)) (PreH3 : (((@Zlength Z) (input)) = n)) (PreH4 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH5 : (((@Zlength (@option Z)) (count_mixed)) = 100)) (PreH6 : (0 <= value)) (PreH7 : (value <= 100)) (PreH8 : ((@Forall Z) (Z.le (0)) input )) (PreH9 : ((@Forall Z) (Z.gt (100)) input )) (PreH10 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed )) (PreH11 : (CountingZeroedPrefix count_mixed value )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (IntArray.full a n input )
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed )
  **  (IntArray.mixed_full ( &( "count" ) ) 100 count_mixed )
|--
  “ (100 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 100) ”
.

Definition sort_safety_wit_3 :=
forall (input: (@list Z)) (a: Z) (n: Z) (output_mixed: (@list (@option Z))) (count_mixed: (@list (@option Z))) (value: Z)  (PreH1 : (value < 100)) (PreH2 : (0 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH6 : (((@Zlength (@option Z)) (count_mixed)) = 100)) (PreH7 : (0 <= value)) (PreH8 : (value <= 100)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.gt (100)) input )) (PreH11 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed )) (PreH12 : (CountingZeroedPrefix count_mixed value )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (IntArray.full a n input )
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed )
  **  (IntArray.mixed_full ( &( "count" ) ) 100 count_mixed )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition sort_safety_wit_4 :=
forall (input: (@list Z)) (a: Z) (n: Z) (output_mixed: (@list (@option Z))) (count_mixed: (@list (@option Z))) (value: Z)  (PreH1 : (value < 100)) (PreH2 : (0 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH6 : (((@Zlength (@option Z)) (count_mixed)) = 100)) (PreH7 : (0 <= value)) (PreH8 : (value <= 100)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.gt (100)) input )) (PreH11 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed )) (PreH12 : (CountingZeroedPrefix count_mixed value )),
  (IntArray.mixed_full ( &( "count" ) ) 100 ((@replace_Znth (@option Z)) (value) (((@Some Z) (0))) (count_mixed)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (IntArray.full a n input )
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed )
|--
  “ ((value + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (value + 1 )) ”
.

Definition sort_safety_wit_5 :=
forall (input: (@list Z)) (a: Z) (n: Z) (output_mixed: (@list (@option Z))) (count_mixed: (@list (@option Z))) (value: Z)  (PreH1 : (value < 100)) (PreH2 : (0 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH6 : (((@Zlength (@option Z)) (count_mixed)) = 100)) (PreH7 : (0 <= value)) (PreH8 : (value <= 100)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.gt (100)) input )) (PreH11 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed )) (PreH12 : (CountingZeroedPrefix count_mixed value )),
  (IntArray.mixed_full ( &( "count" ) ) 100 ((@replace_Znth (@option Z)) (value) (((@Some Z) (0))) (count_mixed)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (IntArray.full a n input )
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_safety_wit_6 :=
forall (input: (@list Z)) (a: Z) (n: Z) (output_mixed: (@list (@option Z))) (count_mixed: (@list (@option Z))) (value: Z)  (PreH1 : (value >= 100)) (PreH2 : (0 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH6 : (((@Zlength (@option Z)) (count_mixed)) = 100)) (PreH7 : (0 <= value)) (PreH8 : (value <= 100)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.gt (100)) input )) (PreH11 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed )) (PreH12 : (CountingZeroedPrefix count_mixed value )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full a n input )
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed )
  **  (IntArray.mixed_full ( &( "count" ) ) 100 count_mixed )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition sort_safety_wit_7 :=
forall (input: (@list Z)) (a: Z) (n: Z) (counts: (@list Z)) (output_mixed: (@list (@option Z))) (i: Z)  (PreH1 : (0 <= (Znth i input 0))) (PreH2 : ((Znth i input 0) < 100)) (PreH3 : (0 <= (Znth (Znth i input 0) counts 0))) (PreH4 : ((Znth (Znth i input 0) counts 0) < 100)) (PreH5 : (n <= INT_MAX)) (PreH6 : (n >= INT_MIN)) (PreH7 : (i < n)) (PreH8 : (0 <= n)) (PreH9 : (n <= 100)) (PreH10 : (((@Zlength Z) (input)) = n)) (PreH11 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH12 : (((@Zlength Z) (counts)) = 100)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : ((@Forall Z) (Z.le (0)) input )) (PreH16 : ((@Forall Z) (Z.gt (100)) input )) (PreH17 : ((@Forall Z) (Z.le (0)) counts )) (PreH18 : ((@Forall Z) (Z.ge (i)) counts )) (PreH19 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed )) (PreH20 : (CountingHistogramPrefix input counts i )),
  (IntArray.full ( &( "count" ) ) 100 counts )
  **  (IntArray.full a n input )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed )
|--
  “ (((Znth (Znth i input 0) counts 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (Znth i input 0) counts 0) + 1 )) ”
.

Definition sort_safety_wit_8 :=
forall (input: (@list Z)) (a: Z) (n: Z) (counts: (@list Z)) (output_mixed: (@list (@option Z))) (i: Z)  (PreH1 : (0 <= (Znth i input 0))) (PreH2 : ((Znth i input 0) < 100)) (PreH3 : (0 <= (Znth (Znth i input 0) counts 0))) (PreH4 : ((Znth (Znth i input 0) counts 0) < 100)) (PreH5 : (n <= INT_MAX)) (PreH6 : (n >= INT_MIN)) (PreH7 : (i < n)) (PreH8 : (0 <= n)) (PreH9 : (n <= 100)) (PreH10 : (((@Zlength Z) (input)) = n)) (PreH11 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH12 : (((@Zlength Z) (counts)) = 100)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : ((@Forall Z) (Z.le (0)) input )) (PreH16 : ((@Forall Z) (Z.gt (100)) input )) (PreH17 : ((@Forall Z) (Z.le (0)) counts )) (PreH18 : ((@Forall Z) (Z.ge (i)) counts )) (PreH19 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed )) (PreH20 : (CountingHistogramPrefix input counts i )),
  (IntArray.full ( &( "count" ) ) 100 counts )
  **  (IntArray.full a n input )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_safety_wit_9 :=
forall (input: (@list Z)) (a: Z) (n: Z) (counts: (@list Z)) (output_mixed: (@list (@option Z))) (i: Z)  (PreH1 : (0 <= (Znth i input 0))) (PreH2 : ((Znth i input 0) < 100)) (PreH3 : (0 <= (Znth (Znth i input 0) counts 0))) (PreH4 : ((Znth (Znth i input 0) counts 0) < 100)) (PreH5 : (n <= INT_MAX)) (PreH6 : (n >= INT_MIN)) (PreH7 : (i < n)) (PreH8 : (0 <= n)) (PreH9 : (n <= 100)) (PreH10 : (((@Zlength Z) (input)) = n)) (PreH11 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH12 : (((@Zlength Z) (counts)) = 100)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : ((@Forall Z) (Z.le (0)) input )) (PreH16 : ((@Forall Z) (Z.gt (100)) input )) (PreH17 : ((@Forall Z) (Z.le (0)) counts )) (PreH18 : ((@Forall Z) (Z.ge (i)) counts )) (PreH19 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed )) (PreH20 : (CountingHistogramPrefix input counts i )),
  (IntArray.full ( &( "count" ) ) 100 ((@replace_Znth Z) ((Znth i input 0)) (((Znth (Znth i input 0) counts 0) + 1 )) (counts)) )
  **  (IntArray.full a n input )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition sort_safety_wit_10 :=
forall (input: (@list Z)) (a: Z) (n: Z) (counts: (@list Z)) (output_mixed: (@list (@option Z))) (i: Z)  (PreH1 : (0 <= (Znth i input 0))) (PreH2 : ((Znth i input 0) < 100)) (PreH3 : (0 <= (Znth (Znth i input 0) counts 0))) (PreH4 : ((Znth (Znth i input 0) counts 0) < 100)) (PreH5 : (n <= INT_MAX)) (PreH6 : (n >= INT_MIN)) (PreH7 : (i < n)) (PreH8 : (0 <= n)) (PreH9 : (n <= 100)) (PreH10 : (((@Zlength Z) (input)) = n)) (PreH11 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH12 : (((@Zlength Z) (counts)) = 100)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : ((@Forall Z) (Z.le (0)) input )) (PreH16 : ((@Forall Z) (Z.gt (100)) input )) (PreH17 : ((@Forall Z) (Z.le (0)) counts )) (PreH18 : ((@Forall Z) (Z.ge (i)) counts )) (PreH19 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed )) (PreH20 : (CountingHistogramPrefix input counts i )),
  (IntArray.full ( &( "count" ) ) 100 ((@replace_Znth Z) ((Znth i input 0)) (((Znth (Znth i input 0) counts 0) + 1 )) (counts)) )
  **  (IntArray.full a n input )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_safety_wit_11 :=
forall (input: (@list Z)) (a: Z) (n: Z) (output_mixed: (@list (@option Z))) (counts: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH6 : (((@Zlength Z) (counts)) = 100)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.gt (100)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) counts )) (PreH12 : ((@Forall Z) (Z.ge (i)) counts )) (PreH13 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed )) (PreH14 : (CountingHistogramPrefix input counts i )),
  ((( &( "value" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full a n input )
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed )
  **  (IntArray.full ( &( "count" ) ) 100 counts )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_safety_wit_12 :=
forall (input: (@list Z)) (a: Z) (n: Z) (output_mixed: (@list (@option Z))) (positions: (@list Z)) (value: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= 100)) (PreH3 : (((@Zlength Z) (input)) = n)) (PreH4 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH5 : (((@Zlength Z) (positions)) = 100)) (PreH6 : (1 <= value)) (PreH7 : (value <= 100)) (PreH8 : ((@Forall Z) (Z.le (0)) input )) (PreH9 : ((@Forall Z) (Z.gt (100)) input )) (PreH10 : ((@Forall Z) (Z.le (0)) positions )) (PreH11 : ((@Forall Z) (Z.ge (n)) positions )) (PreH12 : ((value < 100) -> (((Znth value positions 0) + (Znth (value - 1 ) positions 0) ) <= n))) (PreH13 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed )) (PreH14 : (CountingCumulativeState input positions value )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (IntArray.full a n input )
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed )
  **  (IntArray.full ( &( "count" ) ) 100 positions )
|--
  “ (100 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 100) ”
.

Definition sort_safety_wit_13 :=
(
forall (input: (@list Z)) (a: Z) (n: Z) (output_mixed: (@list (@option Z))) (positions: (@list Z)) (value: Z)  (PreH1 : (value < 100)) (PreH2 : (0 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH6 : (((@Zlength Z) (positions)) = 100)) (PreH7 : (1 <= value)) (PreH8 : (value <= 100)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.gt (100)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) positions )) (PreH12 : ((@Forall Z) (Z.ge (n)) positions )) (PreH13 : ((value < 100) -> (((Znth value positions 0) + (Znth (value - 1 ) positions 0) ) <= n))) (PreH14 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed )) (PreH15 : (CountingCumulativeState input positions value )),
  (IntArray.full ( &( "count" ) ) 100 positions )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (IntArray.full a n input )
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed )
|--
  “ (((Znth value positions 0) + (Znth (value - 1 ) positions 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth value positions 0) + (Znth (value - 1 ) positions 0) )) ”
) \/
(
forall (input: (@list Z)) (a: Z) (n: Z) (output_mixed: (@list (@option Z))) (positions: (@list Z)) (value: Z)  (PreH1 : (value < 100)) (PreH2 : (0 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH6 : (((@Zlength Z) (positions)) = 100)) (PreH7 : (1 <= value)) (PreH8 : (value <= 100)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.gt (100)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) positions )) (PreH12 : ((@Forall Z) (Z.ge (n)) positions )) (PreH13 : ((value < 100) -> (((Znth value positions 0) + (Znth (value - 1 ) positions 0) ) <= n))) (PreH14 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed )) (PreH15 : (CountingCumulativeState input positions value )),
  (IntArray.full ( &( "count" ) ) 100 positions )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (IntArray.full a n input )
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed )
|--
  “ (((Znth value positions 0) + (Znth (value - 1 ) positions 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth value positions 0) + (Znth (value - 1 ) positions 0) )) ”
).

Definition sort_safety_wit_13_split_goal_1 :=
forall (input: (@list Z)) (a: Z) (n: Z) (output_mixed: (@list (@option Z))) (positions: (@list Z)) (value: Z)  (PreH1 : (value < 100)) (PreH2 : (0 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH6 : (((@Zlength Z) (positions)) = 100)) (PreH7 : (1 <= value)) (PreH8 : (value <= 100)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.gt (100)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) positions )) (PreH12 : ((@Forall Z) (Z.ge (n)) positions )) (PreH13 : ((value < 100) -> (((Znth value positions 0) + (Znth (value - 1 ) positions 0) ) <= n))) (PreH14 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed )) (PreH15 : (CountingCumulativeState input positions value )),
  (IntArray.full ( &( "count" ) ) 100 positions )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (IntArray.full a n input )
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed )
|--
  “ (((Znth value positions 0) + (Znth (value - 1 ) positions 0) ) <= INT_MAX) ”
.

Definition sort_safety_wit_13_split_goal_2 :=
forall (input: (@list Z)) (a: Z) (n: Z) (output_mixed: (@list (@option Z))) (positions: (@list Z)) (value: Z)  (PreH1 : (value < 100)) (PreH2 : (0 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH6 : (((@Zlength Z) (positions)) = 100)) (PreH7 : (1 <= value)) (PreH8 : (value <= 100)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.gt (100)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) positions )) (PreH12 : ((@Forall Z) (Z.ge (n)) positions )) (PreH13 : ((value < 100) -> (((Znth value positions 0) + (Znth (value - 1 ) positions 0) ) <= n))) (PreH14 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed )) (PreH15 : (CountingCumulativeState input positions value )),
  (IntArray.full ( &( "count" ) ) 100 positions )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (IntArray.full a n input )
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed )
|--
  “ ((INT_MIN) <= ((Znth value positions 0) + (Znth (value - 1 ) positions 0) )) ”
.

Definition sort_safety_wit_14 :=
forall (input: (@list Z)) (a: Z) (n: Z) (output_mixed: (@list (@option Z))) (positions: (@list Z)) (value: Z)  (PreH1 : (value < 100)) (PreH2 : (0 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH6 : (((@Zlength Z) (positions)) = 100)) (PreH7 : (1 <= value)) (PreH8 : (value <= 100)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.gt (100)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) positions )) (PreH12 : ((@Forall Z) (Z.ge (n)) positions )) (PreH13 : ((value < 100) -> (((Znth value positions 0) + (Znth (value - 1 ) positions 0) ) <= n))) (PreH14 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed )) (PreH15 : (CountingCumulativeState input positions value )),
  (IntArray.full ( &( "count" ) ) 100 positions )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (IntArray.full a n input )
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed )
|--
  “ ((value - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (value - 1 )) ”
.

Definition sort_safety_wit_15 :=
forall (input: (@list Z)) (a: Z) (n: Z) (output_mixed: (@list (@option Z))) (positions: (@list Z)) (value: Z)  (PreH1 : (value < 100)) (PreH2 : (0 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH6 : (((@Zlength Z) (positions)) = 100)) (PreH7 : (1 <= value)) (PreH8 : (value <= 100)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.gt (100)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) positions )) (PreH12 : ((@Forall Z) (Z.ge (n)) positions )) (PreH13 : ((value < 100) -> (((Znth value positions 0) + (Znth (value - 1 ) positions 0) ) <= n))) (PreH14 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed )) (PreH15 : (CountingCumulativeState input positions value )),
  (IntArray.full ( &( "count" ) ) 100 positions )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (IntArray.full a n input )
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_safety_wit_16 :=
forall (input: (@list Z)) (a: Z) (n: Z) (output_mixed: (@list (@option Z))) (positions: (@list Z)) (value: Z)  (PreH1 : (value < 100)) (PreH2 : (0 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH6 : (((@Zlength Z) (positions)) = 100)) (PreH7 : (1 <= value)) (PreH8 : (value <= 100)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.gt (100)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) positions )) (PreH12 : ((@Forall Z) (Z.ge (n)) positions )) (PreH13 : ((value < 100) -> (((Znth value positions 0) + (Znth (value - 1 ) positions 0) ) <= n))) (PreH14 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed )) (PreH15 : (CountingCumulativeState input positions value )),
  (IntArray.full ( &( "count" ) ) 100 ((@replace_Znth Z) (value) (((Znth value positions 0) + (Znth (value - 1 ) positions 0) )) (positions)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (IntArray.full a n input )
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed )
|--
  “ ((value + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (value + 1 )) ”
.

Definition sort_safety_wit_17 :=
forall (input: (@list Z)) (a: Z) (n: Z) (output_mixed: (@list (@option Z))) (positions: (@list Z)) (value: Z)  (PreH1 : (value < 100)) (PreH2 : (0 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH6 : (((@Zlength Z) (positions)) = 100)) (PreH7 : (1 <= value)) (PreH8 : (value <= 100)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.gt (100)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) positions )) (PreH12 : ((@Forall Z) (Z.ge (n)) positions )) (PreH13 : ((value < 100) -> (((Znth value positions 0) + (Znth (value - 1 ) positions 0) ) <= n))) (PreH14 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed )) (PreH15 : (CountingCumulativeState input positions value )),
  (IntArray.full ( &( "count" ) ) 100 ((@replace_Znth Z) (value) (((Znth value positions 0) + (Znth (value - 1 ) positions 0) )) (positions)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (IntArray.full a n input )
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_safety_wit_18 :=
forall (input: (@list Z)) (a: Z) (n: Z) (output_mixed: (@list (@option Z))) (positions: (@list Z)) (value: Z)  (PreH1 : (value >= 100)) (PreH2 : (0 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH6 : (((@Zlength Z) (positions)) = 100)) (PreH7 : (1 <= value)) (PreH8 : (value <= 100)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.gt (100)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) positions )) (PreH12 : ((@Forall Z) (Z.ge (n)) positions )) (PreH13 : ((value < 100) -> (((Znth value positions 0) + (Znth (value - 1 ) positions 0) ) <= n))) (PreH14 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed )) (PreH15 : (CountingCumulativeState input positions value )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full a n input )
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed )
  **  (IntArray.full ( &( "count" ) ) 100 positions )
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition sort_safety_wit_19 :=
forall (input: (@list Z)) (a: Z) (n: Z) (output_mixed: (@list (@option Z))) (positions: (@list Z)) (value: Z)  (PreH1 : (value >= 100)) (PreH2 : (0 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH6 : (((@Zlength Z) (positions)) = 100)) (PreH7 : (1 <= value)) (PreH8 : (value <= 100)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.gt (100)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) positions )) (PreH12 : ((@Forall Z) (Z.ge (n)) positions )) (PreH13 : ((value < 100) -> (((Znth value positions 0) + (Znth (value - 1 ) positions 0) ) <= n))) (PreH14 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed )) (PreH15 : (CountingCumulativeState input positions value )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full a n input )
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed )
  **  (IntArray.full ( &( "count" ) ) 100 positions )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_safety_wit_20 :=
forall (input: (@list Z)) (a: Z) (n: Z) (positions: (@list Z)) (bucket_ends: (@list Z)) (output_mixed: (@list (@option Z))) (sorted: (@list Z)) (i: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= 100)) (PreH3 : (((@Zlength Z) (input)) = n)) (PreH4 : (((@Zlength Z) (sorted)) = n)) (PreH5 : (((@Zlength Z) (positions)) = 100)) (PreH6 : (((@Zlength Z) (bucket_ends)) = 100)) (PreH7 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH8 : ((-1) <= i)) (PreH9 : (i < n)) (PreH10 : ((@Forall Z) (Z.le (0)) input )) (PreH11 : ((@Forall Z) (Z.gt (100)) input )) (PreH12 : ((@Forall Z) (Z.le (0)) sorted )) (PreH13 : ((@Forall Z) (Z.gt (100)) sorted )) (PreH14 : ((@Forall Z) (Z.le (0)) positions )) (PreH15 : ((@Forall Z) (Z.ge (n)) positions )) (PreH16 : ((i >= 0) -> (1 <= (Znth (Znth i input 0) positions 0)))) (PreH17 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) ((@sublist (@option Z)) (n) (100) (output_mixed)) )) (PreH18 : (CountingPlacementProgress input positions bucket_ends output_mixed sorted i )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full a n input )
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed )
  **  (IntArray.full ( &( "count" ) ) 100 positions )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition sort_safety_wit_21 :=
forall (input: (@list Z)) (a: Z) (n: Z) (positions: (@list Z)) (bucket_ends: (@list Z)) (output_mixed: (@list (@option Z))) (sorted: (@list Z)) (i: Z)  (PreH1 : (0 <= ((@Znth Z) (i) (input) (0)))) (PreH2 : (((@Znth Z) (i) (input) (0)) < 100)) (PreH3 : (1 <= ((@Znth Z) (((@Znth Z) (i) (input) (0))) (positions) (0)))) (PreH4 : (((@Znth Z) (((@Znth Z) (i) (input) (0))) (positions) (0)) <= n)) (PreH5 : (n <= INT_MAX)) (PreH6 : (n >= INT_MIN)) (PreH7 : (i >= 0)) (PreH8 : (0 <= n)) (PreH9 : (n <= 100)) (PreH10 : (((@Zlength Z) (input)) = n)) (PreH11 : (((@Zlength Z) (sorted)) = n)) (PreH12 : (((@Zlength Z) (positions)) = 100)) (PreH13 : (((@Zlength Z) (bucket_ends)) = 100)) (PreH14 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH15 : ((-1) <= i)) (PreH16 : (i < n)) (PreH17 : ((@Forall Z) (Z.le (0)) input )) (PreH18 : ((@Forall Z) (Z.gt (100)) input )) (PreH19 : ((@Forall Z) (Z.le (0)) sorted )) (PreH20 : ((@Forall Z) (Z.gt (100)) sorted )) (PreH21 : ((@Forall Z) (Z.le (0)) positions )) (PreH22 : ((@Forall Z) (Z.ge (n)) positions )) (PreH23 : ((i >= 0) -> (1 <= (Znth (Znth i input 0) positions 0)))) (PreH24 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) ((@sublist (@option Z)) (n) (100) (output_mixed)) )) (PreH25 : (CountingPlacementProgress input positions bucket_ends output_mixed sorted i )),
  (IntArray.full ( &( "count" ) ) 100 positions )
  **  ((( &( "value" ) )) # Int  |-> ((@Znth Z) (i) (input) (0)))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full a n input )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed )
|--
  “ (((Znth ((@Znth Z) (i) (input) (0)) positions 0) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth ((@Znth Z) (i) (input) (0)) positions 0) - 1 )) ”
.

Definition sort_safety_wit_22 :=
forall (input: (@list Z)) (a: Z) (n: Z) (positions: (@list Z)) (bucket_ends: (@list Z)) (output_mixed: (@list (@option Z))) (sorted: (@list Z)) (i: Z)  (PreH1 : (0 <= ((@Znth Z) (i) (input) (0)))) (PreH2 : (((@Znth Z) (i) (input) (0)) < 100)) (PreH3 : (1 <= ((@Znth Z) (((@Znth Z) (i) (input) (0))) (positions) (0)))) (PreH4 : (((@Znth Z) (((@Znth Z) (i) (input) (0))) (positions) (0)) <= n)) (PreH5 : (n <= INT_MAX)) (PreH6 : (n >= INT_MIN)) (PreH7 : (i >= 0)) (PreH8 : (0 <= n)) (PreH9 : (n <= 100)) (PreH10 : (((@Zlength Z) (input)) = n)) (PreH11 : (((@Zlength Z) (sorted)) = n)) (PreH12 : (((@Zlength Z) (positions)) = 100)) (PreH13 : (((@Zlength Z) (bucket_ends)) = 100)) (PreH14 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH15 : ((-1) <= i)) (PreH16 : (i < n)) (PreH17 : ((@Forall Z) (Z.le (0)) input )) (PreH18 : ((@Forall Z) (Z.gt (100)) input )) (PreH19 : ((@Forall Z) (Z.le (0)) sorted )) (PreH20 : ((@Forall Z) (Z.gt (100)) sorted )) (PreH21 : ((@Forall Z) (Z.le (0)) positions )) (PreH22 : ((@Forall Z) (Z.ge (n)) positions )) (PreH23 : ((i >= 0) -> (1 <= (Znth (Znth i input 0) positions 0)))) (PreH24 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) ((@sublist (@option Z)) (n) (100) (output_mixed)) )) (PreH25 : (CountingPlacementProgress input positions bucket_ends output_mixed sorted i )),
  (IntArray.full ( &( "count" ) ) 100 positions )
  **  ((( &( "value" ) )) # Int  |-> ((@Znth Z) (i) (input) (0)))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full a n input )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_safety_wit_23 :=
forall (input: (@list Z)) (a: Z) (n: Z) (positions: (@list Z)) (bucket_ends: (@list Z)) (output_mixed: (@list (@option Z))) (sorted: (@list Z)) (i: Z)  (PreH1 : (0 <= ((@Znth Z) (((@Znth Z) (i) (input) (0))) (((@replace_Znth Z) (((@Znth Z) (i) (input) (0))) ((((@Znth Z) (((@Znth Z) (i) (input) (0))) (positions) (0)) - 1 )) (positions))) (0)))) (PreH2 : (((@Znth Z) (((@Znth Z) (i) (input) (0))) (((@replace_Znth Z) (((@Znth Z) (i) (input) (0))) ((((@Znth Z) (((@Znth Z) (i) (input) (0))) (positions) (0)) - 1 )) (positions))) (0)) < 100)) (PreH3 : (i <= INT_MAX)) (PreH4 : (i >= INT_MIN)) (PreH5 : (0 <= ((@Znth Z) (i) (input) (0)))) (PreH6 : (((@Znth Z) (i) (input) (0)) < 100)) (PreH7 : (1 <= ((@Znth Z) (((@Znth Z) (i) (input) (0))) (positions) (0)))) (PreH8 : (((@Znth Z) (((@Znth Z) (i) (input) (0))) (positions) (0)) <= n)) (PreH9 : (n <= INT_MAX)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i >= 0)) (PreH12 : (0 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Zlength Z) (input)) = n)) (PreH15 : (((@Zlength Z) (sorted)) = n)) (PreH16 : (((@Zlength Z) (positions)) = 100)) (PreH17 : (((@Zlength Z) (bucket_ends)) = 100)) (PreH18 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH19 : ((-1) <= i)) (PreH20 : (i < n)) (PreH21 : ((@Forall Z) (Z.le (0)) input )) (PreH22 : ((@Forall Z) (Z.gt (100)) input )) (PreH23 : ((@Forall Z) (Z.le (0)) sorted )) (PreH24 : ((@Forall Z) (Z.gt (100)) sorted )) (PreH25 : ((@Forall Z) (Z.le (0)) positions )) (PreH26 : ((@Forall Z) (Z.ge (n)) positions )) (PreH27 : ((i >= 0) -> (1 <= (Znth (Znth i input 0) positions 0)))) (PreH28 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) ((@sublist (@option Z)) (n) (100) (output_mixed)) )) (PreH29 : (CountingPlacementProgress input positions bucket_ends output_mixed sorted i )),
  (IntArray.mixed_full ( &( "output" ) ) 100 ((@replace_Znth (@option Z)) ((Znth ((@Znth Z) (i) (input) (0)) ((@replace_Znth Z) (((@Znth Z) (i) (input) (0))) (((Znth ((@Znth Z) (i) (input) (0)) positions 0) - 1 )) (positions)) 0)) (((@Some Z) (((@Znth Z) (i) (input) (0))))) (output_mixed)) )
  **  (IntArray.full ( &( "count" ) ) 100 ((@replace_Znth Z) (((@Znth Z) (i) (input) (0))) (((Znth ((@Znth Z) (i) (input) (0)) positions 0) - 1 )) (positions)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full a n input )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition sort_safety_wit_24 :=
forall (input: (@list Z)) (a: Z) (n: Z) (positions: (@list Z)) (bucket_ends: (@list Z)) (output_mixed: (@list (@option Z))) (sorted: (@list Z)) (i: Z)  (PreH1 : (0 <= ((@Znth Z) (((@Znth Z) (i) (input) (0))) (((@replace_Znth Z) (((@Znth Z) (i) (input) (0))) ((((@Znth Z) (((@Znth Z) (i) (input) (0))) (positions) (0)) - 1 )) (positions))) (0)))) (PreH2 : (((@Znth Z) (((@Znth Z) (i) (input) (0))) (((@replace_Znth Z) (((@Znth Z) (i) (input) (0))) ((((@Znth Z) (((@Znth Z) (i) (input) (0))) (positions) (0)) - 1 )) (positions))) (0)) < 100)) (PreH3 : (i <= INT_MAX)) (PreH4 : (i >= INT_MIN)) (PreH5 : (0 <= ((@Znth Z) (i) (input) (0)))) (PreH6 : (((@Znth Z) (i) (input) (0)) < 100)) (PreH7 : (1 <= ((@Znth Z) (((@Znth Z) (i) (input) (0))) (positions) (0)))) (PreH8 : (((@Znth Z) (((@Znth Z) (i) (input) (0))) (positions) (0)) <= n)) (PreH9 : (n <= INT_MAX)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i >= 0)) (PreH12 : (0 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Zlength Z) (input)) = n)) (PreH15 : (((@Zlength Z) (sorted)) = n)) (PreH16 : (((@Zlength Z) (positions)) = 100)) (PreH17 : (((@Zlength Z) (bucket_ends)) = 100)) (PreH18 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH19 : ((-1) <= i)) (PreH20 : (i < n)) (PreH21 : ((@Forall Z) (Z.le (0)) input )) (PreH22 : ((@Forall Z) (Z.gt (100)) input )) (PreH23 : ((@Forall Z) (Z.le (0)) sorted )) (PreH24 : ((@Forall Z) (Z.gt (100)) sorted )) (PreH25 : ((@Forall Z) (Z.le (0)) positions )) (PreH26 : ((@Forall Z) (Z.ge (n)) positions )) (PreH27 : ((i >= 0) -> (1 <= (Znth (Znth i input 0) positions 0)))) (PreH28 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) ((@sublist (@option Z)) (n) (100) (output_mixed)) )) (PreH29 : (CountingPlacementProgress input positions bucket_ends output_mixed sorted i )),
  (IntArray.mixed_full ( &( "output" ) ) 100 ((@replace_Znth (@option Z)) ((Znth ((@Znth Z) (i) (input) (0)) ((@replace_Znth Z) (((@Znth Z) (i) (input) (0))) (((Znth ((@Znth Z) (i) (input) (0)) positions 0) - 1 )) (positions)) 0)) (((@Some Z) (((@Znth Z) (i) (input) (0))))) (output_mixed)) )
  **  (IntArray.full ( &( "count" ) ) 100 ((@replace_Znth Z) (((@Znth Z) (i) (input) (0))) (((Znth ((@Znth Z) (i) (input) (0)) positions 0) - 1 )) (positions)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full a n input )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_safety_wit_25 :=
forall (input: (@list Z)) (a: Z) (n: Z) (positions: (@list Z)) (bucket_ends: (@list Z)) (output_mixed: (@list (@option Z))) (sorted: (@list Z)) (i: Z)  (PreH1 : (i < 0)) (PreH2 : (0 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (((@Zlength Z) (positions)) = 100)) (PreH7 : (((@Zlength Z) (bucket_ends)) = 100)) (PreH8 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH9 : ((-1) <= i)) (PreH10 : (i < n)) (PreH11 : ((@Forall Z) (Z.le (0)) input )) (PreH12 : ((@Forall Z) (Z.gt (100)) input )) (PreH13 : ((@Forall Z) (Z.le (0)) sorted )) (PreH14 : ((@Forall Z) (Z.gt (100)) sorted )) (PreH15 : ((@Forall Z) (Z.le (0)) positions )) (PreH16 : ((@Forall Z) (Z.ge (n)) positions )) (PreH17 : ((i >= 0) -> (1 <= (Znth (Znth i input 0) positions 0)))) (PreH18 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) ((@sublist (@option Z)) (n) (100) (output_mixed)) )) (PreH19 : (CountingPlacementProgress input positions bucket_ends output_mixed sorted i )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full a n input )
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed )
  **  (IntArray.full ( &( "count" ) ) 100 positions )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition sort_safety_wit_26 :=
forall (input: (@list Z)) (a: Z) (n: Z) (sorted: (@list Z)) (live: (@list Z)) (bucket_starts: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (((@Zlength Z) (live)) = n)) (PreH7 : (((@Zlength Z) (bucket_starts)) = 100)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : ((@Forall Z) (Z.le (0)) sorted )) (PreH11 : ((@Forall Z) (Z.gt (100)) sorted )) (PreH12 : (CountingSorted input sorted )) (PreH13 : (CountingCopyProgress input sorted live i )),
  (IntArray.full a n ((@replace_Znth Z) (i) ((Znth (i - 0 ) sorted 0)) (live)) )
  **  (IntArray.seg ( &( "output" ) ) 0 n sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_seg ( &( "output" ) ) n 100 )
  **  (IntArray.full ( &( "count" ) ) 100 bucket_starts )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition sort_safety_wit_27 :=
forall (input: (@list Z)) (a: Z) (n: Z) (sorted: (@list Z)) (live: (@list Z)) (bucket_starts: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (((@Zlength Z) (live)) = n)) (PreH7 : (((@Zlength Z) (bucket_starts)) = 100)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : ((@Forall Z) (Z.le (0)) sorted )) (PreH11 : ((@Forall Z) (Z.gt (100)) sorted )) (PreH12 : (CountingSorted input sorted )) (PreH13 : (CountingCopyProgress input sorted live i )),
  (IntArray.full a n ((@replace_Znth Z) (i) ((Znth (i - 0 ) sorted 0)) (live)) )
  **  (IntArray.seg ( &( "output" ) ) 0 n sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_seg ( &( "output" ) ) n 100 )
  **  (IntArray.full ( &( "count" ) ) 100 bucket_starts )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_entail_wit_1 :=
(
forall (input: (@list Z)) (a: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= 100)) (PreH3 : (((@Zlength Z) (input)) = n)) (PreH4 : ((@Forall Z) (Z.le (0)) input )) (PreH5 : ((@Forall Z) (Z.gt (100)) input )),
  (IntArray.undef_full ( &( "output" ) ) 100 )
  **  (IntArray.undef_full ( &( "count" ) ) 100 )
  **  (IntArray.full a n input )
|--
  EX (output_mixed: (@list (@option Z)))  (count_mixed: (@list (@option Z))) ,
  “ (0 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (((@Zlength (@option Z)) (output_mixed)) = 100) ”
  &&  “ (((@Zlength (@option Z)) (count_mixed)) = 100) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 100) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.gt (100)) input ) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed ) ”
  &&  “ (CountingZeroedPrefix count_mixed 0 ) ”
  &&  (IntArray.full a n input )
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed )
  **  (IntArray.mixed_full ( &( "count" ) ) 100 count_mixed )
) \/
(
forall (input: (@list Z)) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= 100)) (PreH3 : (((@Zlength Z) (input)) = n)) (PreH4 : ((@Forall Z) (Z.le (0)) input )) (PreH5 : ((@Forall Z) (Z.gt (100)) input )),
  (IntArray.undef_full ( &( "output" ) ) 100 )
  **  (IntArray.undef_full ( &( "count" ) ) 100 )
|--
  EX (output_mixed: (@list (@option Z)))  (count_mixed: (@list (@option Z))) ,
  “ (0 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (((@Zlength (@option Z)) (output_mixed)) = 100) ”
  &&  “ (((@Zlength (@option Z)) (count_mixed)) = 100) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 100) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.gt (100)) input ) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed ) ”
  &&  “ (CountingZeroedPrefix count_mixed 0 ) ”
  &&  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed )
  **  (IntArray.mixed_full ( &( "count" ) ) 100 count_mixed )
).

Definition sort_entail_wit_2 :=
(
forall (input: (@list Z)) (a: Z) (n: Z) (output_mixed: (@list (@option Z))) (count_mixed: (@list (@option Z))) (value: Z)  (PreH1 : (value < 100)) (PreH2 : (0 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH6 : (((@Zlength (@option Z)) (count_mixed)) = 100)) (PreH7 : (0 <= value)) (PreH8 : (value <= 100)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.gt (100)) input )) (PreH11 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed )) (PreH12 : (CountingZeroedPrefix count_mixed value )),
  (IntArray.mixed_full ( &( "count" ) ) 100 ((@replace_Znth (@option Z)) (value) (((@Some Z) (0))) (count_mixed)) )
  **  (IntArray.full a n input )
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed )
|--
  EX (output_mixed_2: (@list (@option Z)))  (count_mixed_2: (@list (@option Z))) ,
  “ (0 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (((@Zlength (@option Z)) (output_mixed_2)) = 100) ”
  &&  “ (((@Zlength (@option Z)) (count_mixed_2)) = 100) ”
  &&  “ (0 <= (value + 1 )) ”
  &&  “ ((value + 1 ) <= 100) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.gt (100)) input ) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed_2 ) ”
  &&  “ (CountingZeroedPrefix count_mixed_2 (value + 1 ) ) ”
  &&  (IntArray.full a n input )
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed_2 )
  **  (IntArray.mixed_full ( &( "count" ) ) 100 count_mixed_2 )
) \/
(
forall (input: (@list Z)) (n: Z) (output_mixed: (@list (@option Z))) (count_mixed: (@list (@option Z))) (value: Z)  (PreH1 : (value < 100)) (PreH2 : (0 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH6 : (((@Zlength (@option Z)) (count_mixed)) = 100)) (PreH7 : (0 <= value)) (PreH8 : (value <= 100)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.gt (100)) input )) (PreH11 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed )) (PreH12 : (CountingZeroedPrefix count_mixed value )),
  TT && emp 
|--
  “ (CountingZeroedPrefix ((@replace_Znth (@option Z)) (value) (((@Some Z) (0))) (count_mixed)) (value + 1 ) ) ”
  &&  “ (((@Zlength (@option Z)) (((@replace_Znth (@option Z)) (value) (((@Some Z) (0))) (count_mixed)))) = 100) ”
  &&  emp
).

Definition sort_entail_wit_2_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (output_mixed: (@list (@option Z))) (count_mixed: (@list (@option Z))) (value: Z)  (PreH1 : (value < 100)) (PreH2 : (0 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH6 : (((@Zlength (@option Z)) (count_mixed)) = 100)) (PreH7 : (0 <= value)) (PreH8 : (value <= 100)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.gt (100)) input )) (PreH11 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed )) (PreH12 : (CountingZeroedPrefix count_mixed value )),
  (CountingZeroedPrefix ((@replace_Znth (@option Z)) (value) (((@Some Z) (0))) (count_mixed)) (value + 1 ) )
.

Definition sort_entail_wit_2_split_goal_2 :=
forall (input: (@list Z)) (n: Z) (output_mixed: (@list (@option Z))) (count_mixed: (@list (@option Z))) (value: Z)  (PreH1 : (value < 100)) (PreH2 : (0 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH6 : (((@Zlength (@option Z)) (count_mixed)) = 100)) (PreH7 : (0 <= value)) (PreH8 : (value <= 100)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.gt (100)) input )) (PreH11 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed )) (PreH12 : (CountingZeroedPrefix count_mixed value )),
  (((@Zlength (@option Z)) (((@replace_Znth (@option Z)) (value) (((@Some Z) (0))) (count_mixed)))) = 100)
.

Definition sort_entail_wit_3 :=
(
forall (input: (@list Z)) (a: Z) (n: Z) (output_mixed: (@list (@option Z))) (count_mixed: (@list (@option Z))) (value: Z)  (PreH1 : (value >= 100)) (PreH2 : (0 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH6 : (((@Zlength (@option Z)) (count_mixed)) = 100)) (PreH7 : (0 <= value)) (PreH8 : (value <= 100)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.gt (100)) input )) (PreH11 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed )) (PreH12 : (CountingZeroedPrefix count_mixed value )),
  (IntArray.full a n input )
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed )
  **  (IntArray.mixed_full ( &( "count" ) ) 100 count_mixed )
|--
  EX (output_mixed_2: (@list (@option Z)))  (counts: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (((@Zlength (@option Z)) (output_mixed_2)) = 100) ”
  &&  “ (((@Zlength Z) (counts)) = 100) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.gt (100)) input ) ”
  &&  “ ((@Forall Z) (Z.le (0)) counts ) ”
  &&  “ ((@Forall Z) (Z.ge (0)) counts ) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed_2 ) ”
  &&  “ (CountingHistogramPrefix input counts 0 ) ”
  &&  (IntArray.full a n input )
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed_2 )
  **  (IntArray.full ( &( "count" ) ) 100 counts )
) \/
(
forall (input: (@list Z)) (n: Z) (output_mixed: (@list (@option Z))) (count_mixed: (@list (@option Z))) (value: Z)  (PreH1 : (value >= 100)) (PreH2 : (0 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH6 : (((@Zlength (@option Z)) (count_mixed)) = 100)) (PreH7 : (0 <= value)) (PreH8 : (value <= 100)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.gt (100)) input )) (PreH11 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed )) (PreH12 : (CountingZeroedPrefix count_mixed value )),
  (IntArray.mixed_full ( &( "count" ) ) 100 count_mixed )
|--
  EX (counts: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (((@Zlength (@option Z)) (output_mixed)) = 100) ”
  &&  “ (((@Zlength Z) (counts)) = 100) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.gt (100)) input ) ”
  &&  “ ((@Forall Z) (Z.le (0)) counts ) ”
  &&  “ ((@Forall Z) (Z.ge (0)) counts ) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed ) ”
  &&  “ (CountingHistogramPrefix input counts 0 ) ”
  &&  (IntArray.full ( &( "count" ) ) 100 counts )
).

Definition sort_entail_wit_4 :=
(
forall (input: (@list Z)) (a: Z) (n: Z) (counts: (@list Z)) (output_mixed: (@list (@option Z))) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH6 : (((@Zlength Z) (counts)) = 100)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.gt (100)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) counts )) (PreH12 : ((@Forall Z) (Z.ge (i)) counts )) (PreH13 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed )) (PreH14 : (CountingHistogramPrefix input counts i )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full a n input )
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed )
  **  (IntArray.full ( &( "count" ) ) 100 counts )
|--
  “ (0 <= (Znth i input 0)) ”
  &&  “ ((Znth i input 0) < 100) ”
  &&  “ (0 <= (Znth (Znth i input 0) counts 0)) ”
  &&  “ ((Znth (Znth i input 0) counts 0) < 100) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (i < n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (((@Zlength (@option Z)) (output_mixed)) = 100) ”
  &&  “ (((@Zlength Z) (counts)) = 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.gt (100)) input ) ”
  &&  “ ((@Forall Z) (Z.le (0)) counts ) ”
  &&  “ ((@Forall Z) (Z.ge (i)) counts ) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed ) ”
  &&  “ (CountingHistogramPrefix input counts i ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full a n input )
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed )
  **  (IntArray.full ( &( "count" ) ) 100 counts )
) \/
(
forall (input: (@list Z)) (n: Z) (counts: (@list Z)) (output_mixed: (@list (@option Z))) (i: Z)  (PreH1 : (i <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (i >= INT_MIN)) (PreH4 : (n >= INT_MIN)) (PreH5 : (i < n)) (PreH6 : (0 <= n)) (PreH7 : (n <= 100)) (PreH8 : (((@Zlength Z) (input)) = n)) (PreH9 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH10 : (((@Zlength Z) (counts)) = 100)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : ((@Forall Z) (Z.le (0)) input )) (PreH14 : ((@Forall Z) (Z.gt (100)) input )) (PreH15 : ((@Forall Z) (Z.le (0)) counts )) (PreH16 : ((@Forall Z) (Z.ge (i)) counts )) (PreH17 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed )) (PreH18 : (CountingHistogramPrefix input counts i )),
  TT && emp 
|--
  “ ((Znth (Znth i input 0) counts 0) < 100) ”
  &&  “ (0 <= (Znth (Znth i input 0) counts 0)) ”
  &&  “ ((Znth i input 0) < 100) ”
  &&  “ (0 <= (Znth i input 0)) ”
  &&  emp
).

Definition sort_entail_wit_4_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (counts: (@list Z)) (output_mixed: (@list (@option Z))) (i: Z)  (PreH1 : (i <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (i >= INT_MIN)) (PreH4 : (n >= INT_MIN)) (PreH5 : (i < n)) (PreH6 : (0 <= n)) (PreH7 : (n <= 100)) (PreH8 : (((@Zlength Z) (input)) = n)) (PreH9 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH10 : (((@Zlength Z) (counts)) = 100)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : ((@Forall Z) (Z.le (0)) input )) (PreH14 : ((@Forall Z) (Z.gt (100)) input )) (PreH15 : ((@Forall Z) (Z.le (0)) counts )) (PreH16 : ((@Forall Z) (Z.ge (i)) counts )) (PreH17 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed )) (PreH18 : (CountingHistogramPrefix input counts i )),
  ((Znth (Znth i input 0) counts 0) < 100)
.

Definition sort_entail_wit_4_split_goal_2 :=
forall (input: (@list Z)) (n: Z) (counts: (@list Z)) (output_mixed: (@list (@option Z))) (i: Z)  (PreH1 : (i <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (i >= INT_MIN)) (PreH4 : (n >= INT_MIN)) (PreH5 : (i < n)) (PreH6 : (0 <= n)) (PreH7 : (n <= 100)) (PreH8 : (((@Zlength Z) (input)) = n)) (PreH9 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH10 : (((@Zlength Z) (counts)) = 100)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : ((@Forall Z) (Z.le (0)) input )) (PreH14 : ((@Forall Z) (Z.gt (100)) input )) (PreH15 : ((@Forall Z) (Z.le (0)) counts )) (PreH16 : ((@Forall Z) (Z.ge (i)) counts )) (PreH17 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed )) (PreH18 : (CountingHistogramPrefix input counts i )),
  (0 <= (Znth (Znth i input 0) counts 0))
.

Definition sort_entail_wit_4_split_goal_3 :=
forall (input: (@list Z)) (n: Z) (counts: (@list Z)) (output_mixed: (@list (@option Z))) (i: Z)  (PreH1 : (i <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (i >= INT_MIN)) (PreH4 : (n >= INT_MIN)) (PreH5 : (i < n)) (PreH6 : (0 <= n)) (PreH7 : (n <= 100)) (PreH8 : (((@Zlength Z) (input)) = n)) (PreH9 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH10 : (((@Zlength Z) (counts)) = 100)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : ((@Forall Z) (Z.le (0)) input )) (PreH14 : ((@Forall Z) (Z.gt (100)) input )) (PreH15 : ((@Forall Z) (Z.le (0)) counts )) (PreH16 : ((@Forall Z) (Z.ge (i)) counts )) (PreH17 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed )) (PreH18 : (CountingHistogramPrefix input counts i )),
  ((Znth i input 0) < 100)
.

Definition sort_entail_wit_4_split_goal_4 :=
forall (input: (@list Z)) (n: Z) (counts: (@list Z)) (output_mixed: (@list (@option Z))) (i: Z)  (PreH1 : (i <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (i >= INT_MIN)) (PreH4 : (n >= INT_MIN)) (PreH5 : (i < n)) (PreH6 : (0 <= n)) (PreH7 : (n <= 100)) (PreH8 : (((@Zlength Z) (input)) = n)) (PreH9 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH10 : (((@Zlength Z) (counts)) = 100)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : ((@Forall Z) (Z.le (0)) input )) (PreH14 : ((@Forall Z) (Z.gt (100)) input )) (PreH15 : ((@Forall Z) (Z.le (0)) counts )) (PreH16 : ((@Forall Z) (Z.ge (i)) counts )) (PreH17 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed )) (PreH18 : (CountingHistogramPrefix input counts i )),
  (0 <= (Znth i input 0))
.

Definition sort_entail_wit_5 :=
(
forall (input: (@list Z)) (a: Z) (n: Z) (counts: (@list Z)) (output_mixed: (@list (@option Z))) (i: Z)  (PreH1 : (0 <= (Znth i input 0))) (PreH2 : ((Znth i input 0) < 100)) (PreH3 : (0 <= (Znth (Znth i input 0) counts 0))) (PreH4 : ((Znth (Znth i input 0) counts 0) < 100)) (PreH5 : (n <= INT_MAX)) (PreH6 : (n >= INT_MIN)) (PreH7 : (i < n)) (PreH8 : (0 <= n)) (PreH9 : (n <= 100)) (PreH10 : (((@Zlength Z) (input)) = n)) (PreH11 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH12 : (((@Zlength Z) (counts)) = 100)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : ((@Forall Z) (Z.le (0)) input )) (PreH16 : ((@Forall Z) (Z.gt (100)) input )) (PreH17 : ((@Forall Z) (Z.le (0)) counts )) (PreH18 : ((@Forall Z) (Z.ge (i)) counts )) (PreH19 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed )) (PreH20 : (CountingHistogramPrefix input counts i )),
  (IntArray.full ( &( "count" ) ) 100 ((@replace_Znth Z) ((Znth i input 0)) (((Znth (Znth i input 0) counts 0) + 1 )) (counts)) )
  **  (IntArray.full a n input )
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed )
|--
  EX (output_mixed_2: (@list (@option Z)))  (counts_2: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (((@Zlength (@option Z)) (output_mixed_2)) = 100) ”
  &&  “ (((@Zlength Z) (counts_2)) = 100) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.gt (100)) input ) ”
  &&  “ ((@Forall Z) (Z.le (0)) counts_2 ) ”
  &&  “ ((@Forall Z) (Z.ge ((i + 1 ))) counts_2 ) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed_2 ) ”
  &&  “ (CountingHistogramPrefix input counts_2 (i + 1 ) ) ”
  &&  (IntArray.full a n input )
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed_2 )
  **  (IntArray.full ( &( "count" ) ) 100 counts_2 )
) \/
(
forall (input: (@list Z)) (n: Z) (counts: (@list Z)) (output_mixed: (@list (@option Z))) (i: Z)  (PreH1 : (0 <= (Znth i input 0))) (PreH2 : ((Znth i input 0) < 100)) (PreH3 : (0 <= (Znth (Znth i input 0) counts 0))) (PreH4 : ((Znth (Znth i input 0) counts 0) < 100)) (PreH5 : (n <= INT_MAX)) (PreH6 : (n >= INT_MIN)) (PreH7 : (i < n)) (PreH8 : (0 <= n)) (PreH9 : (n <= 100)) (PreH10 : (((@Zlength Z) (input)) = n)) (PreH11 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH12 : (((@Zlength Z) (counts)) = 100)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : ((@Forall Z) (Z.le (0)) input )) (PreH16 : ((@Forall Z) (Z.gt (100)) input )) (PreH17 : ((@Forall Z) (Z.le (0)) counts )) (PreH18 : ((@Forall Z) (Z.ge (i)) counts )) (PreH19 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed )) (PreH20 : (CountingHistogramPrefix input counts i )),
  TT && emp 
|--
  “ (CountingHistogramPrefix input ((@replace_Znth Z) ((Znth i input 0)) (((Znth (Znth i input 0) counts 0) + 1 )) (counts)) (i + 1 ) ) ”
  &&  “ ((@Forall Z) (Z.ge ((i + 1 ))) ((@replace_Znth Z) ((Znth i input 0)) (((Znth (Znth i input 0) counts 0) + 1 )) (counts)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@replace_Znth Z) ((Znth i input 0)) (((Znth (Znth i input 0) counts 0) + 1 )) (counts)) ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) ((Znth i input 0)) (((Znth (Znth i input 0) counts 0) + 1 )) (counts)))) = 100) ”
  &&  emp
).

Definition sort_entail_wit_5_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (counts: (@list Z)) (output_mixed: (@list (@option Z))) (i: Z)  (PreH1 : (0 <= (Znth i input 0))) (PreH2 : ((Znth i input 0) < 100)) (PreH3 : (0 <= (Znth (Znth i input 0) counts 0))) (PreH4 : ((Znth (Znth i input 0) counts 0) < 100)) (PreH5 : (n <= INT_MAX)) (PreH6 : (n >= INT_MIN)) (PreH7 : (i < n)) (PreH8 : (0 <= n)) (PreH9 : (n <= 100)) (PreH10 : (((@Zlength Z) (input)) = n)) (PreH11 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH12 : (((@Zlength Z) (counts)) = 100)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : ((@Forall Z) (Z.le (0)) input )) (PreH16 : ((@Forall Z) (Z.gt (100)) input )) (PreH17 : ((@Forall Z) (Z.le (0)) counts )) (PreH18 : ((@Forall Z) (Z.ge (i)) counts )) (PreH19 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed )) (PreH20 : (CountingHistogramPrefix input counts i )),
  (CountingHistogramPrefix input ((@replace_Znth Z) ((Znth i input 0)) (((Znth (Znth i input 0) counts 0) + 1 )) (counts)) (i + 1 ) )
.

Definition sort_entail_wit_5_split_goal_2 :=
forall (input: (@list Z)) (n: Z) (counts: (@list Z)) (output_mixed: (@list (@option Z))) (i: Z)  (PreH1 : (0 <= (Znth i input 0))) (PreH2 : ((Znth i input 0) < 100)) (PreH3 : (0 <= (Znth (Znth i input 0) counts 0))) (PreH4 : ((Znth (Znth i input 0) counts 0) < 100)) (PreH5 : (n <= INT_MAX)) (PreH6 : (n >= INT_MIN)) (PreH7 : (i < n)) (PreH8 : (0 <= n)) (PreH9 : (n <= 100)) (PreH10 : (((@Zlength Z) (input)) = n)) (PreH11 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH12 : (((@Zlength Z) (counts)) = 100)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : ((@Forall Z) (Z.le (0)) input )) (PreH16 : ((@Forall Z) (Z.gt (100)) input )) (PreH17 : ((@Forall Z) (Z.le (0)) counts )) (PreH18 : ((@Forall Z) (Z.ge (i)) counts )) (PreH19 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed )) (PreH20 : (CountingHistogramPrefix input counts i )),
  ((@Forall Z) (Z.ge ((i + 1 ))) ((@replace_Znth Z) ((Znth i input 0)) (((Znth (Znth i input 0) counts 0) + 1 )) (counts)) )
.

Definition sort_entail_wit_5_split_goal_3 :=
forall (input: (@list Z)) (n: Z) (counts: (@list Z)) (output_mixed: (@list (@option Z))) (i: Z)  (PreH1 : (0 <= (Znth i input 0))) (PreH2 : ((Znth i input 0) < 100)) (PreH3 : (0 <= (Znth (Znth i input 0) counts 0))) (PreH4 : ((Znth (Znth i input 0) counts 0) < 100)) (PreH5 : (n <= INT_MAX)) (PreH6 : (n >= INT_MIN)) (PreH7 : (i < n)) (PreH8 : (0 <= n)) (PreH9 : (n <= 100)) (PreH10 : (((@Zlength Z) (input)) = n)) (PreH11 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH12 : (((@Zlength Z) (counts)) = 100)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : ((@Forall Z) (Z.le (0)) input )) (PreH16 : ((@Forall Z) (Z.gt (100)) input )) (PreH17 : ((@Forall Z) (Z.le (0)) counts )) (PreH18 : ((@Forall Z) (Z.ge (i)) counts )) (PreH19 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed )) (PreH20 : (CountingHistogramPrefix input counts i )),
  ((@Forall Z) (Z.le (0)) ((@replace_Znth Z) ((Znth i input 0)) (((Znth (Znth i input 0) counts 0) + 1 )) (counts)) )
.

Definition sort_entail_wit_5_split_goal_4 :=
forall (input: (@list Z)) (n: Z) (counts: (@list Z)) (output_mixed: (@list (@option Z))) (i: Z)  (PreH1 : (0 <= (Znth i input 0))) (PreH2 : ((Znth i input 0) < 100)) (PreH3 : (0 <= (Znth (Znth i input 0) counts 0))) (PreH4 : ((Znth (Znth i input 0) counts 0) < 100)) (PreH5 : (n <= INT_MAX)) (PreH6 : (n >= INT_MIN)) (PreH7 : (i < n)) (PreH8 : (0 <= n)) (PreH9 : (n <= 100)) (PreH10 : (((@Zlength Z) (input)) = n)) (PreH11 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH12 : (((@Zlength Z) (counts)) = 100)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : ((@Forall Z) (Z.le (0)) input )) (PreH16 : ((@Forall Z) (Z.gt (100)) input )) (PreH17 : ((@Forall Z) (Z.le (0)) counts )) (PreH18 : ((@Forall Z) (Z.ge (i)) counts )) (PreH19 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed )) (PreH20 : (CountingHistogramPrefix input counts i )),
  (((@Zlength Z) (((@replace_Znth Z) ((Znth i input 0)) (((Znth (Znth i input 0) counts 0) + 1 )) (counts)))) = 100)
.

Definition sort_entail_wit_6 :=
(
forall (input: (@list Z)) (a: Z) (n: Z) (output_mixed: (@list (@option Z))) (counts: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH6 : (((@Zlength Z) (counts)) = 100)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.gt (100)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) counts )) (PreH12 : ((@Forall Z) (Z.ge (i)) counts )) (PreH13 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed )) (PreH14 : (CountingHistogramPrefix input counts i )),
  (IntArray.full a n input )
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed )
  **  (IntArray.full ( &( "count" ) ) 100 counts )
|--
  EX (output_mixed_2: (@list (@option Z)))  (positions: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (((@Zlength (@option Z)) (output_mixed_2)) = 100) ”
  &&  “ (((@Zlength Z) (positions)) = 100) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= 100) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.gt (100)) input ) ”
  &&  “ ((@Forall Z) (Z.le (0)) positions ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) positions ) ”
  &&  “ ((1 < 100) -> (((Znth 1 positions 0) + (Znth (1 - 1 ) positions 0) ) <= n)) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed_2 ) ”
  &&  “ (CountingCumulativeState input positions 1 ) ”
  &&  (IntArray.full a n input )
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed_2 )
  **  (IntArray.full ( &( "count" ) ) 100 positions )
) \/
(
forall (input: (@list Z)) (n: Z) (output_mixed: (@list (@option Z))) (counts: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH6 : (((@Zlength Z) (counts)) = 100)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.gt (100)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) counts )) (PreH12 : ((@Forall Z) (Z.ge (i)) counts )) (PreH13 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed )) (PreH14 : (CountingHistogramPrefix input counts i )),
  TT && emp 
|--
  “ (CountingCumulativeState input counts 1 ) ”
  &&  “ ((1 < 100) -> (((Znth 1 counts 0) + (Znth (1 - 1 ) counts 0) ) <= n)) ”
  &&  “ ((@Forall Z) (Z.ge (n)) counts ) ”
  &&  emp
).

Definition sort_entail_wit_6_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (output_mixed: (@list (@option Z))) (counts: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH6 : (((@Zlength Z) (counts)) = 100)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.gt (100)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) counts )) (PreH12 : ((@Forall Z) (Z.ge (i)) counts )) (PreH13 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed )) (PreH14 : (CountingHistogramPrefix input counts i )),
  (CountingCumulativeState input counts 1 )
.

Definition sort_entail_wit_6_split_goal_2 :=
forall (input: (@list Z)) (n: Z) (output_mixed: (@list (@option Z))) (counts: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH6 : (((@Zlength Z) (counts)) = 100)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.gt (100)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) counts )) (PreH12 : ((@Forall Z) (Z.ge (i)) counts )) (PreH13 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed )) (PreH14 : (CountingHistogramPrefix input counts i )),
  ((1 < 100) -> (((Znth 1 counts 0) + (Znth (1 - 1 ) counts 0) ) <= n))
.

Definition sort_entail_wit_6_split_goal_3 :=
forall (input: (@list Z)) (n: Z) (output_mixed: (@list (@option Z))) (counts: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH6 : (((@Zlength Z) (counts)) = 100)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.gt (100)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) counts )) (PreH12 : ((@Forall Z) (Z.ge (i)) counts )) (PreH13 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed )) (PreH14 : (CountingHistogramPrefix input counts i )),
  ((@Forall Z) (Z.ge (n)) counts )
.

Definition sort_entail_wit_7 :=
(
forall (input: (@list Z)) (a: Z) (n: Z) (output_mixed: (@list (@option Z))) (positions: (@list Z)) (value: Z)  (PreH1 : (value < 100)) (PreH2 : (0 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH6 : (((@Zlength Z) (positions)) = 100)) (PreH7 : (1 <= value)) (PreH8 : (value <= 100)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.gt (100)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) positions )) (PreH12 : ((@Forall Z) (Z.ge (n)) positions )) (PreH13 : ((value < 100) -> (((Znth value positions 0) + (Znth (value - 1 ) positions 0) ) <= n))) (PreH14 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed )) (PreH15 : (CountingCumulativeState input positions value )),
  (IntArray.full ( &( "count" ) ) 100 ((@replace_Znth Z) (value) (((Znth value positions 0) + (Znth (value - 1 ) positions 0) )) (positions)) )
  **  (IntArray.full a n input )
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed )
|--
  EX (output_mixed_2: (@list (@option Z)))  (positions_2: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (((@Zlength (@option Z)) (output_mixed_2)) = 100) ”
  &&  “ (((@Zlength Z) (positions_2)) = 100) ”
  &&  “ (1 <= (value + 1 )) ”
  &&  “ ((value + 1 ) <= 100) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.gt (100)) input ) ”
  &&  “ ((@Forall Z) (Z.le (0)) positions_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) positions_2 ) ”
  &&  “ (((value + 1 ) < 100) -> (((Znth (value + 1 ) positions_2 0) + (Znth ((value + 1 ) - 1 ) positions_2 0) ) <= n)) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed_2 ) ”
  &&  “ (CountingCumulativeState input positions_2 (value + 1 ) ) ”
  &&  (IntArray.full a n input )
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed_2 )
  **  (IntArray.full ( &( "count" ) ) 100 positions_2 )
) \/
(
forall (input: (@list Z)) (n: Z) (output_mixed: (@list (@option Z))) (positions: (@list Z)) (value: Z)  (PreH1 : (value < 100)) (PreH2 : (0 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH6 : (((@Zlength Z) (positions)) = 100)) (PreH7 : (1 <= value)) (PreH8 : (value <= 100)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.gt (100)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) positions )) (PreH12 : ((@Forall Z) (Z.ge (n)) positions )) (PreH13 : ((value < 100) -> (((Znth value positions 0) + (Znth (value - 1 ) positions 0) ) <= n))) (PreH14 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed )) (PreH15 : (CountingCumulativeState input positions value )),
  TT && emp 
|--
  “ (CountingCumulativeState input ((@replace_Znth Z) (value) (((Znth value positions 0) + (Znth (value - 1 ) positions 0) )) (positions)) (value + 1 ) ) ”
  &&  “ (((value + 1 ) < 100) -> (((Znth (value + 1 ) ((@replace_Znth Z) (value) (((Znth value positions 0) + (Znth (value - 1 ) positions 0) )) (positions)) 0) + (Znth ((value + 1 ) - 1 ) ((@replace_Znth Z) (value) (((Znth value positions 0) + (Znth (value - 1 ) positions 0) )) (positions)) 0) ) <= n)) ”
  &&  “ ((@Forall Z) (Z.ge (n)) ((@replace_Znth Z) (value) (((Znth value positions 0) + (Znth (value - 1 ) positions 0) )) (positions)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@replace_Znth Z) (value) (((Znth value positions 0) + (Znth (value - 1 ) positions 0) )) (positions)) ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (value) (((Znth value positions 0) + (Znth (value - 1 ) positions 0) )) (positions)))) = 100) ”
  &&  emp
).

Definition sort_entail_wit_7_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (output_mixed: (@list (@option Z))) (positions: (@list Z)) (value: Z)  (PreH1 : (value < 100)) (PreH2 : (0 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH6 : (((@Zlength Z) (positions)) = 100)) (PreH7 : (1 <= value)) (PreH8 : (value <= 100)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.gt (100)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) positions )) (PreH12 : ((@Forall Z) (Z.ge (n)) positions )) (PreH13 : ((value < 100) -> (((Znth value positions 0) + (Znth (value - 1 ) positions 0) ) <= n))) (PreH14 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed )) (PreH15 : (CountingCumulativeState input positions value )),
  (CountingCumulativeState input ((@replace_Znth Z) (value) (((Znth value positions 0) + (Znth (value - 1 ) positions 0) )) (positions)) (value + 1 ) )
.

Definition sort_entail_wit_7_split_goal_2 :=
forall (input: (@list Z)) (n: Z) (output_mixed: (@list (@option Z))) (positions: (@list Z)) (value: Z)  (PreH1 : (value < 100)) (PreH2 : (0 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH6 : (((@Zlength Z) (positions)) = 100)) (PreH7 : (1 <= value)) (PreH8 : (value <= 100)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.gt (100)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) positions )) (PreH12 : ((@Forall Z) (Z.ge (n)) positions )) (PreH13 : ((value < 100) -> (((Znth value positions 0) + (Znth (value - 1 ) positions 0) ) <= n))) (PreH14 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed )) (PreH15 : (CountingCumulativeState input positions value )),
  (((value + 1 ) < 100) -> (((Znth (value + 1 ) ((@replace_Znth Z) (value) (((Znth value positions 0) + (Znth (value - 1 ) positions 0) )) (positions)) 0) + (Znth ((value + 1 ) - 1 ) ((@replace_Znth Z) (value) (((Znth value positions 0) + (Znth (value - 1 ) positions 0) )) (positions)) 0) ) <= n))
.

Definition sort_entail_wit_7_split_goal_3 :=
forall (input: (@list Z)) (n: Z) (output_mixed: (@list (@option Z))) (positions: (@list Z)) (value: Z)  (PreH1 : (value < 100)) (PreH2 : (0 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH6 : (((@Zlength Z) (positions)) = 100)) (PreH7 : (1 <= value)) (PreH8 : (value <= 100)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.gt (100)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) positions )) (PreH12 : ((@Forall Z) (Z.ge (n)) positions )) (PreH13 : ((value < 100) -> (((Znth value positions 0) + (Znth (value - 1 ) positions 0) ) <= n))) (PreH14 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed )) (PreH15 : (CountingCumulativeState input positions value )),
  ((@Forall Z) (Z.ge (n)) ((@replace_Znth Z) (value) (((Znth value positions 0) + (Znth (value - 1 ) positions 0) )) (positions)) )
.

Definition sort_entail_wit_7_split_goal_4 :=
forall (input: (@list Z)) (n: Z) (output_mixed: (@list (@option Z))) (positions: (@list Z)) (value: Z)  (PreH1 : (value < 100)) (PreH2 : (0 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH6 : (((@Zlength Z) (positions)) = 100)) (PreH7 : (1 <= value)) (PreH8 : (value <= 100)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.gt (100)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) positions )) (PreH12 : ((@Forall Z) (Z.ge (n)) positions )) (PreH13 : ((value < 100) -> (((Znth value positions 0) + (Znth (value - 1 ) positions 0) ) <= n))) (PreH14 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed )) (PreH15 : (CountingCumulativeState input positions value )),
  ((@Forall Z) (Z.le (0)) ((@replace_Znth Z) (value) (((Znth value positions 0) + (Znth (value - 1 ) positions 0) )) (positions)) )
.

Definition sort_entail_wit_7_split_goal_5 :=
forall (input: (@list Z)) (n: Z) (output_mixed: (@list (@option Z))) (positions: (@list Z)) (value: Z)  (PreH1 : (value < 100)) (PreH2 : (0 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH6 : (((@Zlength Z) (positions)) = 100)) (PreH7 : (1 <= value)) (PreH8 : (value <= 100)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.gt (100)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) positions )) (PreH12 : ((@Forall Z) (Z.ge (n)) positions )) (PreH13 : ((value < 100) -> (((Znth value positions 0) + (Znth (value - 1 ) positions 0) ) <= n))) (PreH14 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed )) (PreH15 : (CountingCumulativeState input positions value )),
  (((@Zlength Z) (((@replace_Znth Z) (value) (((Znth value positions 0) + (Znth (value - 1 ) positions 0) )) (positions)))) = 100)
.

Definition sort_entail_wit_8 :=
(
forall (input: (@list Z)) (a: Z) (n: Z) (output_mixed: (@list (@option Z))) (positions: (@list Z)) (value: Z)  (PreH1 : (value >= 100)) (PreH2 : (0 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH6 : (((@Zlength Z) (positions)) = 100)) (PreH7 : (1 <= value)) (PreH8 : (value <= 100)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.gt (100)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) positions )) (PreH12 : ((@Forall Z) (Z.ge (n)) positions )) (PreH13 : ((value < 100) -> (((Znth value positions 0) + (Znth (value - 1 ) positions 0) ) <= n))) (PreH14 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed )) (PreH15 : (CountingCumulativeState input positions value )),
  (IntArray.full a n input )
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed )
  **  (IntArray.full ( &( "count" ) ) 100 positions )
|--
  EX (positions_2: (@list Z))  (bucket_ends: (@list Z))  (output_mixed_2: (@list (@option Z)))  (sorted: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (((@Zlength Z) (positions_2)) = 100) ”
  &&  “ (((@Zlength Z) (bucket_ends)) = 100) ”
  &&  “ (((@Zlength (@option Z)) (output_mixed_2)) = 100) ”
  &&  “ ((-1) <= (n - 1 )) ”
  &&  “ ((n - 1 ) < n) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.gt (100)) input ) ”
  &&  “ ((@Forall Z) (Z.le (0)) sorted ) ”
  &&  “ ((@Forall Z) (Z.gt (100)) sorted ) ”
  &&  “ ((@Forall Z) (Z.le (0)) positions_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) positions_2 ) ”
  &&  “ (((n - 1 ) >= 0) -> (1 <= (Znth (Znth (n - 1 ) input 0) positions_2 0))) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) ((@sublist (@option Z)) (n) (100) (output_mixed_2)) ) ”
  &&  “ (CountingPlacementProgress input positions_2 bucket_ends output_mixed_2 sorted (n - 1 ) ) ”
  &&  (IntArray.full a n input )
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed_2 )
  **  (IntArray.full ( &( "count" ) ) 100 positions_2 )
) \/
(
forall (input: (@list Z)) (n: Z) (output_mixed: (@list (@option Z))) (positions: (@list Z)) (value: Z)  (PreH1 : (value >= 100)) (PreH2 : (0 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH6 : (((@Zlength Z) (positions)) = 100)) (PreH7 : (1 <= value)) (PreH8 : (value <= 100)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.gt (100)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) positions )) (PreH12 : ((@Forall Z) (Z.ge (n)) positions )) (PreH13 : ((value < 100) -> (((Znth value positions 0) + (Znth (value - 1 ) positions 0) ) <= n))) (PreH14 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed )) (PreH15 : (CountingCumulativeState input positions value )),
  TT && emp 
|--
  EX (bucket_ends: (@list Z)) ,
  “ (((@Zlength Z) (bucket_ends)) = 100) ”
  &&  “ ((-1) <= (((@Zlength Z) (input)) - 1 )) ”
  &&  “ ((((@Zlength Z) (input)) - 1 ) < ((@Zlength Z) (input))) ”
  &&  “ (((((@Zlength Z) (input)) - 1 ) >= 0) -> (1 <= (Znth (Znth (((@Zlength Z) (input)) - 1 ) input 0) positions 0))) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) ((@sublist (@option Z)) (((@Zlength Z) (input))) (100) (output_mixed)) ) ”
  &&  “ (CountingPlacementProgress input positions bucket_ends output_mixed input (((@Zlength Z) (input)) - 1 ) ) ”
  &&  emp
).

Definition sort_entail_wit_9 :=
(
forall (input: (@list Z)) (a: Z) (n: Z) (positions: (@list Z)) (bucket_ends: (@list Z)) (output_mixed: (@list (@option Z))) (sorted: (@list Z)) (i: Z)  (PreH1 : (i >= 0)) (PreH2 : (0 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (((@Zlength Z) (positions)) = 100)) (PreH7 : (((@Zlength Z) (bucket_ends)) = 100)) (PreH8 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH9 : ((-1) <= i)) (PreH10 : (i < n)) (PreH11 : ((@Forall Z) (Z.le (0)) input )) (PreH12 : ((@Forall Z) (Z.gt (100)) input )) (PreH13 : ((@Forall Z) (Z.le (0)) sorted )) (PreH14 : ((@Forall Z) (Z.gt (100)) sorted )) (PreH15 : ((@Forall Z) (Z.le (0)) positions )) (PreH16 : ((@Forall Z) (Z.ge (n)) positions )) (PreH17 : ((i >= 0) -> (1 <= (Znth (Znth i input 0) positions 0)))) (PreH18 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) ((@sublist (@option Z)) (n) (100) (output_mixed)) )) (PreH19 : (CountingPlacementProgress input positions bucket_ends output_mixed sorted i )),
  (IntArray.full a n input )
  **  ((( &( "value" ) )) # Int  |-> (Znth i input 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed )
  **  (IntArray.full ( &( "count" ) ) 100 positions )
|--
  “ (0 <= ((@Znth Z) (i) (input) (0))) ”
  &&  “ (((@Znth Z) (i) (input) (0)) < 100) ”
  &&  “ (((@Znth Z) (i) (input) (0)) = ((@Znth Z) (i) (input) (0))) ”
  &&  “ (1 <= ((@Znth Z) (((@Znth Z) (i) (input) (0))) (positions) (0))) ”
  &&  “ (((@Znth Z) (((@Znth Z) (i) (input) (0))) (positions) (0)) <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (i >= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (((@Zlength Z) (positions)) = 100) ”
  &&  “ (((@Zlength Z) (bucket_ends)) = 100) ”
  &&  “ (((@Zlength (@option Z)) (output_mixed)) = 100) ”
  &&  “ ((-1) <= i) ”
  &&  “ (i < n) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.gt (100)) input ) ”
  &&  “ ((@Forall Z) (Z.le (0)) sorted ) ”
  &&  “ ((@Forall Z) (Z.gt (100)) sorted ) ”
  &&  “ ((@Forall Z) (Z.le (0)) positions ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) positions ) ”
  &&  “ ((i >= 0) -> (1 <= (Znth (Znth i input 0) positions 0))) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) ((@sublist (@option Z)) (n) (100) (output_mixed)) ) ”
  &&  “ (CountingPlacementProgress input positions bucket_ends output_mixed sorted i ) ”
  &&  ((( &( "value" ) )) # Int  |-> ((@Znth Z) (i) (input) (0)))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full a n input )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed )
  **  (IntArray.full ( &( "count" ) ) 100 positions )
) \/
(
forall (input: (@list Z)) (n: Z) (positions: (@list Z)) (bucket_ends: (@list Z)) (output_mixed: (@list (@option Z))) (sorted: (@list Z)) (i: Z)  (PreH1 : (i <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : ((Znth i input 0) <= INT_MAX)) (PreH4 : (i >= INT_MIN)) (PreH5 : (n >= INT_MIN)) (PreH6 : ((Znth i input 0) >= INT_MIN)) (PreH7 : (i >= 0)) (PreH8 : (0 <= n)) (PreH9 : (n <= 100)) (PreH10 : (((@Zlength Z) (input)) = n)) (PreH11 : (((@Zlength Z) (sorted)) = n)) (PreH12 : (((@Zlength Z) (positions)) = 100)) (PreH13 : (((@Zlength Z) (bucket_ends)) = 100)) (PreH14 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH15 : ((-1) <= i)) (PreH16 : (i < n)) (PreH17 : ((@Forall Z) (Z.le (0)) input )) (PreH18 : ((@Forall Z) (Z.gt (100)) input )) (PreH19 : ((@Forall Z) (Z.le (0)) sorted )) (PreH20 : ((@Forall Z) (Z.gt (100)) sorted )) (PreH21 : ((@Forall Z) (Z.le (0)) positions )) (PreH22 : ((@Forall Z) (Z.ge (n)) positions )) (PreH23 : ((i >= 0) -> (1 <= (Znth (Znth i input 0) positions 0)))) (PreH24 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) ((@sublist (@option Z)) (n) (100) (output_mixed)) )) (PreH25 : (CountingPlacementProgress input positions bucket_ends output_mixed sorted i )),
  TT && emp 
|--
  “ (((@Znth Z) (((@Znth Z) (i) (input) (0))) (positions) (0)) <= n) ”
  &&  “ (((@Znth Z) (i) (input) (0)) < 100) ”
  &&  “ (0 <= ((@Znth Z) (i) (input) (0))) ”
  &&  emp
).

Definition sort_entail_wit_9_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (positions: (@list Z)) (bucket_ends: (@list Z)) (output_mixed: (@list (@option Z))) (sorted: (@list Z)) (i: Z)  (PreH1 : (i <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : ((Znth i input 0) <= INT_MAX)) (PreH4 : (i >= INT_MIN)) (PreH5 : (n >= INT_MIN)) (PreH6 : ((Znth i input 0) >= INT_MIN)) (PreH7 : (i >= 0)) (PreH8 : (0 <= n)) (PreH9 : (n <= 100)) (PreH10 : (((@Zlength Z) (input)) = n)) (PreH11 : (((@Zlength Z) (sorted)) = n)) (PreH12 : (((@Zlength Z) (positions)) = 100)) (PreH13 : (((@Zlength Z) (bucket_ends)) = 100)) (PreH14 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH15 : ((-1) <= i)) (PreH16 : (i < n)) (PreH17 : ((@Forall Z) (Z.le (0)) input )) (PreH18 : ((@Forall Z) (Z.gt (100)) input )) (PreH19 : ((@Forall Z) (Z.le (0)) sorted )) (PreH20 : ((@Forall Z) (Z.gt (100)) sorted )) (PreH21 : ((@Forall Z) (Z.le (0)) positions )) (PreH22 : ((@Forall Z) (Z.ge (n)) positions )) (PreH23 : ((i >= 0) -> (1 <= (Znth (Znth i input 0) positions 0)))) (PreH24 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) ((@sublist (@option Z)) (n) (100) (output_mixed)) )) (PreH25 : (CountingPlacementProgress input positions bucket_ends output_mixed sorted i )),
  (((@Znth Z) (((@Znth Z) (i) (input) (0))) (positions) (0)) <= n)
.

Definition sort_entail_wit_9_split_goal_2 :=
forall (input: (@list Z)) (n: Z) (positions: (@list Z)) (bucket_ends: (@list Z)) (output_mixed: (@list (@option Z))) (sorted: (@list Z)) (i: Z)  (PreH1 : (i <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : ((Znth i input 0) <= INT_MAX)) (PreH4 : (i >= INT_MIN)) (PreH5 : (n >= INT_MIN)) (PreH6 : ((Znth i input 0) >= INT_MIN)) (PreH7 : (i >= 0)) (PreH8 : (0 <= n)) (PreH9 : (n <= 100)) (PreH10 : (((@Zlength Z) (input)) = n)) (PreH11 : (((@Zlength Z) (sorted)) = n)) (PreH12 : (((@Zlength Z) (positions)) = 100)) (PreH13 : (((@Zlength Z) (bucket_ends)) = 100)) (PreH14 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH15 : ((-1) <= i)) (PreH16 : (i < n)) (PreH17 : ((@Forall Z) (Z.le (0)) input )) (PreH18 : ((@Forall Z) (Z.gt (100)) input )) (PreH19 : ((@Forall Z) (Z.le (0)) sorted )) (PreH20 : ((@Forall Z) (Z.gt (100)) sorted )) (PreH21 : ((@Forall Z) (Z.le (0)) positions )) (PreH22 : ((@Forall Z) (Z.ge (n)) positions )) (PreH23 : ((i >= 0) -> (1 <= (Znth (Znth i input 0) positions 0)))) (PreH24 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) ((@sublist (@option Z)) (n) (100) (output_mixed)) )) (PreH25 : (CountingPlacementProgress input positions bucket_ends output_mixed sorted i )),
  (((@Znth Z) (i) (input) (0)) < 100)
.

Definition sort_entail_wit_9_split_goal_3 :=
forall (input: (@list Z)) (n: Z) (positions: (@list Z)) (bucket_ends: (@list Z)) (output_mixed: (@list (@option Z))) (sorted: (@list Z)) (i: Z)  (PreH1 : (i <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : ((Znth i input 0) <= INT_MAX)) (PreH4 : (i >= INT_MIN)) (PreH5 : (n >= INT_MIN)) (PreH6 : ((Znth i input 0) >= INT_MIN)) (PreH7 : (i >= 0)) (PreH8 : (0 <= n)) (PreH9 : (n <= 100)) (PreH10 : (((@Zlength Z) (input)) = n)) (PreH11 : (((@Zlength Z) (sorted)) = n)) (PreH12 : (((@Zlength Z) (positions)) = 100)) (PreH13 : (((@Zlength Z) (bucket_ends)) = 100)) (PreH14 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH15 : ((-1) <= i)) (PreH16 : (i < n)) (PreH17 : ((@Forall Z) (Z.le (0)) input )) (PreH18 : ((@Forall Z) (Z.gt (100)) input )) (PreH19 : ((@Forall Z) (Z.le (0)) sorted )) (PreH20 : ((@Forall Z) (Z.gt (100)) sorted )) (PreH21 : ((@Forall Z) (Z.le (0)) positions )) (PreH22 : ((@Forall Z) (Z.ge (n)) positions )) (PreH23 : ((i >= 0) -> (1 <= (Znth (Znth i input 0) positions 0)))) (PreH24 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) ((@sublist (@option Z)) (n) (100) (output_mixed)) )) (PreH25 : (CountingPlacementProgress input positions bucket_ends output_mixed sorted i )),
  (0 <= ((@Znth Z) (i) (input) (0)))
.

Definition sort_entail_wit_10 :=
(
forall (input: (@list Z)) (a: Z) (n: Z) (positions: (@list Z)) (bucket_ends: (@list Z)) (output_mixed: (@list (@option Z))) (sorted: (@list Z)) (i: Z)  (PreH1 : (0 <= ((@Znth Z) (i) (input) (0)))) (PreH2 : (((@Znth Z) (i) (input) (0)) < 100)) (PreH3 : (1 <= ((@Znth Z) (((@Znth Z) (i) (input) (0))) (positions) (0)))) (PreH4 : (((@Znth Z) (((@Znth Z) (i) (input) (0))) (positions) (0)) <= n)) (PreH5 : (n <= INT_MAX)) (PreH6 : (n >= INT_MIN)) (PreH7 : (i >= 0)) (PreH8 : (0 <= n)) (PreH9 : (n <= 100)) (PreH10 : (((@Zlength Z) (input)) = n)) (PreH11 : (((@Zlength Z) (sorted)) = n)) (PreH12 : (((@Zlength Z) (positions)) = 100)) (PreH13 : (((@Zlength Z) (bucket_ends)) = 100)) (PreH14 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH15 : ((-1) <= i)) (PreH16 : (i < n)) (PreH17 : ((@Forall Z) (Z.le (0)) input )) (PreH18 : ((@Forall Z) (Z.gt (100)) input )) (PreH19 : ((@Forall Z) (Z.le (0)) sorted )) (PreH20 : ((@Forall Z) (Z.gt (100)) sorted )) (PreH21 : ((@Forall Z) (Z.le (0)) positions )) (PreH22 : ((@Forall Z) (Z.ge (n)) positions )) (PreH23 : ((i >= 0) -> (1 <= (Znth (Znth i input 0) positions 0)))) (PreH24 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) ((@sublist (@option Z)) (n) (100) (output_mixed)) )) (PreH25 : (CountingPlacementProgress input positions bucket_ends output_mixed sorted i )),
  (IntArray.full ( &( "count" ) ) 100 ((@replace_Znth Z) (((@Znth Z) (i) (input) (0))) (((Znth ((@Znth Z) (i) (input) (0)) positions 0) - 1 )) (positions)) )
  **  ((( &( "value" ) )) # Int  |-> ((@Znth Z) (i) (input) (0)))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full a n input )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed )
|--
  “ (0 <= ((@Znth Z) (((@Znth Z) (i) (input) (0))) (((@replace_Znth Z) (((@Znth Z) (i) (input) (0))) ((((@Znth Z) (((@Znth Z) (i) (input) (0))) (positions) (0)) - 1 )) (positions))) (0))) ”
  &&  “ (((@Znth Z) (((@Znth Z) (i) (input) (0))) (((@replace_Znth Z) (((@Znth Z) (i) (input) (0))) ((((@Znth Z) (((@Znth Z) (i) (input) (0))) (positions) (0)) - 1 )) (positions))) (0)) < 100) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (0 <= ((@Znth Z) (i) (input) (0))) ”
  &&  “ (((@Znth Z) (i) (input) (0)) < 100) ”
  &&  “ (1 <= ((@Znth Z) (((@Znth Z) (i) (input) (0))) (positions) (0))) ”
  &&  “ (((@Znth Z) (((@Znth Z) (i) (input) (0))) (positions) (0)) <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (i >= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (((@Zlength Z) (positions)) = 100) ”
  &&  “ (((@Zlength Z) (bucket_ends)) = 100) ”
  &&  “ (((@Zlength (@option Z)) (output_mixed)) = 100) ”
  &&  “ ((-1) <= i) ”
  &&  “ (i < n) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.gt (100)) input ) ”
  &&  “ ((@Forall Z) (Z.le (0)) sorted ) ”
  &&  “ ((@Forall Z) (Z.gt (100)) sorted ) ”
  &&  “ ((@Forall Z) (Z.le (0)) positions ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) positions ) ”
  &&  “ ((i >= 0) -> (1 <= (Znth (Znth i input 0) positions 0))) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) ((@sublist (@option Z)) (n) (100) (output_mixed)) ) ”
  &&  “ (CountingPlacementProgress input positions bucket_ends output_mixed sorted i ) ”
  &&  ((( &( "value" ) )) # Int  |-> ((@Znth Z) (i) (input) (0)))
  **  (IntArray.full ( &( "count" ) ) 100 ((@replace_Znth Z) (((@Znth Z) (i) (input) (0))) (((Znth ((@Znth Z) (i) (input) (0)) positions 0) - 1 )) (positions)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full a n input )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed )
) \/
(
forall (input: (@list Z)) (n: Z) (positions: (@list Z)) (bucket_ends: (@list Z)) (output_mixed: (@list (@option Z))) (sorted: (@list Z)) (i: Z)  (PreH1 : (i <= INT_MAX)) (PreH2 : (((@Znth Z) (i) (input) (0)) <= INT_MAX)) (PreH3 : (i >= INT_MIN)) (PreH4 : (((@Znth Z) (i) (input) (0)) >= INT_MIN)) (PreH5 : (0 <= ((@Znth Z) (i) (input) (0)))) (PreH6 : (((@Znth Z) (i) (input) (0)) < 100)) (PreH7 : (1 <= ((@Znth Z) (((@Znth Z) (i) (input) (0))) (positions) (0)))) (PreH8 : (((@Znth Z) (((@Znth Z) (i) (input) (0))) (positions) (0)) <= n)) (PreH9 : (n <= INT_MAX)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i >= 0)) (PreH12 : (0 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Zlength Z) (input)) = n)) (PreH15 : (((@Zlength Z) (sorted)) = n)) (PreH16 : (((@Zlength Z) (positions)) = 100)) (PreH17 : (((@Zlength Z) (bucket_ends)) = 100)) (PreH18 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH19 : ((-1) <= i)) (PreH20 : (i < n)) (PreH21 : ((@Forall Z) (Z.le (0)) input )) (PreH22 : ((@Forall Z) (Z.gt (100)) input )) (PreH23 : ((@Forall Z) (Z.le (0)) sorted )) (PreH24 : ((@Forall Z) (Z.gt (100)) sorted )) (PreH25 : ((@Forall Z) (Z.le (0)) positions )) (PreH26 : ((@Forall Z) (Z.ge (n)) positions )) (PreH27 : ((i >= 0) -> (1 <= (Znth (Znth i input 0) positions 0)))) (PreH28 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) ((@sublist (@option Z)) (n) (100) (output_mixed)) )) (PreH29 : (CountingPlacementProgress input positions bucket_ends output_mixed sorted i )),
  TT && emp 
|--
  “ (((@Znth Z) (((@Znth Z) (i) (input) (0))) (((@replace_Znth Z) (((@Znth Z) (i) (input) (0))) ((((@Znth Z) (((@Znth Z) (i) (input) (0))) (positions) (0)) - 1 )) (positions))) (0)) < 100) ”
  &&  “ (0 <= ((@Znth Z) (((@Znth Z) (i) (input) (0))) (((@replace_Znth Z) (((@Znth Z) (i) (input) (0))) ((((@Znth Z) (((@Znth Z) (i) (input) (0))) (positions) (0)) - 1 )) (positions))) (0))) ”
  &&  emp
).

Definition sort_entail_wit_10_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (positions: (@list Z)) (bucket_ends: (@list Z)) (output_mixed: (@list (@option Z))) (sorted: (@list Z)) (i: Z)  (PreH1 : (i <= INT_MAX)) (PreH2 : (((@Znth Z) (i) (input) (0)) <= INT_MAX)) (PreH3 : (i >= INT_MIN)) (PreH4 : (((@Znth Z) (i) (input) (0)) >= INT_MIN)) (PreH5 : (0 <= ((@Znth Z) (i) (input) (0)))) (PreH6 : (((@Znth Z) (i) (input) (0)) < 100)) (PreH7 : (1 <= ((@Znth Z) (((@Znth Z) (i) (input) (0))) (positions) (0)))) (PreH8 : (((@Znth Z) (((@Znth Z) (i) (input) (0))) (positions) (0)) <= n)) (PreH9 : (n <= INT_MAX)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i >= 0)) (PreH12 : (0 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Zlength Z) (input)) = n)) (PreH15 : (((@Zlength Z) (sorted)) = n)) (PreH16 : (((@Zlength Z) (positions)) = 100)) (PreH17 : (((@Zlength Z) (bucket_ends)) = 100)) (PreH18 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH19 : ((-1) <= i)) (PreH20 : (i < n)) (PreH21 : ((@Forall Z) (Z.le (0)) input )) (PreH22 : ((@Forall Z) (Z.gt (100)) input )) (PreH23 : ((@Forall Z) (Z.le (0)) sorted )) (PreH24 : ((@Forall Z) (Z.gt (100)) sorted )) (PreH25 : ((@Forall Z) (Z.le (0)) positions )) (PreH26 : ((@Forall Z) (Z.ge (n)) positions )) (PreH27 : ((i >= 0) -> (1 <= (Znth (Znth i input 0) positions 0)))) (PreH28 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) ((@sublist (@option Z)) (n) (100) (output_mixed)) )) (PreH29 : (CountingPlacementProgress input positions bucket_ends output_mixed sorted i )),
  (((@Znth Z) (((@Znth Z) (i) (input) (0))) (((@replace_Znth Z) (((@Znth Z) (i) (input) (0))) ((((@Znth Z) (((@Znth Z) (i) (input) (0))) (positions) (0)) - 1 )) (positions))) (0)) < 100)
.

Definition sort_entail_wit_10_split_goal_2 :=
forall (input: (@list Z)) (n: Z) (positions: (@list Z)) (bucket_ends: (@list Z)) (output_mixed: (@list (@option Z))) (sorted: (@list Z)) (i: Z)  (PreH1 : (i <= INT_MAX)) (PreH2 : (((@Znth Z) (i) (input) (0)) <= INT_MAX)) (PreH3 : (i >= INT_MIN)) (PreH4 : (((@Znth Z) (i) (input) (0)) >= INT_MIN)) (PreH5 : (0 <= ((@Znth Z) (i) (input) (0)))) (PreH6 : (((@Znth Z) (i) (input) (0)) < 100)) (PreH7 : (1 <= ((@Znth Z) (((@Znth Z) (i) (input) (0))) (positions) (0)))) (PreH8 : (((@Znth Z) (((@Znth Z) (i) (input) (0))) (positions) (0)) <= n)) (PreH9 : (n <= INT_MAX)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i >= 0)) (PreH12 : (0 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Zlength Z) (input)) = n)) (PreH15 : (((@Zlength Z) (sorted)) = n)) (PreH16 : (((@Zlength Z) (positions)) = 100)) (PreH17 : (((@Zlength Z) (bucket_ends)) = 100)) (PreH18 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH19 : ((-1) <= i)) (PreH20 : (i < n)) (PreH21 : ((@Forall Z) (Z.le (0)) input )) (PreH22 : ((@Forall Z) (Z.gt (100)) input )) (PreH23 : ((@Forall Z) (Z.le (0)) sorted )) (PreH24 : ((@Forall Z) (Z.gt (100)) sorted )) (PreH25 : ((@Forall Z) (Z.le (0)) positions )) (PreH26 : ((@Forall Z) (Z.ge (n)) positions )) (PreH27 : ((i >= 0) -> (1 <= (Znth (Znth i input 0) positions 0)))) (PreH28 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) ((@sublist (@option Z)) (n) (100) (output_mixed)) )) (PreH29 : (CountingPlacementProgress input positions bucket_ends output_mixed sorted i )),
  (0 <= ((@Znth Z) (((@Znth Z) (i) (input) (0))) (((@replace_Znth Z) (((@Znth Z) (i) (input) (0))) ((((@Znth Z) (((@Znth Z) (i) (input) (0))) (positions) (0)) - 1 )) (positions))) (0)))
.

Definition sort_entail_wit_11 :=
(
forall (input: (@list Z)) (a: Z) (n: Z) (positions: (@list Z)) (bucket_ends: (@list Z)) (output_mixed: (@list (@option Z))) (sorted: (@list Z)) (i: Z)  (PreH1 : (0 <= ((@Znth Z) (((@Znth Z) (i) (input) (0))) (((@replace_Znth Z) (((@Znth Z) (i) (input) (0))) ((((@Znth Z) (((@Znth Z) (i) (input) (0))) (positions) (0)) - 1 )) (positions))) (0)))) (PreH2 : (((@Znth Z) (((@Znth Z) (i) (input) (0))) (((@replace_Znth Z) (((@Znth Z) (i) (input) (0))) ((((@Znth Z) (((@Znth Z) (i) (input) (0))) (positions) (0)) - 1 )) (positions))) (0)) < 100)) (PreH3 : (i <= INT_MAX)) (PreH4 : (i >= INT_MIN)) (PreH5 : (0 <= ((@Znth Z) (i) (input) (0)))) (PreH6 : (((@Znth Z) (i) (input) (0)) < 100)) (PreH7 : (1 <= ((@Znth Z) (((@Znth Z) (i) (input) (0))) (positions) (0)))) (PreH8 : (((@Znth Z) (((@Znth Z) (i) (input) (0))) (positions) (0)) <= n)) (PreH9 : (n <= INT_MAX)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i >= 0)) (PreH12 : (0 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Zlength Z) (input)) = n)) (PreH15 : (((@Zlength Z) (sorted)) = n)) (PreH16 : (((@Zlength Z) (positions)) = 100)) (PreH17 : (((@Zlength Z) (bucket_ends)) = 100)) (PreH18 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH19 : ((-1) <= i)) (PreH20 : (i < n)) (PreH21 : ((@Forall Z) (Z.le (0)) input )) (PreH22 : ((@Forall Z) (Z.gt (100)) input )) (PreH23 : ((@Forall Z) (Z.le (0)) sorted )) (PreH24 : ((@Forall Z) (Z.gt (100)) sorted )) (PreH25 : ((@Forall Z) (Z.le (0)) positions )) (PreH26 : ((@Forall Z) (Z.ge (n)) positions )) (PreH27 : ((i >= 0) -> (1 <= (Znth (Znth i input 0) positions 0)))) (PreH28 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) ((@sublist (@option Z)) (n) (100) (output_mixed)) )) (PreH29 : (CountingPlacementProgress input positions bucket_ends output_mixed sorted i )),
  (IntArray.mixed_full ( &( "output" ) ) 100 ((@replace_Znth (@option Z)) ((Znth ((@Znth Z) (i) (input) (0)) ((@replace_Znth Z) (((@Znth Z) (i) (input) (0))) (((Znth ((@Znth Z) (i) (input) (0)) positions 0) - 1 )) (positions)) 0)) (((@Some Z) (((@Znth Z) (i) (input) (0))))) (output_mixed)) )
  **  (IntArray.full ( &( "count" ) ) 100 ((@replace_Znth Z) (((@Znth Z) (i) (input) (0))) (((Znth ((@Znth Z) (i) (input) (0)) positions 0) - 1 )) (positions)) )
  **  (IntArray.full a n input )
|--
  EX (positions_2: (@list Z))  (bucket_ends_2: (@list Z))  (output_mixed_2: (@list (@option Z)))  (sorted_2: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (((@Zlength Z) (sorted_2)) = n) ”
  &&  “ (((@Zlength Z) (positions_2)) = 100) ”
  &&  “ (((@Zlength Z) (bucket_ends_2)) = 100) ”
  &&  “ (((@Zlength (@option Z)) (output_mixed_2)) = 100) ”
  &&  “ ((-1) <= (i - 1 )) ”
  &&  “ ((i - 1 ) < n) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.gt (100)) input ) ”
  &&  “ ((@Forall Z) (Z.le (0)) sorted_2 ) ”
  &&  “ ((@Forall Z) (Z.gt (100)) sorted_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) positions_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) positions_2 ) ”
  &&  “ (((i - 1 ) >= 0) -> (1 <= (Znth (Znth (i - 1 ) input 0) positions_2 0))) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) ((@sublist (@option Z)) (n) (100) (output_mixed_2)) ) ”
  &&  “ (CountingPlacementProgress input positions_2 bucket_ends_2 output_mixed_2 sorted_2 (i - 1 ) ) ”
  &&  (IntArray.full a n input )
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed_2 )
  **  (IntArray.full ( &( "count" ) ) 100 positions_2 )
) \/
(
forall (input: (@list Z)) (n: Z) (positions: (@list Z)) (bucket_ends: (@list Z)) (output_mixed: (@list (@option Z))) (sorted: (@list Z)) (i: Z)  (PreH1 : (0 <= ((@Znth Z) (((@Znth Z) (i) (input) (0))) (((@replace_Znth Z) (((@Znth Z) (i) (input) (0))) ((((@Znth Z) (((@Znth Z) (i) (input) (0))) (positions) (0)) - 1 )) (positions))) (0)))) (PreH2 : (((@Znth Z) (((@Znth Z) (i) (input) (0))) (((@replace_Znth Z) (((@Znth Z) (i) (input) (0))) ((((@Znth Z) (((@Znth Z) (i) (input) (0))) (positions) (0)) - 1 )) (positions))) (0)) < 100)) (PreH3 : (i <= INT_MAX)) (PreH4 : (i >= INT_MIN)) (PreH5 : (0 <= ((@Znth Z) (i) (input) (0)))) (PreH6 : (((@Znth Z) (i) (input) (0)) < 100)) (PreH7 : (1 <= ((@Znth Z) (((@Znth Z) (i) (input) (0))) (positions) (0)))) (PreH8 : (((@Znth Z) (((@Znth Z) (i) (input) (0))) (positions) (0)) <= n)) (PreH9 : (n <= INT_MAX)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i >= 0)) (PreH12 : (0 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Zlength Z) (input)) = n)) (PreH15 : (((@Zlength Z) (sorted)) = n)) (PreH16 : (((@Zlength Z) (positions)) = 100)) (PreH17 : (((@Zlength Z) (bucket_ends)) = 100)) (PreH18 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH19 : ((-1) <= i)) (PreH20 : (i < n)) (PreH21 : ((@Forall Z) (Z.le (0)) input )) (PreH22 : ((@Forall Z) (Z.gt (100)) input )) (PreH23 : ((@Forall Z) (Z.le (0)) sorted )) (PreH24 : ((@Forall Z) (Z.gt (100)) sorted )) (PreH25 : ((@Forall Z) (Z.le (0)) positions )) (PreH26 : ((@Forall Z) (Z.ge (n)) positions )) (PreH27 : ((i >= 0) -> (1 <= (Znth (Znth i input 0) positions 0)))) (PreH28 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) ((@sublist (@option Z)) (n) (100) (output_mixed)) )) (PreH29 : (CountingPlacementProgress input positions bucket_ends output_mixed sorted i )),
  TT && emp 
|--
  EX (bucket_ends_2: (@list Z)) ,
  “ (((@Zlength Z) (((@replace_Znth Z) (((@Znth Z) (i) (input) (0))) (((Znth ((@Znth Z) (i) (input) (0)) positions 0) - 1 )) (positions)))) = 100) ”
  &&  “ (((@Zlength Z) (bucket_ends_2)) = 100) ”
  &&  “ (((@Zlength (@option Z)) (((@replace_Znth (@option Z)) ((Znth ((@Znth Z) (i) (input) (0)) ((@replace_Znth Z) (((@Znth Z) (i) (input) (0))) (((Znth ((@Znth Z) (i) (input) (0)) positions 0) - 1 )) (positions)) 0)) (((@Some Z) (((@Znth Z) (i) (input) (0))))) (output_mixed)))) = 100) ”
  &&  “ ((-1) <= (i - 1 )) ”
  &&  “ ((i - 1 ) < ((@Zlength Z) (input))) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@replace_Znth Z) (((@Znth Z) (i) (input) (0))) (((Znth ((@Znth Z) (i) (input) (0)) positions 0) - 1 )) (positions)) ) ”
  &&  “ ((@Forall Z) (Z.ge (((@Zlength Z) (input)))) ((@replace_Znth Z) (((@Znth Z) (i) (input) (0))) (((Znth ((@Znth Z) (i) (input) (0)) positions 0) - 1 )) (positions)) ) ”
  &&  “ (((i - 1 ) >= 0) -> (1 <= (Znth (Znth (i - 1 ) input 0) ((@replace_Znth Z) (((@Znth Z) (i) (input) (0))) (((Znth ((@Znth Z) (i) (input) (0)) positions 0) - 1 )) (positions)) 0))) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) ((@sublist (@option Z)) (((@Zlength Z) (input))) (100) (((@replace_Znth (@option Z)) ((Znth ((@Znth Z) (i) (input) (0)) ((@replace_Znth Z) (((@Znth Z) (i) (input) (0))) (((Znth ((@Znth Z) (i) (input) (0)) positions 0) - 1 )) (positions)) 0)) (((@Some Z) (((@Znth Z) (i) (input) (0))))) (output_mixed)))) ) ”
  &&  “ (CountingPlacementProgress input ((@replace_Znth Z) (((@Znth Z) (i) (input) (0))) (((Znth ((@Znth Z) (i) (input) (0)) positions 0) - 1 )) (positions)) bucket_ends_2 ((@replace_Znth (@option Z)) ((Znth ((@Znth Z) (i) (input) (0)) ((@replace_Znth Z) (((@Znth Z) (i) (input) (0))) (((Znth ((@Znth Z) (i) (input) (0)) positions 0) - 1 )) (positions)) 0)) (((@Some Z) (((@Znth Z) (i) (input) (0))))) (output_mixed)) input (i - 1 ) ) ”
  &&  emp
).

Definition sort_entail_wit_12 :=
(
forall (input: (@list Z)) (a: Z) (n: Z) (positions: (@list Z)) (bucket_ends: (@list Z)) (output_mixed: (@list (@option Z))) (sorted: (@list Z)) (i: Z)  (PreH1 : (i < 0)) (PreH2 : (0 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (((@Zlength Z) (positions)) = 100)) (PreH7 : (((@Zlength Z) (bucket_ends)) = 100)) (PreH8 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH9 : ((-1) <= i)) (PreH10 : (i < n)) (PreH11 : ((@Forall Z) (Z.le (0)) input )) (PreH12 : ((@Forall Z) (Z.gt (100)) input )) (PreH13 : ((@Forall Z) (Z.le (0)) sorted )) (PreH14 : ((@Forall Z) (Z.gt (100)) sorted )) (PreH15 : ((@Forall Z) (Z.le (0)) positions )) (PreH16 : ((@Forall Z) (Z.ge (n)) positions )) (PreH17 : ((i >= 0) -> (1 <= (Znth (Znth i input 0) positions 0)))) (PreH18 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) ((@sublist (@option Z)) (n) (100) (output_mixed)) )) (PreH19 : (CountingPlacementProgress input positions bucket_ends output_mixed sorted i )),
  (IntArray.full a n input )
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed )
  **  (IntArray.full ( &( "count" ) ) 100 positions )
|--
  EX (sorted_2: (@list Z))  (live: (@list Z))  (bucket_starts: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (((@Zlength Z) (sorted_2)) = n) ”
  &&  “ (((@Zlength Z) (live)) = n) ”
  &&  “ (((@Zlength Z) (bucket_starts)) = 100) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ ((@Forall Z) (Z.le (0)) sorted_2 ) ”
  &&  “ ((@Forall Z) (Z.gt (100)) sorted_2 ) ”
  &&  “ (CountingSorted input sorted_2 ) ”
  &&  “ (CountingCopyProgress input sorted_2 live 0 ) ”
  &&  (IntArray.full a n live )
  **  (IntArray.seg ( &( "output" ) ) 0 n sorted_2 )
  **  (IntArray.undef_seg ( &( "output" ) ) n 100 )
  **  (IntArray.full ( &( "count" ) ) 100 bucket_starts )
) \/
(
forall (input: (@list Z)) (n: Z) (positions: (@list Z)) (bucket_ends: (@list Z)) (output_mixed: (@list (@option Z))) (sorted: (@list Z)) (i: Z)  (PreH1 : (i < 0)) (PreH2 : (0 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (((@Zlength Z) (positions)) = 100)) (PreH7 : (((@Zlength Z) (bucket_ends)) = 100)) (PreH8 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH9 : ((-1) <= i)) (PreH10 : (i < n)) (PreH11 : ((@Forall Z) (Z.le (0)) input )) (PreH12 : ((@Forall Z) (Z.gt (100)) input )) (PreH13 : ((@Forall Z) (Z.le (0)) sorted )) (PreH14 : ((@Forall Z) (Z.gt (100)) sorted )) (PreH15 : ((@Forall Z) (Z.le (0)) positions )) (PreH16 : ((@Forall Z) (Z.ge (n)) positions )) (PreH17 : ((i >= 0) -> (1 <= (Znth (Znth i input 0) positions 0)))) (PreH18 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) ((@sublist (@option Z)) (n) (100) (output_mixed)) )) (PreH19 : (CountingPlacementProgress input positions bucket_ends output_mixed sorted i )),
  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed )
|--
  EX (sorted_2: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (((@Zlength Z) (sorted_2)) = n) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (((@Zlength Z) (positions)) = 100) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ ((@Forall Z) (Z.le (0)) sorted_2 ) ”
  &&  “ ((@Forall Z) (Z.gt (100)) sorted_2 ) ”
  &&  “ (CountingSorted input sorted_2 ) ”
  &&  “ (CountingCopyProgress input sorted_2 input 0 ) ”
  &&  (IntArray.seg ( &( "output" ) ) 0 n sorted_2 )
  **  (IntArray.undef_seg ( &( "output" ) ) n 100 )
).

Definition sort_entail_wit_13 :=
(
forall (input: (@list Z)) (a: Z) (n: Z) (sorted: (@list Z)) (live: (@list Z)) (bucket_starts: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (((@Zlength Z) (live)) = n)) (PreH7 : (((@Zlength Z) (bucket_starts)) = 100)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : ((@Forall Z) (Z.le (0)) sorted )) (PreH11 : ((@Forall Z) (Z.gt (100)) sorted )) (PreH12 : (CountingSorted input sorted )) (PreH13 : (CountingCopyProgress input sorted live i )),
  (IntArray.full a n ((@replace_Znth Z) (i) ((Znth (i - 0 ) sorted 0)) (live)) )
  **  (IntArray.seg ( &( "output" ) ) 0 n sorted )
  **  (IntArray.undef_seg ( &( "output" ) ) n 100 )
  **  (IntArray.full ( &( "count" ) ) 100 bucket_starts )
|--
  EX (sorted_2: (@list Z))  (live_2: (@list Z))  (bucket_starts_2: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (((@Zlength Z) (sorted_2)) = n) ”
  &&  “ (((@Zlength Z) (live_2)) = n) ”
  &&  “ (((@Zlength Z) (bucket_starts_2)) = 100) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ ((@Forall Z) (Z.le (0)) sorted_2 ) ”
  &&  “ ((@Forall Z) (Z.gt (100)) sorted_2 ) ”
  &&  “ (CountingSorted input sorted_2 ) ”
  &&  “ (CountingCopyProgress input sorted_2 live_2 (i + 1 ) ) ”
  &&  (IntArray.full a n live_2 )
  **  (IntArray.seg ( &( "output" ) ) 0 n sorted_2 )
  **  (IntArray.undef_seg ( &( "output" ) ) n 100 )
  **  (IntArray.full ( &( "count" ) ) 100 bucket_starts_2 )
) \/
(
forall (input: (@list Z)) (n: Z) (sorted: (@list Z)) (live: (@list Z)) (bucket_starts: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (((@Zlength Z) (live)) = n)) (PreH7 : (((@Zlength Z) (bucket_starts)) = 100)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : ((@Forall Z) (Z.le (0)) sorted )) (PreH11 : ((@Forall Z) (Z.gt (100)) sorted )) (PreH12 : (CountingSorted input sorted )) (PreH13 : (CountingCopyProgress input sorted live i )),
  TT && emp 
|--
  “ (CountingCopyProgress input sorted ((@replace_Znth Z) (i) ((Znth (i - 0 ) sorted 0)) (live)) (i + 1 ) ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (i) ((Znth (i - 0 ) sorted 0)) (live)))) = n) ”
  &&  emp
).

Definition sort_entail_wit_13_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (sorted: (@list Z)) (live: (@list Z)) (bucket_starts: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (((@Zlength Z) (live)) = n)) (PreH7 : (((@Zlength Z) (bucket_starts)) = 100)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : ((@Forall Z) (Z.le (0)) sorted )) (PreH11 : ((@Forall Z) (Z.gt (100)) sorted )) (PreH12 : (CountingSorted input sorted )) (PreH13 : (CountingCopyProgress input sorted live i )),
  (CountingCopyProgress input sorted ((@replace_Znth Z) (i) ((Znth (i - 0 ) sorted 0)) (live)) (i + 1 ) )
.

Definition sort_entail_wit_13_split_goal_2 :=
forall (input: (@list Z)) (n: Z) (sorted: (@list Z)) (live: (@list Z)) (bucket_starts: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (((@Zlength Z) (live)) = n)) (PreH7 : (((@Zlength Z) (bucket_starts)) = 100)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : ((@Forall Z) (Z.le (0)) sorted )) (PreH11 : ((@Forall Z) (Z.gt (100)) sorted )) (PreH12 : (CountingSorted input sorted )) (PreH13 : (CountingCopyProgress input sorted live i )),
  (((@Zlength Z) (((@replace_Znth Z) (i) ((Znth (i - 0 ) sorted 0)) (live)))) = n)
.

Definition sort_entail_wit_14 :=
(
forall (input: (@list Z)) (a: Z) (n: Z) (sorted: (@list Z)) (live: (@list Z)) (bucket_starts: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (((@Zlength Z) (live)) = n)) (PreH7 : (((@Zlength Z) (bucket_starts)) = 100)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : ((@Forall Z) (Z.le (0)) sorted )) (PreH11 : ((@Forall Z) (Z.gt (100)) sorted )) (PreH12 : (CountingSorted input sorted )) (PreH13 : (CountingCopyProgress input sorted live i )),
  (IntArray.full a n live )
  **  (IntArray.seg ( &( "output" ) ) 0 n sorted )
  **  (IntArray.undef_seg ( &( "output" ) ) n 100 )
  **  (IntArray.full ( &( "count" ) ) 100 bucket_starts )
|--
  EX (sorted_2: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (((@Zlength Z) (sorted_2)) = n) ”
  &&  “ (CountingSorted input sorted_2 ) ”
  &&  (IntArray.full a n sorted_2 )
  **  (IntArray.undef_full ( &( "output" ) ) 100 )
  **  (IntArray.undef_full ( &( "count" ) ) 100 )
) \/
(
forall (input: (@list Z)) (n: Z) (sorted: (@list Z)) (live: (@list Z)) (bucket_starts: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (((@Zlength Z) (live)) = n)) (PreH7 : (((@Zlength Z) (bucket_starts)) = 100)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : ((@Forall Z) (Z.le (0)) sorted )) (PreH11 : ((@Forall Z) (Z.gt (100)) sorted )) (PreH12 : (CountingSorted input sorted )) (PreH13 : (CountingCopyProgress input sorted live i )),
  (IntArray.seg ( &( "output" ) ) 0 n sorted )
  **  (IntArray.undef_seg ( &( "output" ) ) n 100 )
|--
  “ (CountingSorted input live ) ”
  &&  (IntArray.undef_full ( &( "output" ) ) 100 )
).

Definition sort_entail_wit_14_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (sorted: (@list Z)) (live: (@list Z)) (bucket_starts: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (((@Zlength Z) (live)) = n)) (PreH7 : (((@Zlength Z) (bucket_starts)) = 100)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : ((@Forall Z) (Z.le (0)) sorted )) (PreH11 : ((@Forall Z) (Z.gt (100)) sorted )) (PreH12 : (CountingSorted input sorted )) (PreH13 : (CountingCopyProgress input sorted live i )),
  (IntArray.seg ( &( "output" ) ) 0 n sorted )
  **  (IntArray.undef_seg ( &( "output" ) ) n 100 )
|--
  “ (CountingSorted input live ) ”
.

Definition sort_entail_wit_14_split_goal_spatial :=
forall (input: (@list Z)) (n: Z) (sorted: (@list Z)) (live: (@list Z)) (bucket_starts: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (((@Zlength Z) (live)) = n)) (PreH7 : (((@Zlength Z) (bucket_starts)) = 100)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : ((@Forall Z) (Z.le (0)) sorted )) (PreH11 : ((@Forall Z) (Z.gt (100)) sorted )) (PreH12 : (CountingSorted input sorted )) (PreH13 : (CountingCopyProgress input sorted live i )),
  (IntArray.seg ( &( "output" ) ) 0 n sorted )
  **  (IntArray.undef_seg ( &( "output" ) ) n 100 )
|--
  (IntArray.undef_full ( &( "output" ) ) 100 )
.

Definition sort_return_wit_1 :=
(
forall (input: (@list Z)) (a: Z) (n: Z) (sorted: (@list Z))  (PreH1 : (0 <= n)) (PreH2 : (n <= 100)) (PreH3 : (((@Zlength Z) (input)) = n)) (PreH4 : (((@Zlength Z) (sorted)) = n)) (PreH5 : (CountingSorted input sorted )),
  (IntArray.full a n sorted )
|--
  EX (output: (@list Z)) ,
  “ (Permutation input output ) ”
  &&  “ (increasing output ) ”
  &&  (IntArray.full a n output )
) \/
(
forall (input: (@list Z)) (n: Z) (sorted: (@list Z))  (PreH1 : (0 <= n)) (PreH2 : (n <= 100)) (PreH3 : (((@Zlength Z) (input)) = n)) (PreH4 : (((@Zlength Z) (sorted)) = n)) (PreH5 : (CountingSorted input sorted )),
  TT && emp 
|--
  “ (increasing sorted ) ”
  &&  “ (Permutation input sorted ) ”
  &&  emp
).

Definition sort_return_wit_1_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (sorted: (@list Z))  (PreH1 : (0 <= n)) (PreH2 : (n <= 100)) (PreH3 : (((@Zlength Z) (input)) = n)) (PreH4 : (((@Zlength Z) (sorted)) = n)) (PreH5 : (CountingSorted input sorted )),
  (increasing sorted )
.

Definition sort_return_wit_1_split_goal_2 :=
forall (input: (@list Z)) (n: Z) (sorted: (@list Z))  (PreH1 : (0 <= n)) (PreH2 : (n <= 100)) (PreH3 : (((@Zlength Z) (input)) = n)) (PreH4 : (((@Zlength Z) (sorted)) = n)) (PreH5 : (CountingSorted input sorted )),
  (Permutation input sorted )
.

Definition sort_partial_solve_wit_1 :=
forall (input: (@list Z)) (a: Z) (n: Z) (output_mixed: (@list (@option Z))) (count_mixed: (@list (@option Z))) (value: Z)  (PreH1 : (value < 100)) (PreH2 : (0 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH6 : (((@Zlength (@option Z)) (count_mixed)) = 100)) (PreH7 : (0 <= value)) (PreH8 : (value <= 100)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.gt (100)) input )) (PreH11 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed )) (PreH12 : (CountingZeroedPrefix count_mixed value )),
  (IntArray.full a n input )
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed )
  **  (IntArray.mixed_full ( &( "count" ) ) 100 count_mixed )
|--
  “ (value < 100) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (((@Zlength (@option Z)) (output_mixed)) = 100) ”
  &&  “ (((@Zlength (@option Z)) (count_mixed)) = 100) ”
  &&  “ (0 <= value) ”
  &&  “ (value <= 100) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.gt (100)) input ) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed ) ”
  &&  “ (CountingZeroedPrefix count_mixed value ) ”
  &&  (((( &( "count" ) ) + (value * sizeof(INT)))) # Int  |->_)
  **  (IntArray.mixed_missing_i ( &( "count" ) ) value 0 100 count_mixed )
  **  (IntArray.full a n input )
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed )
.

Definition sort_partial_solve_wit_2 :=
forall (input: (@list Z)) (a: Z) (n: Z) (counts: (@list Z)) (output_mixed: (@list (@option Z))) (i: Z)  (PreH1 : (0 <= (Znth i input 0))) (PreH2 : ((Znth i input 0) < 100)) (PreH3 : (0 <= (Znth (Znth i input 0) counts 0))) (PreH4 : ((Znth (Znth i input 0) counts 0) < 100)) (PreH5 : (n <= INT_MAX)) (PreH6 : (n >= INT_MIN)) (PreH7 : (i < n)) (PreH8 : (0 <= n)) (PreH9 : (n <= 100)) (PreH10 : (((@Zlength Z) (input)) = n)) (PreH11 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH12 : (((@Zlength Z) (counts)) = 100)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : ((@Forall Z) (Z.le (0)) input )) (PreH16 : ((@Forall Z) (Z.gt (100)) input )) (PreH17 : ((@Forall Z) (Z.le (0)) counts )) (PreH18 : ((@Forall Z) (Z.ge (i)) counts )) (PreH19 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed )) (PreH20 : (CountingHistogramPrefix input counts i )),
  (IntArray.full a n input )
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed )
  **  (IntArray.full ( &( "count" ) ) 100 counts )
|--
  “ (0 <= (Znth i input 0)) ”
  &&  “ ((Znth i input 0) < 100) ”
  &&  “ (0 <= (Znth (Znth i input 0) counts 0)) ”
  &&  “ ((Znth (Znth i input 0) counts 0) < 100) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (i < n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (((@Zlength (@option Z)) (output_mixed)) = 100) ”
  &&  “ (((@Zlength Z) (counts)) = 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.gt (100)) input ) ”
  &&  “ ((@Forall Z) (Z.le (0)) counts ) ”
  &&  “ ((@Forall Z) (Z.ge (i)) counts ) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed ) ”
  &&  “ (CountingHistogramPrefix input counts i ) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i input 0))
  **  (IntArray.missing_i a i 0 n input )
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed )
  **  (IntArray.full ( &( "count" ) ) 100 counts )
.

Definition sort_partial_solve_wit_3 :=
forall (input: (@list Z)) (a: Z) (n: Z) (counts: (@list Z)) (output_mixed: (@list (@option Z))) (i: Z)  (PreH1 : (0 <= (Znth i input 0))) (PreH2 : ((Znth i input 0) < 100)) (PreH3 : (0 <= (Znth (Znth i input 0) counts 0))) (PreH4 : ((Znth (Znth i input 0) counts 0) < 100)) (PreH5 : (n <= INT_MAX)) (PreH6 : (n >= INT_MIN)) (PreH7 : (i < n)) (PreH8 : (0 <= n)) (PreH9 : (n <= 100)) (PreH10 : (((@Zlength Z) (input)) = n)) (PreH11 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH12 : (((@Zlength Z) (counts)) = 100)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : ((@Forall Z) (Z.le (0)) input )) (PreH16 : ((@Forall Z) (Z.gt (100)) input )) (PreH17 : ((@Forall Z) (Z.le (0)) counts )) (PreH18 : ((@Forall Z) (Z.ge (i)) counts )) (PreH19 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed )) (PreH20 : (CountingHistogramPrefix input counts i )),
  (IntArray.full a n input )
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed )
  **  (IntArray.full ( &( "count" ) ) 100 counts )
|--
  “ (0 <= (Znth i input 0)) ”
  &&  “ ((Znth i input 0) < 100) ”
  &&  “ (0 <= (Znth (Znth i input 0) counts 0)) ”
  &&  “ ((Znth (Znth i input 0) counts 0) < 100) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (i < n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (((@Zlength (@option Z)) (output_mixed)) = 100) ”
  &&  “ (((@Zlength Z) (counts)) = 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.gt (100)) input ) ”
  &&  “ ((@Forall Z) (Z.le (0)) counts ) ”
  &&  “ ((@Forall Z) (Z.ge (i)) counts ) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed ) ”
  &&  “ (CountingHistogramPrefix input counts i ) ”
  &&  (((( &( "count" ) ) + ((Znth i input 0) * sizeof(INT)))) # Int  |-> (Znth (Znth i input 0) counts 0))
  **  (IntArray.missing_i ( &( "count" ) ) (Znth i input 0) 0 100 counts )
  **  (IntArray.full a n input )
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed )
.

Definition sort_partial_solve_wit_4 :=
forall (input: (@list Z)) (a: Z) (n: Z) (counts: (@list Z)) (output_mixed: (@list (@option Z))) (i: Z)  (PreH1 : (0 <= (Znth i input 0))) (PreH2 : ((Znth i input 0) < 100)) (PreH3 : (0 <= (Znth (Znth i input 0) counts 0))) (PreH4 : ((Znth (Znth i input 0) counts 0) < 100)) (PreH5 : (n <= INT_MAX)) (PreH6 : (n >= INT_MIN)) (PreH7 : (i < n)) (PreH8 : (0 <= n)) (PreH9 : (n <= 100)) (PreH10 : (((@Zlength Z) (input)) = n)) (PreH11 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH12 : (((@Zlength Z) (counts)) = 100)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : ((@Forall Z) (Z.le (0)) input )) (PreH16 : ((@Forall Z) (Z.gt (100)) input )) (PreH17 : ((@Forall Z) (Z.le (0)) counts )) (PreH18 : ((@Forall Z) (Z.ge (i)) counts )) (PreH19 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed )) (PreH20 : (CountingHistogramPrefix input counts i )),
  (IntArray.full ( &( "count" ) ) 100 counts )
  **  (IntArray.full a n input )
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed )
|--
  “ (0 <= (Znth i input 0)) ”
  &&  “ ((Znth i input 0) < 100) ”
  &&  “ (0 <= (Znth (Znth i input 0) counts 0)) ”
  &&  “ ((Znth (Znth i input 0) counts 0) < 100) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (i < n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (((@Zlength (@option Z)) (output_mixed)) = 100) ”
  &&  “ (((@Zlength Z) (counts)) = 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.gt (100)) input ) ”
  &&  “ ((@Forall Z) (Z.le (0)) counts ) ”
  &&  “ ((@Forall Z) (Z.ge (i)) counts ) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed ) ”
  &&  “ (CountingHistogramPrefix input counts i ) ”
  &&  (((( &( "count" ) ) + ((Znth i input 0) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "count" ) ) (Znth i input 0) 0 100 counts )
  **  (IntArray.full a n input )
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed )
.

Definition sort_partial_solve_wit_5 :=
forall (input: (@list Z)) (a: Z) (n: Z) (output_mixed: (@list (@option Z))) (positions: (@list Z)) (value: Z)  (PreH1 : (value < 100)) (PreH2 : (0 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH6 : (((@Zlength Z) (positions)) = 100)) (PreH7 : (1 <= value)) (PreH8 : (value <= 100)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.gt (100)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) positions )) (PreH12 : ((@Forall Z) (Z.ge (n)) positions )) (PreH13 : ((value < 100) -> (((Znth value positions 0) + (Znth (value - 1 ) positions 0) ) <= n))) (PreH14 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed )) (PreH15 : (CountingCumulativeState input positions value )),
  (IntArray.full a n input )
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed )
  **  (IntArray.full ( &( "count" ) ) 100 positions )
|--
  “ (value < 100) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (((@Zlength (@option Z)) (output_mixed)) = 100) ”
  &&  “ (((@Zlength Z) (positions)) = 100) ”
  &&  “ (1 <= value) ”
  &&  “ (value <= 100) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.gt (100)) input ) ”
  &&  “ ((@Forall Z) (Z.le (0)) positions ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) positions ) ”
  &&  “ ((value < 100) -> (((Znth value positions 0) + (Znth (value - 1 ) positions 0) ) <= n)) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed ) ”
  &&  “ (CountingCumulativeState input positions value ) ”
  &&  (((( &( "count" ) ) + (value * sizeof(INT)))) # Int  |-> (Znth value positions 0))
  **  (IntArray.missing_i ( &( "count" ) ) value 0 100 positions )
  **  (IntArray.full a n input )
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed )
.

Definition sort_partial_solve_wit_6 :=
forall (input: (@list Z)) (a: Z) (n: Z) (output_mixed: (@list (@option Z))) (positions: (@list Z)) (value: Z)  (PreH1 : (value < 100)) (PreH2 : (0 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH6 : (((@Zlength Z) (positions)) = 100)) (PreH7 : (1 <= value)) (PreH8 : (value <= 100)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.gt (100)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) positions )) (PreH12 : ((@Forall Z) (Z.ge (n)) positions )) (PreH13 : ((value < 100) -> (((Znth value positions 0) + (Znth (value - 1 ) positions 0) ) <= n))) (PreH14 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed )) (PreH15 : (CountingCumulativeState input positions value )),
  (IntArray.full ( &( "count" ) ) 100 positions )
  **  (IntArray.full a n input )
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed )
|--
  “ (value < 100) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (((@Zlength (@option Z)) (output_mixed)) = 100) ”
  &&  “ (((@Zlength Z) (positions)) = 100) ”
  &&  “ (1 <= value) ”
  &&  “ (value <= 100) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.gt (100)) input ) ”
  &&  “ ((@Forall Z) (Z.le (0)) positions ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) positions ) ”
  &&  “ ((value < 100) -> (((Znth value positions 0) + (Znth (value - 1 ) positions 0) ) <= n)) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed ) ”
  &&  “ (CountingCumulativeState input positions value ) ”
  &&  (((( &( "count" ) ) + ((value - 1 ) * sizeof(INT)))) # Int  |-> (Znth (value - 1 ) positions 0))
  **  (IntArray.missing_i ( &( "count" ) ) (value - 1 ) 0 100 positions )
  **  (IntArray.full a n input )
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed )
.

Definition sort_partial_solve_wit_7 :=
forall (input: (@list Z)) (a: Z) (n: Z) (output_mixed: (@list (@option Z))) (positions: (@list Z)) (value: Z)  (PreH1 : (value < 100)) (PreH2 : (0 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH6 : (((@Zlength Z) (positions)) = 100)) (PreH7 : (1 <= value)) (PreH8 : (value <= 100)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.gt (100)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) positions )) (PreH12 : ((@Forall Z) (Z.ge (n)) positions )) (PreH13 : ((value < 100) -> (((Znth value positions 0) + (Znth (value - 1 ) positions 0) ) <= n))) (PreH14 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed )) (PreH15 : (CountingCumulativeState input positions value )),
  (IntArray.full ( &( "count" ) ) 100 positions )
  **  (IntArray.full a n input )
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed )
|--
  “ (value < 100) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (((@Zlength (@option Z)) (output_mixed)) = 100) ”
  &&  “ (((@Zlength Z) (positions)) = 100) ”
  &&  “ (1 <= value) ”
  &&  “ (value <= 100) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.gt (100)) input ) ”
  &&  “ ((@Forall Z) (Z.le (0)) positions ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) positions ) ”
  &&  “ ((value < 100) -> (((Znth value positions 0) + (Znth (value - 1 ) positions 0) ) <= n)) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) output_mixed ) ”
  &&  “ (CountingCumulativeState input positions value ) ”
  &&  (((( &( "count" ) ) + (value * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "count" ) ) value 0 100 positions )
  **  (IntArray.full a n input )
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed )
.

Definition sort_partial_solve_wit_8 :=
forall (input: (@list Z)) (a: Z) (n: Z) (positions: (@list Z)) (bucket_ends: (@list Z)) (output_mixed: (@list (@option Z))) (sorted: (@list Z)) (i: Z)  (PreH1 : (i >= 0)) (PreH2 : (0 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (((@Zlength Z) (positions)) = 100)) (PreH7 : (((@Zlength Z) (bucket_ends)) = 100)) (PreH8 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH9 : ((-1) <= i)) (PreH10 : (i < n)) (PreH11 : ((@Forall Z) (Z.le (0)) input )) (PreH12 : ((@Forall Z) (Z.gt (100)) input )) (PreH13 : ((@Forall Z) (Z.le (0)) sorted )) (PreH14 : ((@Forall Z) (Z.gt (100)) sorted )) (PreH15 : ((@Forall Z) (Z.le (0)) positions )) (PreH16 : ((@Forall Z) (Z.ge (n)) positions )) (PreH17 : ((i >= 0) -> (1 <= (Znth (Znth i input 0) positions 0)))) (PreH18 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) ((@sublist (@option Z)) (n) (100) (output_mixed)) )) (PreH19 : (CountingPlacementProgress input positions bucket_ends output_mixed sorted i )),
  (IntArray.full a n input )
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed )
  **  (IntArray.full ( &( "count" ) ) 100 positions )
|--
  “ (i >= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (((@Zlength Z) (positions)) = 100) ”
  &&  “ (((@Zlength Z) (bucket_ends)) = 100) ”
  &&  “ (((@Zlength (@option Z)) (output_mixed)) = 100) ”
  &&  “ ((-1) <= i) ”
  &&  “ (i < n) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.gt (100)) input ) ”
  &&  “ ((@Forall Z) (Z.le (0)) sorted ) ”
  &&  “ ((@Forall Z) (Z.gt (100)) sorted ) ”
  &&  “ ((@Forall Z) (Z.le (0)) positions ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) positions ) ”
  &&  “ ((i >= 0) -> (1 <= (Znth (Znth i input 0) positions 0))) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) ((@sublist (@option Z)) (n) (100) (output_mixed)) ) ”
  &&  “ (CountingPlacementProgress input positions bucket_ends output_mixed sorted i ) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i input 0))
  **  (IntArray.missing_i a i 0 n input )
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed )
  **  (IntArray.full ( &( "count" ) ) 100 positions )
.

Definition sort_partial_solve_wit_9 :=
forall (input: (@list Z)) (a: Z) (n: Z) (positions: (@list Z)) (bucket_ends: (@list Z)) (output_mixed: (@list (@option Z))) (sorted: (@list Z)) (i: Z)  (PreH1 : (0 <= ((@Znth Z) (i) (input) (0)))) (PreH2 : (((@Znth Z) (i) (input) (0)) < 100)) (PreH3 : (((@Znth Z) (i) (input) (0)) = ((@Znth Z) (i) (input) (0)))) (PreH4 : (1 <= ((@Znth Z) (((@Znth Z) (i) (input) (0))) (positions) (0)))) (PreH5 : (((@Znth Z) (((@Znth Z) (i) (input) (0))) (positions) (0)) <= n)) (PreH6 : (n <= INT_MAX)) (PreH7 : (n >= INT_MIN)) (PreH8 : (i >= 0)) (PreH9 : (0 <= n)) (PreH10 : (n <= 100)) (PreH11 : (((@Zlength Z) (input)) = n)) (PreH12 : (((@Zlength Z) (sorted)) = n)) (PreH13 : (((@Zlength Z) (positions)) = 100)) (PreH14 : (((@Zlength Z) (bucket_ends)) = 100)) (PreH15 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH16 : ((-1) <= i)) (PreH17 : (i < n)) (PreH18 : ((@Forall Z) (Z.le (0)) input )) (PreH19 : ((@Forall Z) (Z.gt (100)) input )) (PreH20 : ((@Forall Z) (Z.le (0)) sorted )) (PreH21 : ((@Forall Z) (Z.gt (100)) sorted )) (PreH22 : ((@Forall Z) (Z.le (0)) positions )) (PreH23 : ((@Forall Z) (Z.ge (n)) positions )) (PreH24 : ((i >= 0) -> (1 <= (Znth (Znth i input 0) positions 0)))) (PreH25 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) ((@sublist (@option Z)) (n) (100) (output_mixed)) )) (PreH26 : (CountingPlacementProgress input positions bucket_ends output_mixed sorted i )),
  (IntArray.full a n input )
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed )
  **  (IntArray.full ( &( "count" ) ) 100 positions )
|--
  “ (0 <= ((@Znth Z) (i) (input) (0))) ”
  &&  “ (((@Znth Z) (i) (input) (0)) < 100) ”
  &&  “ (1 <= ((@Znth Z) (((@Znth Z) (i) (input) (0))) (positions) (0))) ”
  &&  “ (((@Znth Z) (((@Znth Z) (i) (input) (0))) (positions) (0)) <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (i >= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (((@Zlength Z) (positions)) = 100) ”
  &&  “ (((@Zlength Z) (bucket_ends)) = 100) ”
  &&  “ (((@Zlength (@option Z)) (output_mixed)) = 100) ”
  &&  “ ((-1) <= i) ”
  &&  “ (i < n) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.gt (100)) input ) ”
  &&  “ ((@Forall Z) (Z.le (0)) sorted ) ”
  &&  “ ((@Forall Z) (Z.gt (100)) sorted ) ”
  &&  “ ((@Forall Z) (Z.le (0)) positions ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) positions ) ”
  &&  “ ((i >= 0) -> (1 <= (Znth (Znth i input 0) positions 0))) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) ((@sublist (@option Z)) (n) (100) (output_mixed)) ) ”
  &&  “ (CountingPlacementProgress input positions bucket_ends output_mixed sorted i ) ”
  &&  (((( &( "count" ) ) + (((@Znth Z) (i) (input) (0)) * sizeof(INT)))) # Int  |-> (Znth ((@Znth Z) (i) (input) (0)) positions 0))
  **  (IntArray.missing_i ( &( "count" ) ) ((@Znth Z) (i) (input) (0)) 0 100 positions )
  **  (IntArray.full a n input )
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed )
.

Definition sort_partial_solve_wit_10 :=
forall (input: (@list Z)) (a: Z) (n: Z) (positions: (@list Z)) (bucket_ends: (@list Z)) (output_mixed: (@list (@option Z))) (sorted: (@list Z)) (i: Z)  (PreH1 : (0 <= ((@Znth Z) (i) (input) (0)))) (PreH2 : (((@Znth Z) (i) (input) (0)) < 100)) (PreH3 : (1 <= ((@Znth Z) (((@Znth Z) (i) (input) (0))) (positions) (0)))) (PreH4 : (((@Znth Z) (((@Znth Z) (i) (input) (0))) (positions) (0)) <= n)) (PreH5 : (n <= INT_MAX)) (PreH6 : (n >= INT_MIN)) (PreH7 : (i >= 0)) (PreH8 : (0 <= n)) (PreH9 : (n <= 100)) (PreH10 : (((@Zlength Z) (input)) = n)) (PreH11 : (((@Zlength Z) (sorted)) = n)) (PreH12 : (((@Zlength Z) (positions)) = 100)) (PreH13 : (((@Zlength Z) (bucket_ends)) = 100)) (PreH14 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH15 : ((-1) <= i)) (PreH16 : (i < n)) (PreH17 : ((@Forall Z) (Z.le (0)) input )) (PreH18 : ((@Forall Z) (Z.gt (100)) input )) (PreH19 : ((@Forall Z) (Z.le (0)) sorted )) (PreH20 : ((@Forall Z) (Z.gt (100)) sorted )) (PreH21 : ((@Forall Z) (Z.le (0)) positions )) (PreH22 : ((@Forall Z) (Z.ge (n)) positions )) (PreH23 : ((i >= 0) -> (1 <= (Znth (Znth i input 0) positions 0)))) (PreH24 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) ((@sublist (@option Z)) (n) (100) (output_mixed)) )) (PreH25 : (CountingPlacementProgress input positions bucket_ends output_mixed sorted i )),
  (IntArray.full ( &( "count" ) ) 100 positions )
  **  (IntArray.full a n input )
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed )
|--
  “ (0 <= ((@Znth Z) (i) (input) (0))) ”
  &&  “ (((@Znth Z) (i) (input) (0)) < 100) ”
  &&  “ (1 <= ((@Znth Z) (((@Znth Z) (i) (input) (0))) (positions) (0))) ”
  &&  “ (((@Znth Z) (((@Znth Z) (i) (input) (0))) (positions) (0)) <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (i >= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (((@Zlength Z) (positions)) = 100) ”
  &&  “ (((@Zlength Z) (bucket_ends)) = 100) ”
  &&  “ (((@Zlength (@option Z)) (output_mixed)) = 100) ”
  &&  “ ((-1) <= i) ”
  &&  “ (i < n) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.gt (100)) input ) ”
  &&  “ ((@Forall Z) (Z.le (0)) sorted ) ”
  &&  “ ((@Forall Z) (Z.gt (100)) sorted ) ”
  &&  “ ((@Forall Z) (Z.le (0)) positions ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) positions ) ”
  &&  “ ((i >= 0) -> (1 <= (Znth (Znth i input 0) positions 0))) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) ((@sublist (@option Z)) (n) (100) (output_mixed)) ) ”
  &&  “ (CountingPlacementProgress input positions bucket_ends output_mixed sorted i ) ”
  &&  (((( &( "count" ) ) + (((@Znth Z) (i) (input) (0)) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "count" ) ) ((@Znth Z) (i) (input) (0)) 0 100 positions )
  **  (IntArray.full a n input )
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed )
.

Definition sort_partial_solve_wit_11 :=
forall (input: (@list Z)) (a: Z) (n: Z) (positions: (@list Z)) (bucket_ends: (@list Z)) (output_mixed: (@list (@option Z))) (sorted: (@list Z)) (i: Z)  (PreH1 : (0 <= ((@Znth Z) (((@Znth Z) (i) (input) (0))) (((@replace_Znth Z) (((@Znth Z) (i) (input) (0))) ((((@Znth Z) (((@Znth Z) (i) (input) (0))) (positions) (0)) - 1 )) (positions))) (0)))) (PreH2 : (((@Znth Z) (((@Znth Z) (i) (input) (0))) (((@replace_Znth Z) (((@Znth Z) (i) (input) (0))) ((((@Znth Z) (((@Znth Z) (i) (input) (0))) (positions) (0)) - 1 )) (positions))) (0)) < 100)) (PreH3 : (i <= INT_MAX)) (PreH4 : (i >= INT_MIN)) (PreH5 : (0 <= ((@Znth Z) (i) (input) (0)))) (PreH6 : (((@Znth Z) (i) (input) (0)) < 100)) (PreH7 : (1 <= ((@Znth Z) (((@Znth Z) (i) (input) (0))) (positions) (0)))) (PreH8 : (((@Znth Z) (((@Znth Z) (i) (input) (0))) (positions) (0)) <= n)) (PreH9 : (n <= INT_MAX)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i >= 0)) (PreH12 : (0 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Zlength Z) (input)) = n)) (PreH15 : (((@Zlength Z) (sorted)) = n)) (PreH16 : (((@Zlength Z) (positions)) = 100)) (PreH17 : (((@Zlength Z) (bucket_ends)) = 100)) (PreH18 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH19 : ((-1) <= i)) (PreH20 : (i < n)) (PreH21 : ((@Forall Z) (Z.le (0)) input )) (PreH22 : ((@Forall Z) (Z.gt (100)) input )) (PreH23 : ((@Forall Z) (Z.le (0)) sorted )) (PreH24 : ((@Forall Z) (Z.gt (100)) sorted )) (PreH25 : ((@Forall Z) (Z.le (0)) positions )) (PreH26 : ((@Forall Z) (Z.ge (n)) positions )) (PreH27 : ((i >= 0) -> (1 <= (Znth (Znth i input 0) positions 0)))) (PreH28 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) ((@sublist (@option Z)) (n) (100) (output_mixed)) )) (PreH29 : (CountingPlacementProgress input positions bucket_ends output_mixed sorted i )),
  (IntArray.full ( &( "count" ) ) 100 ((@replace_Znth Z) (((@Znth Z) (i) (input) (0))) (((Znth ((@Znth Z) (i) (input) (0)) positions 0) - 1 )) (positions)) )
  **  (IntArray.full a n input )
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed )
|--
  “ (0 <= ((@Znth Z) (((@Znth Z) (i) (input) (0))) (((@replace_Znth Z) (((@Znth Z) (i) (input) (0))) ((((@Znth Z) (((@Znth Z) (i) (input) (0))) (positions) (0)) - 1 )) (positions))) (0))) ”
  &&  “ (((@Znth Z) (((@Znth Z) (i) (input) (0))) (((@replace_Znth Z) (((@Znth Z) (i) (input) (0))) ((((@Znth Z) (((@Znth Z) (i) (input) (0))) (positions) (0)) - 1 )) (positions))) (0)) < 100) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (0 <= ((@Znth Z) (i) (input) (0))) ”
  &&  “ (((@Znth Z) (i) (input) (0)) < 100) ”
  &&  “ (1 <= ((@Znth Z) (((@Znth Z) (i) (input) (0))) (positions) (0))) ”
  &&  “ (((@Znth Z) (((@Znth Z) (i) (input) (0))) (positions) (0)) <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (i >= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (((@Zlength Z) (positions)) = 100) ”
  &&  “ (((@Zlength Z) (bucket_ends)) = 100) ”
  &&  “ (((@Zlength (@option Z)) (output_mixed)) = 100) ”
  &&  “ ((-1) <= i) ”
  &&  “ (i < n) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.gt (100)) input ) ”
  &&  “ ((@Forall Z) (Z.le (0)) sorted ) ”
  &&  “ ((@Forall Z) (Z.gt (100)) sorted ) ”
  &&  “ ((@Forall Z) (Z.le (0)) positions ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) positions ) ”
  &&  “ ((i >= 0) -> (1 <= (Znth (Znth i input 0) positions 0))) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) ((@sublist (@option Z)) (n) (100) (output_mixed)) ) ”
  &&  “ (CountingPlacementProgress input positions bucket_ends output_mixed sorted i ) ”
  &&  (((( &( "count" ) ) + (((@Znth Z) (i) (input) (0)) * sizeof(INT)))) # Int  |-> (Znth ((@Znth Z) (i) (input) (0)) ((@replace_Znth Z) (((@Znth Z) (i) (input) (0))) (((Znth ((@Znth Z) (i) (input) (0)) positions 0) - 1 )) (positions)) 0))
  **  (IntArray.missing_i ( &( "count" ) ) ((@Znth Z) (i) (input) (0)) 0 100 ((@replace_Znth Z) (((@Znth Z) (i) (input) (0))) (((Znth ((@Znth Z) (i) (input) (0)) positions 0) - 1 )) (positions)) )
  **  (IntArray.full a n input )
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed )
.

Definition sort_partial_solve_wit_12 :=
forall (input: (@list Z)) (a: Z) (n: Z) (positions: (@list Z)) (bucket_ends: (@list Z)) (output_mixed: (@list (@option Z))) (sorted: (@list Z)) (i: Z)  (PreH1 : (0 <= ((@Znth Z) (((@Znth Z) (i) (input) (0))) (((@replace_Znth Z) (((@Znth Z) (i) (input) (0))) ((((@Znth Z) (((@Znth Z) (i) (input) (0))) (positions) (0)) - 1 )) (positions))) (0)))) (PreH2 : (((@Znth Z) (((@Znth Z) (i) (input) (0))) (((@replace_Znth Z) (((@Znth Z) (i) (input) (0))) ((((@Znth Z) (((@Znth Z) (i) (input) (0))) (positions) (0)) - 1 )) (positions))) (0)) < 100)) (PreH3 : (i <= INT_MAX)) (PreH4 : (i >= INT_MIN)) (PreH5 : (0 <= ((@Znth Z) (i) (input) (0)))) (PreH6 : (((@Znth Z) (i) (input) (0)) < 100)) (PreH7 : (1 <= ((@Znth Z) (((@Znth Z) (i) (input) (0))) (positions) (0)))) (PreH8 : (((@Znth Z) (((@Znth Z) (i) (input) (0))) (positions) (0)) <= n)) (PreH9 : (n <= INT_MAX)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i >= 0)) (PreH12 : (0 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Zlength Z) (input)) = n)) (PreH15 : (((@Zlength Z) (sorted)) = n)) (PreH16 : (((@Zlength Z) (positions)) = 100)) (PreH17 : (((@Zlength Z) (bucket_ends)) = 100)) (PreH18 : (((@Zlength (@option Z)) (output_mixed)) = 100)) (PreH19 : ((-1) <= i)) (PreH20 : (i < n)) (PreH21 : ((@Forall Z) (Z.le (0)) input )) (PreH22 : ((@Forall Z) (Z.gt (100)) input )) (PreH23 : ((@Forall Z) (Z.le (0)) sorted )) (PreH24 : ((@Forall Z) (Z.gt (100)) sorted )) (PreH25 : ((@Forall Z) (Z.le (0)) positions )) (PreH26 : ((@Forall Z) (Z.ge (n)) positions )) (PreH27 : ((i >= 0) -> (1 <= (Znth (Znth i input 0) positions 0)))) (PreH28 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) ((@sublist (@option Z)) (n) (100) (output_mixed)) )) (PreH29 : (CountingPlacementProgress input positions bucket_ends output_mixed sorted i )),
  (IntArray.full ( &( "count" ) ) 100 ((@replace_Znth Z) (((@Znth Z) (i) (input) (0))) (((Znth ((@Znth Z) (i) (input) (0)) positions 0) - 1 )) (positions)) )
  **  (IntArray.full a n input )
  **  (IntArray.mixed_full ( &( "output" ) ) 100 output_mixed )
|--
  “ (0 <= ((@Znth Z) (((@Znth Z) (i) (input) (0))) (((@replace_Znth Z) (((@Znth Z) (i) (input) (0))) ((((@Znth Z) (((@Znth Z) (i) (input) (0))) (positions) (0)) - 1 )) (positions))) (0))) ”
  &&  “ (((@Znth Z) (((@Znth Z) (i) (input) (0))) (((@replace_Znth Z) (((@Znth Z) (i) (input) (0))) ((((@Znth Z) (((@Znth Z) (i) (input) (0))) (positions) (0)) - 1 )) (positions))) (0)) < 100) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (0 <= ((@Znth Z) (i) (input) (0))) ”
  &&  “ (((@Znth Z) (i) (input) (0)) < 100) ”
  &&  “ (1 <= ((@Znth Z) (((@Znth Z) (i) (input) (0))) (positions) (0))) ”
  &&  “ (((@Znth Z) (((@Znth Z) (i) (input) (0))) (positions) (0)) <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (i >= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (((@Zlength Z) (positions)) = 100) ”
  &&  “ (((@Zlength Z) (bucket_ends)) = 100) ”
  &&  “ (((@Zlength (@option Z)) (output_mixed)) = 100) ”
  &&  “ ((-1) <= i) ”
  &&  “ (i < n) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.gt (100)) input ) ”
  &&  “ ((@Forall Z) (Z.le (0)) sorted ) ”
  &&  “ ((@Forall Z) (Z.gt (100)) sorted ) ”
  &&  “ ((@Forall Z) (Z.le (0)) positions ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) positions ) ”
  &&  “ ((i >= 0) -> (1 <= (Znth (Znth i input 0) positions 0))) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) ((@sublist (@option Z)) (n) (100) (output_mixed)) ) ”
  &&  “ (CountingPlacementProgress input positions bucket_ends output_mixed sorted i ) ”
  &&  (((( &( "output" ) ) + ((Znth ((@Znth Z) (i) (input) (0)) ((@replace_Znth Z) (((@Znth Z) (i) (input) (0))) (((Znth ((@Znth Z) (i) (input) (0)) positions 0) - 1 )) (positions)) 0) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.mixed_missing_i ( &( "output" ) ) (Znth ((@Znth Z) (i) (input) (0)) ((@replace_Znth Z) (((@Znth Z) (i) (input) (0))) (((Znth ((@Znth Z) (i) (input) (0)) positions 0) - 1 )) (positions)) 0) 0 100 output_mixed )
  **  (IntArray.full ( &( "count" ) ) 100 ((@replace_Znth Z) (((@Znth Z) (i) (input) (0))) (((Znth ((@Znth Z) (i) (input) (0)) positions 0) - 1 )) (positions)) )
  **  (IntArray.full a n input )
.

Definition sort_partial_solve_wit_13 :=
forall (input: (@list Z)) (a: Z) (n: Z) (sorted: (@list Z)) (live: (@list Z)) (bucket_starts: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (((@Zlength Z) (live)) = n)) (PreH7 : (((@Zlength Z) (bucket_starts)) = 100)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : ((@Forall Z) (Z.le (0)) sorted )) (PreH11 : ((@Forall Z) (Z.gt (100)) sorted )) (PreH12 : (CountingSorted input sorted )) (PreH13 : (CountingCopyProgress input sorted live i )),
  (IntArray.full a n live )
  **  (IntArray.seg ( &( "output" ) ) 0 n sorted )
  **  (IntArray.undef_seg ( &( "output" ) ) n 100 )
  **  (IntArray.full ( &( "count" ) ) 100 bucket_starts )
|--
  “ (i < n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (((@Zlength Z) (live)) = n) ”
  &&  “ (((@Zlength Z) (bucket_starts)) = 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ ((@Forall Z) (Z.le (0)) sorted ) ”
  &&  “ ((@Forall Z) (Z.gt (100)) sorted ) ”
  &&  “ (CountingSorted input sorted ) ”
  &&  “ (CountingCopyProgress input sorted live i ) ”
  &&  (((( &( "output" ) ) + (i * sizeof(INT)))) # Int  |-> (Znth (i - 0 ) sorted 0))
  **  (IntArray.missing_i ( &( "output" ) ) i 0 n sorted )
  **  (IntArray.full a n live )
  **  (IntArray.undef_seg ( &( "output" ) ) n 100 )
  **  (IntArray.full ( &( "count" ) ) 100 bucket_starts )
.

Definition sort_partial_solve_wit_14 :=
forall (input: (@list Z)) (a: Z) (n: Z) (sorted: (@list Z)) (live: (@list Z)) (bucket_starts: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (((@Zlength Z) (live)) = n)) (PreH7 : (((@Zlength Z) (bucket_starts)) = 100)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : ((@Forall Z) (Z.le (0)) sorted )) (PreH11 : ((@Forall Z) (Z.gt (100)) sorted )) (PreH12 : (CountingSorted input sorted )) (PreH13 : (CountingCopyProgress input sorted live i )),
  (IntArray.seg ( &( "output" ) ) 0 n sorted )
  **  (IntArray.full a n live )
  **  (IntArray.undef_seg ( &( "output" ) ) n 100 )
  **  (IntArray.full ( &( "count" ) ) 100 bucket_starts )
|--
  “ (i < n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (((@Zlength Z) (live)) = n) ”
  &&  “ (((@Zlength Z) (bucket_starts)) = 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ ((@Forall Z) (Z.le (0)) sorted ) ”
  &&  “ ((@Forall Z) (Z.gt (100)) sorted ) ”
  &&  “ (CountingSorted input sorted ) ”
  &&  “ (CountingCopyProgress input sorted live i ) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i a i 0 n live )
  **  (IntArray.seg ( &( "output" ) ) 0 n sorted )
  **  (IntArray.undef_seg ( &( "output" ) ) n 100 )
  **  (IntArray.full ( &( "count" ) ) 100 bucket_starts )
.

Module Type VC_Correct.


Axiom proof_of_sort_safety_wit_1 : sort_safety_wit_1.
Axiom proof_of_sort_safety_wit_2 : sort_safety_wit_2.
Axiom proof_of_sort_safety_wit_3 : sort_safety_wit_3.
Axiom proof_of_sort_safety_wit_4 : sort_safety_wit_4.
Axiom proof_of_sort_safety_wit_5 : sort_safety_wit_5.
Axiom proof_of_sort_safety_wit_6 : sort_safety_wit_6.
Axiom proof_of_sort_safety_wit_7 : sort_safety_wit_7.
Axiom proof_of_sort_safety_wit_8 : sort_safety_wit_8.
Axiom proof_of_sort_safety_wit_9 : sort_safety_wit_9.
Axiom proof_of_sort_safety_wit_10 : sort_safety_wit_10.
Axiom proof_of_sort_safety_wit_11 : sort_safety_wit_11.
Axiom proof_of_sort_safety_wit_12 : sort_safety_wit_12.
Axiom proof_of_sort_safety_wit_13 : sort_safety_wit_13.
Axiom proof_of_sort_safety_wit_14 : sort_safety_wit_14.
Axiom proof_of_sort_safety_wit_15 : sort_safety_wit_15.
Axiom proof_of_sort_safety_wit_16 : sort_safety_wit_16.
Axiom proof_of_sort_safety_wit_17 : sort_safety_wit_17.
Axiom proof_of_sort_safety_wit_18 : sort_safety_wit_18.
Axiom proof_of_sort_safety_wit_19 : sort_safety_wit_19.
Axiom proof_of_sort_safety_wit_20 : sort_safety_wit_20.
Axiom proof_of_sort_safety_wit_21 : sort_safety_wit_21.
Axiom proof_of_sort_safety_wit_22 : sort_safety_wit_22.
Axiom proof_of_sort_safety_wit_23 : sort_safety_wit_23.
Axiom proof_of_sort_safety_wit_24 : sort_safety_wit_24.
Axiom proof_of_sort_safety_wit_25 : sort_safety_wit_25.
Axiom proof_of_sort_safety_wit_26 : sort_safety_wit_26.
Axiom proof_of_sort_safety_wit_27 : sort_safety_wit_27.
Axiom proof_of_sort_entail_wit_1 : sort_entail_wit_1.
Axiom proof_of_sort_entail_wit_2 : sort_entail_wit_2.
Axiom proof_of_sort_entail_wit_3 : sort_entail_wit_3.
Axiom proof_of_sort_entail_wit_4 : sort_entail_wit_4.
Axiom proof_of_sort_entail_wit_5 : sort_entail_wit_5.
Axiom proof_of_sort_entail_wit_6 : sort_entail_wit_6.
Axiom proof_of_sort_entail_wit_7 : sort_entail_wit_7.
Axiom proof_of_sort_entail_wit_8 : sort_entail_wit_8.
Axiom proof_of_sort_entail_wit_9 : sort_entail_wit_9.
Axiom proof_of_sort_entail_wit_10 : sort_entail_wit_10.
Axiom proof_of_sort_entail_wit_11 : sort_entail_wit_11.
Axiom proof_of_sort_entail_wit_12 : sort_entail_wit_12.
Axiom proof_of_sort_entail_wit_13 : sort_entail_wit_13.
Axiom proof_of_sort_entail_wit_14 : sort_entail_wit_14.
Axiom proof_of_sort_return_wit_1 : sort_return_wit_1.
Axiom proof_of_sort_partial_solve_wit_1 : sort_partial_solve_wit_1.
Axiom proof_of_sort_partial_solve_wit_2 : sort_partial_solve_wit_2.
Axiom proof_of_sort_partial_solve_wit_3 : sort_partial_solve_wit_3.
Axiom proof_of_sort_partial_solve_wit_4 : sort_partial_solve_wit_4.
Axiom proof_of_sort_partial_solve_wit_5 : sort_partial_solve_wit_5.
Axiom proof_of_sort_partial_solve_wit_6 : sort_partial_solve_wit_6.
Axiom proof_of_sort_partial_solve_wit_7 : sort_partial_solve_wit_7.
Axiom proof_of_sort_partial_solve_wit_8 : sort_partial_solve_wit_8.
Axiom proof_of_sort_partial_solve_wit_9 : sort_partial_solve_wit_9.
Axiom proof_of_sort_partial_solve_wit_10 : sort_partial_solve_wit_10.
Axiom proof_of_sort_partial_solve_wit_11 : sort_partial_solve_wit_11.
Axiom proof_of_sort_partial_solve_wit_12 : sort_partial_solve_wit_12.
Axiom proof_of_sort_partial_solve_wit_13 : sort_partial_solve_wit_13.
Axiom proof_of_sort_partial_solve_wit_14 : sort_partial_solve_wit_14.

End VC_Correct.
