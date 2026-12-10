From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_lib.
Local Open Scope sac.

Module Specs.
Module huffman_cost.
Definition default : naive_C_Rules.Spec ([ * i32; i32], i32)%ctype :=
  fun F =>
ALL (weights_l: (@list Z)),
HoareFun ([ * i32; i32], i32)%ctype
  (fun '((_ as weights), (_ as n)) =>
  (“ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ (((@Zlength Z) (weights_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) weights_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) weights_l ) ”
  &&  (IntArray.full weights n weights_l )))
  (fun '((_ as weights), (_ as n)) retval =>
  (“ (HuffmanOptimalCost weights_l retval ) ”
  &&  (IntArray.full weights n weights_l )))
  F.
End huffman_cost.
End Specs.

Module FnPtrSpec.
Module huffman_cost.
Definition default : Assertion :=
  func_ptr_spec ( &( "huffman_cost" ) ) Specs.huffman_cost.default.
End huffman_cost.
End FnPtrSpec.

(*----- Function huffman_cost -----*)

Definition huffman_cost_safety_wit_1 :=
forall (weights_l: (@list Z)) (weights: Z) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 8)) (PreH3 : (((@Zlength Z) (weights_l)) = n)) (PreH4 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) weights_l )),
  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.undef_full ( &( "work" ) ) 8 )
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full weights n weights_l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition huffman_cost_safety_wit_2 :=
forall (weights_l: (@list Z)) (weights: Z) (n: Z) (copied: (@list Z)) (remaining: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Z) (weights_l)) = n)) (PreH5 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH6 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH7 : (weights_l = ((@app Z) (copied) (remaining)))) (PreH8 : (((@Zlength Z) (copied)) = i)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)),
  (IntArray.seg ( &( "work" ) ) 0 (i + 1 ) ((@app Z) (copied) (((@cons Z) ((Znth i weights_l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "work" ) ) (i + 1 ) n )
  **  (IntArray.full weights n weights_l )
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition huffman_cost_safety_wit_3 :=
forall (weights_l: (@list Z)) (weights: Z) (n: Z) (copied: (@list Z)) (remaining: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Z) (weights_l)) = n)) (PreH5 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH6 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH7 : (weights_l = ((@app Z) (copied) (remaining)))) (PreH8 : (((@Zlength Z) (copied)) = i)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)),
  (IntArray.seg ( &( "work" ) ) 0 (i + 1 ) ((@app Z) (copied) (((@cons Z) ((Znth i weights_l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "work" ) ) (i + 1 ) n )
  **  (IntArray.full weights n weights_l )
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition huffman_cost_safety_wit_4 :=
forall (weights_l: (@list Z)) (weights: Z) (n: Z) (copied: (@list Z)) (remaining: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Z) (weights_l)) = n)) (PreH5 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH6 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH7 : (weights_l = ((@app Z) (copied) (remaining)))) (PreH8 : (((@Zlength Z) (copied)) = i)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)),
  ((( &( "total" ) )) # Int  |->_)
  **  ((( &( "active" ) )) # Int  |-> n)
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full weights n weights_l )
  **  (IntArray.seg ( &( "work" ) ) 0 i copied )
  **  (IntArray.undef_seg ( &( "work" ) ) i n )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition huffman_cost_safety_wit_5 :=
forall (weights_l: (@list Z)) (weights: Z) (n: Z) (work_l: (@list Z)) (active: Z) (total: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 8)) (PreH3 : (((@Zlength Z) (weights_l)) = n)) (PreH4 : (((@Zlength Z) (work_l)) = n)) (PreH5 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH6 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH7 : (1 <= active)) (PreH8 : (active <= n)) (PreH9 : (0 <= total)) (PreH10 : (total <= 56000)) (PreH11 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH12 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH13 : (HuffmanProgress weights_l work_l active total )),
  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "active" ) )) # Int  |-> active)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray.full weights n weights_l )
  **  (IntArray.full ( &( "work" ) ) n work_l )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition huffman_cost_safety_wit_6 :=
forall (weights_l: (@list Z)) (weights: Z) (n: Z) (work_l: (@list Z)) (active: Z) (total: Z)  (PreH1 : (active > 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Z) (weights_l)) = n)) (PreH5 : (((@Zlength Z) (work_l)) = n)) (PreH6 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH7 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH8 : (1 <= active)) (PreH9 : (active <= n)) (PreH10 : (0 <= total)) (PreH11 : (total <= 56000)) (PreH12 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH13 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH14 : (HuffmanProgress weights_l work_l active total )),
  ((( &( "first" ) )) # Int  |->_)
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "active" ) )) # Int  |-> active)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray.full weights n weights_l )
  **  (IntArray.full ( &( "work" ) ) n work_l )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition huffman_cost_safety_wit_7 :=
forall (weights_l: (@list Z)) (weights: Z) (n: Z) (work_l: (@list Z)) (active: Z) (total: Z)  (PreH1 : (active > 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Z) (weights_l)) = n)) (PreH5 : (((@Zlength Z) (work_l)) = n)) (PreH6 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH7 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH8 : (1 <= active)) (PreH9 : (active <= n)) (PreH10 : (0 <= total)) (PreH11 : (total <= 56000)) (PreH12 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH13 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH14 : (HuffmanProgress weights_l work_l active total )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "first" ) )) # Int  |-> 0)
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "active" ) )) # Int  |-> active)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray.full weights n weights_l )
  **  (IntArray.full ( &( "work" ) ) n work_l )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition huffman_cost_safety_wit_8 :=
forall (weights_l: (@list Z)) (weights: Z) (n: Z) (work_l: (@list Z)) (active: Z) (i: Z) (first: Z) (total: Z)  (PreH1 : ((Znth i work_l 0) < (Znth first work_l 0))) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (i < active)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength Z) (weights_l)) = n)) (PreH8 : (((@Zlength Z) (work_l)) = n)) (PreH9 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH10 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH11 : (2 <= active)) (PreH12 : (active <= n)) (PreH13 : (1 <= i)) (PreH14 : (i <= active)) (PreH15 : (i <= n)) (PreH16 : (0 <= first)) (PreH17 : (first < i)) (PreH18 : (first < n)) (PreH19 : (0 <= total)) (PreH20 : (total <= 56000)) (PreH21 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH22 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH23 : (HuffmanProgress weights_l work_l active total )) (PreH24 : (HuffmanMinScan work_l i first )),
  (IntArray.full ( &( "work" ) ) n work_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "active" ) )) # Int  |-> active)
  **  ((( &( "first" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray.full weights n weights_l )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition huffman_cost_safety_wit_9 :=
forall (weights_l: (@list Z)) (weights: Z) (n: Z) (work_l: (@list Z)) (active: Z) (i: Z) (first: Z) (total: Z)  (PreH1 : ((Znth i work_l 0) < (Znth first work_l 0))) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (i < active)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength Z) (weights_l)) = n)) (PreH8 : (((@Zlength Z) (work_l)) = n)) (PreH9 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH10 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH11 : (2 <= active)) (PreH12 : (active <= n)) (PreH13 : (1 <= i)) (PreH14 : (i <= active)) (PreH15 : (i <= n)) (PreH16 : (0 <= first)) (PreH17 : (first < i)) (PreH18 : (first < n)) (PreH19 : (0 <= total)) (PreH20 : (total <= 56000)) (PreH21 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH22 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH23 : (HuffmanProgress weights_l work_l active total )) (PreH24 : (HuffmanMinScan work_l i first )),
  (IntArray.full ( &( "work" ) ) n work_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "active" ) )) # Int  |-> active)
  **  ((( &( "first" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray.full weights n weights_l )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition huffman_cost_safety_wit_10 :=
forall (weights_l: (@list Z)) (weights: Z) (n: Z) (work_l: (@list Z)) (active: Z) (i: Z) (first: Z) (total: Z)  (PreH1 : ((Znth i work_l 0) >= (Znth first work_l 0))) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (i < active)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength Z) (weights_l)) = n)) (PreH8 : (((@Zlength Z) (work_l)) = n)) (PreH9 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH10 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH11 : (2 <= active)) (PreH12 : (active <= n)) (PreH13 : (1 <= i)) (PreH14 : (i <= active)) (PreH15 : (i <= n)) (PreH16 : (0 <= first)) (PreH17 : (first < i)) (PreH18 : (first < n)) (PreH19 : (0 <= total)) (PreH20 : (total <= 56000)) (PreH21 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH22 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH23 : (HuffmanProgress weights_l work_l active total )) (PreH24 : (HuffmanMinScan work_l i first )),
  (IntArray.full ( &( "work" ) ) n work_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "active" ) )) # Int  |-> active)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray.full weights n weights_l )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition huffman_cost_safety_wit_11 :=
forall (weights_l: (@list Z)) (weights: Z) (n: Z) (work_l: (@list Z)) (active: Z) (i: Z) (first: Z) (total: Z)  (PreH1 : ((Znth i work_l 0) >= (Znth first work_l 0))) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (i < active)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength Z) (weights_l)) = n)) (PreH8 : (((@Zlength Z) (work_l)) = n)) (PreH9 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH10 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH11 : (2 <= active)) (PreH12 : (active <= n)) (PreH13 : (1 <= i)) (PreH14 : (i <= active)) (PreH15 : (i <= n)) (PreH16 : (0 <= first)) (PreH17 : (first < i)) (PreH18 : (first < n)) (PreH19 : (0 <= total)) (PreH20 : (total <= 56000)) (PreH21 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH22 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH23 : (HuffmanProgress weights_l work_l active total )) (PreH24 : (HuffmanMinScan work_l i first )),
  (IntArray.full ( &( "work" ) ) n work_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "active" ) )) # Int  |-> active)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray.full weights n weights_l )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition huffman_cost_safety_wit_12 :=
forall (weights_l: (@list Z)) (weights: Z) (n: Z) (work_l: (@list Z)) (active: Z) (i: Z) (first: Z) (total: Z)  (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Z) (weights_l)) = n)) (PreH5 : (((@Zlength Z) (work_l)) = n)) (PreH6 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH7 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH8 : (2 <= active)) (PreH9 : (active <= n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i <= n)) (PreH13 : (0 <= first)) (PreH14 : (first < i)) (PreH15 : (first < n)) (PreH16 : (0 <= total)) (PreH17 : (total <= 56000)) (PreH18 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH19 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH20 : (HuffmanProgress weights_l work_l active total )) (PreH21 : (HuffmanMinScan work_l i first )),
  (IntArray.full ( &( "work" ) ) n work_l )
  **  ((( &( "x" ) )) # Int  |-> (Znth first work_l 0))
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "active" ) )) # Int  |-> active)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray.full weights n weights_l )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
|--
  “ ((active - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (active - 1 )) ”
.

Definition huffman_cost_safety_wit_13 :=
forall (weights_l: (@list Z)) (weights: Z) (n: Z) (work_l: (@list Z)) (active: Z) (i: Z) (first: Z) (total: Z)  (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Z) (weights_l)) = n)) (PreH5 : (((@Zlength Z) (work_l)) = n)) (PreH6 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH7 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH8 : (2 <= active)) (PreH9 : (active <= n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i <= n)) (PreH13 : (0 <= first)) (PreH14 : (first < i)) (PreH15 : (first < n)) (PreH16 : (0 <= total)) (PreH17 : (total <= 56000)) (PreH18 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH19 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH20 : (HuffmanProgress weights_l work_l active total )) (PreH21 : (HuffmanMinScan work_l i first )),
  (IntArray.full ( &( "work" ) ) n work_l )
  **  ((( &( "x" ) )) # Int  |-> (Znth first work_l 0))
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "active" ) )) # Int  |-> active)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray.full weights n weights_l )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition huffman_cost_safety_wit_14 :=
forall (weights_l: (@list Z)) (weights: Z) (n: Z) (work_l: (@list Z)) (active: Z) (i: Z) (first: Z) (total: Z)  (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Z) (weights_l)) = n)) (PreH5 : (((@Zlength Z) (work_l)) = n)) (PreH6 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH7 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH8 : (2 <= active)) (PreH9 : (active <= n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i <= n)) (PreH13 : (0 <= first)) (PreH14 : (first < i)) (PreH15 : (first < n)) (PreH16 : (0 <= total)) (PreH17 : (total <= 56000)) (PreH18 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH19 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH20 : (HuffmanProgress weights_l work_l active total )) (PreH21 : (HuffmanMinScan work_l i first )),
  ((( &( "second" ) )) # Int  |->_)
  **  (IntArray.full ( &( "work" ) ) n ((@replace_Znth Z) (first) ((Znth (active - 1 ) work_l 0)) (work_l)) )
  **  ((( &( "x" ) )) # Int  |-> (Znth first work_l 0))
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "active" ) )) # Int  |-> (active - 1 ))
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray.full weights n weights_l )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition huffman_cost_safety_wit_15 :=
forall (weights_l: (@list Z)) (weights: Z) (n: Z) (work_l: (@list Z)) (active: Z) (i: Z) (first: Z) (total: Z)  (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Z) (weights_l)) = n)) (PreH5 : (((@Zlength Z) (work_l)) = n)) (PreH6 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH7 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH8 : (2 <= active)) (PreH9 : (active <= n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i <= n)) (PreH13 : (0 <= first)) (PreH14 : (first < i)) (PreH15 : (first < n)) (PreH16 : (0 <= total)) (PreH17 : (total <= 56000)) (PreH18 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH19 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH20 : (HuffmanProgress weights_l work_l active total )) (PreH21 : (HuffmanMinScan work_l i first )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "second" ) )) # Int  |-> 0)
  **  (IntArray.full ( &( "work" ) ) n ((@replace_Znth Z) (first) ((Znth (active - 1 ) work_l 0)) (work_l)) )
  **  ((( &( "x" ) )) # Int  |-> (Znth first work_l 0))
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "active" ) )) # Int  |-> (active - 1 ))
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray.full weights n weights_l )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition huffman_cost_safety_wit_16 :=
forall (weights_l: (@list Z)) (weights: Z) (n: Z) (work_l: (@list Z)) (active: Z) (i: Z) (first: Z) (second: Z) (x: Z) (total: Z)  (PreH1 : ((Znth i work_l 0) < (Znth second work_l 0))) (PreH2 : (i < active)) (PreH3 : (1 <= n)) (PreH4 : (n <= 8)) (PreH5 : (((@Zlength Z) (weights_l)) = n)) (PreH6 : (((@Zlength Z) (work_l)) = n)) (PreH7 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH8 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH9 : (1 <= active)) (PreH10 : (active < n)) (PreH11 : (1 <= i)) (PreH12 : (i <= active)) (PreH13 : (i < n)) (PreH14 : (0 <= first)) (PreH15 : (first < n)) (PreH16 : (0 <= second)) (PreH17 : (second < i)) (PreH18 : (second < n)) (PreH19 : (1 <= x)) (PreH20 : (x <= 8000)) (PreH21 : (0 <= total)) (PreH22 : (total <= 56000)) (PreH23 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH24 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH25 : (HuffmanFirstHeld weights_l work_l active x total )) (PreH26 : (HuffmanMinScan work_l i second )),
  (IntArray.full ( &( "work" ) ) n work_l )
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "active" ) )) # Int  |-> active)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray.full weights n weights_l )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition huffman_cost_safety_wit_17 :=
forall (weights_l: (@list Z)) (weights: Z) (n: Z) (work_l: (@list Z)) (active: Z) (i: Z) (first: Z) (second: Z) (x: Z) (total: Z)  (PreH1 : ((Znth i work_l 0) < (Znth second work_l 0))) (PreH2 : (i < active)) (PreH3 : (1 <= n)) (PreH4 : (n <= 8)) (PreH5 : (((@Zlength Z) (weights_l)) = n)) (PreH6 : (((@Zlength Z) (work_l)) = n)) (PreH7 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH8 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH9 : (1 <= active)) (PreH10 : (active < n)) (PreH11 : (1 <= i)) (PreH12 : (i <= active)) (PreH13 : (i < n)) (PreH14 : (0 <= first)) (PreH15 : (first < n)) (PreH16 : (0 <= second)) (PreH17 : (second < i)) (PreH18 : (second < n)) (PreH19 : (1 <= x)) (PreH20 : (x <= 8000)) (PreH21 : (0 <= total)) (PreH22 : (total <= 56000)) (PreH23 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH24 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH25 : (HuffmanFirstHeld weights_l work_l active x total )) (PreH26 : (HuffmanMinScan work_l i second )),
  (IntArray.full ( &( "work" ) ) n work_l )
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "active" ) )) # Int  |-> active)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray.full weights n weights_l )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition huffman_cost_safety_wit_18 :=
forall (weights_l: (@list Z)) (weights: Z) (n: Z) (work_l: (@list Z)) (active: Z) (i: Z) (first: Z) (second: Z) (x: Z) (total: Z)  (PreH1 : ((Znth i work_l 0) >= (Znth second work_l 0))) (PreH2 : (i < active)) (PreH3 : (1 <= n)) (PreH4 : (n <= 8)) (PreH5 : (((@Zlength Z) (weights_l)) = n)) (PreH6 : (((@Zlength Z) (work_l)) = n)) (PreH7 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH8 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH9 : (1 <= active)) (PreH10 : (active < n)) (PreH11 : (1 <= i)) (PreH12 : (i <= active)) (PreH13 : (i < n)) (PreH14 : (0 <= first)) (PreH15 : (first < n)) (PreH16 : (0 <= second)) (PreH17 : (second < i)) (PreH18 : (second < n)) (PreH19 : (1 <= x)) (PreH20 : (x <= 8000)) (PreH21 : (0 <= total)) (PreH22 : (total <= 56000)) (PreH23 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH24 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH25 : (HuffmanFirstHeld weights_l work_l active x total )) (PreH26 : (HuffmanMinScan work_l i second )),
  (IntArray.full ( &( "work" ) ) n work_l )
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "active" ) )) # Int  |-> active)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray.full weights n weights_l )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition huffman_cost_safety_wit_19 :=
forall (weights_l: (@list Z)) (weights: Z) (n: Z) (work_l: (@list Z)) (active: Z) (i: Z) (first: Z) (second: Z) (x: Z) (total: Z)  (PreH1 : ((Znth i work_l 0) >= (Znth second work_l 0))) (PreH2 : (i < active)) (PreH3 : (1 <= n)) (PreH4 : (n <= 8)) (PreH5 : (((@Zlength Z) (weights_l)) = n)) (PreH6 : (((@Zlength Z) (work_l)) = n)) (PreH7 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH8 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH9 : (1 <= active)) (PreH10 : (active < n)) (PreH11 : (1 <= i)) (PreH12 : (i <= active)) (PreH13 : (i < n)) (PreH14 : (0 <= first)) (PreH15 : (first < n)) (PreH16 : (0 <= second)) (PreH17 : (second < i)) (PreH18 : (second < n)) (PreH19 : (1 <= x)) (PreH20 : (x <= 8000)) (PreH21 : (0 <= total)) (PreH22 : (total <= 56000)) (PreH23 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH24 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH25 : (HuffmanFirstHeld weights_l work_l active x total )) (PreH26 : (HuffmanMinScan work_l i second )),
  (IntArray.full ( &( "work" ) ) n work_l )
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "active" ) )) # Int  |-> active)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray.full weights n weights_l )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition huffman_cost_safety_wit_20 :=
forall (weights_l: (@list Z)) (weights: Z) (n: Z) (work_l: (@list Z)) (active: Z) (i: Z) (first: Z) (second: Z) (x: Z) (total: Z)  (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Z) (weights_l)) = n)) (PreH5 : (((@Zlength Z) (work_l)) = n)) (PreH6 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH7 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH8 : (1 <= active)) (PreH9 : (active < n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i < n)) (PreH13 : (0 <= first)) (PreH14 : (first < n)) (PreH15 : (0 <= second)) (PreH16 : (second < i)) (PreH17 : (second < n)) (PreH18 : (1 <= x)) (PreH19 : (x <= 8000)) (PreH20 : (0 <= total)) (PreH21 : (total <= 56000)) (PreH22 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH23 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH24 : (HuffmanFirstHeld weights_l work_l active x total )) (PreH25 : (HuffmanMinScan work_l i second )),
  (IntArray.full ( &( "work" ) ) n work_l )
  **  ((( &( "y" ) )) # Int  |-> (Znth second work_l 0))
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "active" ) )) # Int  |-> active)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray.full weights n weights_l )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
|--
  “ ((active - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (active - 1 )) ”
.

Definition huffman_cost_safety_wit_21 :=
forall (weights_l: (@list Z)) (weights: Z) (n: Z) (work_l: (@list Z)) (active: Z) (i: Z) (first: Z) (second: Z) (x: Z) (total: Z)  (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Z) (weights_l)) = n)) (PreH5 : (((@Zlength Z) (work_l)) = n)) (PreH6 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH7 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH8 : (1 <= active)) (PreH9 : (active < n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i < n)) (PreH13 : (0 <= first)) (PreH14 : (first < n)) (PreH15 : (0 <= second)) (PreH16 : (second < i)) (PreH17 : (second < n)) (PreH18 : (1 <= x)) (PreH19 : (x <= 8000)) (PreH20 : (0 <= total)) (PreH21 : (total <= 56000)) (PreH22 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH23 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH24 : (HuffmanFirstHeld weights_l work_l active x total )) (PreH25 : (HuffmanMinScan work_l i second )),
  (IntArray.full ( &( "work" ) ) n work_l )
  **  ((( &( "y" ) )) # Int  |-> (Znth second work_l 0))
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "active" ) )) # Int  |-> active)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray.full weights n weights_l )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition huffman_cost_safety_wit_22 :=
(
forall (weights_l: (@list Z)) (weights: Z) (n: Z) (work_l: (@list Z)) (active: Z) (i: Z) (first: Z) (second: Z) (x: Z) (total: Z)  (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Z) (weights_l)) = n)) (PreH5 : (((@Zlength Z) (work_l)) = n)) (PreH6 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH7 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH8 : (1 <= active)) (PreH9 : (active < n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i < n)) (PreH13 : (0 <= first)) (PreH14 : (first < n)) (PreH15 : (0 <= second)) (PreH16 : (second < i)) (PreH17 : (second < n)) (PreH18 : (1 <= x)) (PreH19 : (x <= 8000)) (PreH20 : (0 <= total)) (PreH21 : (total <= 56000)) (PreH22 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH23 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH24 : (HuffmanFirstHeld weights_l work_l active x total )) (PreH25 : (HuffmanMinScan work_l i second )),
  ((( &( "merged" ) )) # Int  |->_)
  **  (IntArray.full ( &( "work" ) ) n ((@replace_Znth Z) (second) ((Znth (active - 1 ) work_l 0)) (work_l)) )
  **  ((( &( "y" ) )) # Int  |-> (Znth second work_l 0))
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "active" ) )) # Int  |-> (active - 1 ))
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray.full weights n weights_l )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
|--
  “ ((x + (Znth second work_l 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (x + (Znth second work_l 0) )) ”
) \/
(
forall (weights_l: (@list Z)) (weights: Z) (n: Z) (work_l: (@list Z)) (active: Z) (i: Z) (first: Z) (second: Z) (x: Z) (total: Z)  (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Z) (weights_l)) = n)) (PreH5 : (((@Zlength Z) (work_l)) = n)) (PreH6 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH7 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH8 : (1 <= active)) (PreH9 : (active < n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i < n)) (PreH13 : (0 <= first)) (PreH14 : (first < n)) (PreH15 : (0 <= second)) (PreH16 : (second < i)) (PreH17 : (second < n)) (PreH18 : (1 <= x)) (PreH19 : (x <= 8000)) (PreH20 : (0 <= total)) (PreH21 : (total <= 56000)) (PreH22 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH23 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH24 : (HuffmanFirstHeld weights_l work_l active x total )) (PreH25 : (HuffmanMinScan work_l i second )),
  ((( &( "merged" ) )) # Int  |->_)
  **  (IntArray.full ( &( "work" ) ) n ((@replace_Znth Z) (second) ((Znth (active - 1 ) work_l 0)) (work_l)) )
  **  ((( &( "y" ) )) # Int  |-> (Znth second work_l 0))
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "active" ) )) # Int  |-> (active - 1 ))
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray.full weights n weights_l )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
|--
  “ ((x + (Znth second work_l 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (x + (Znth second work_l 0) )) ”
).

Definition huffman_cost_safety_wit_22_split_goal_1 :=
forall (weights_l: (@list Z)) (weights: Z) (n: Z) (work_l: (@list Z)) (active: Z) (i: Z) (first: Z) (second: Z) (x: Z) (total: Z)  (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Z) (weights_l)) = n)) (PreH5 : (((@Zlength Z) (work_l)) = n)) (PreH6 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH7 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH8 : (1 <= active)) (PreH9 : (active < n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i < n)) (PreH13 : (0 <= first)) (PreH14 : (first < n)) (PreH15 : (0 <= second)) (PreH16 : (second < i)) (PreH17 : (second < n)) (PreH18 : (1 <= x)) (PreH19 : (x <= 8000)) (PreH20 : (0 <= total)) (PreH21 : (total <= 56000)) (PreH22 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH23 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH24 : (HuffmanFirstHeld weights_l work_l active x total )) (PreH25 : (HuffmanMinScan work_l i second )),
  ((( &( "merged" ) )) # Int  |->_)
  **  (IntArray.full ( &( "work" ) ) n ((@replace_Znth Z) (second) ((Znth (active - 1 ) work_l 0)) (work_l)) )
  **  ((( &( "y" ) )) # Int  |-> (Znth second work_l 0))
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "active" ) )) # Int  |-> (active - 1 ))
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray.full weights n weights_l )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
|--
  “ ((x + (Znth second work_l 0) ) <= INT_MAX) ”
.

Definition huffman_cost_safety_wit_22_split_goal_2 :=
forall (weights_l: (@list Z)) (weights: Z) (n: Z) (work_l: (@list Z)) (active: Z) (i: Z) (first: Z) (second: Z) (x: Z) (total: Z)  (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Z) (weights_l)) = n)) (PreH5 : (((@Zlength Z) (work_l)) = n)) (PreH6 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH7 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH8 : (1 <= active)) (PreH9 : (active < n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i < n)) (PreH13 : (0 <= first)) (PreH14 : (first < n)) (PreH15 : (0 <= second)) (PreH16 : (second < i)) (PreH17 : (second < n)) (PreH18 : (1 <= x)) (PreH19 : (x <= 8000)) (PreH20 : (0 <= total)) (PreH21 : (total <= 56000)) (PreH22 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH23 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH24 : (HuffmanFirstHeld weights_l work_l active x total )) (PreH25 : (HuffmanMinScan work_l i second )),
  ((( &( "merged" ) )) # Int  |->_)
  **  (IntArray.full ( &( "work" ) ) n ((@replace_Znth Z) (second) ((Znth (active - 1 ) work_l 0)) (work_l)) )
  **  ((( &( "y" ) )) # Int  |-> (Znth second work_l 0))
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "active" ) )) # Int  |-> (active - 1 ))
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray.full weights n weights_l )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
|--
  “ ((INT_MIN) <= (x + (Znth second work_l 0) )) ”
.

Definition huffman_cost_safety_wit_23 :=
(
forall (weights_l: (@list Z)) (weights: Z) (n: Z) (work_l: (@list Z)) (active: Z) (i: Z) (first: Z) (second: Z) (x: Z) (total: Z)  (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Z) (weights_l)) = n)) (PreH5 : (((@Zlength Z) (work_l)) = n)) (PreH6 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH7 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH8 : (1 <= active)) (PreH9 : (active < n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i < n)) (PreH13 : (0 <= first)) (PreH14 : (first < n)) (PreH15 : (0 <= second)) (PreH16 : (second < i)) (PreH17 : (second < n)) (PreH18 : (1 <= x)) (PreH19 : (x <= 8000)) (PreH20 : (0 <= total)) (PreH21 : (total <= 56000)) (PreH22 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH23 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH24 : (HuffmanFirstHeld weights_l work_l active x total )) (PreH25 : (HuffmanMinScan work_l i second )),
  ((( &( "merged" ) )) # Int  |-> (x + (Znth second work_l 0) ))
  **  (IntArray.full ( &( "work" ) ) n ((@replace_Znth Z) (second) ((Znth (active - 1 ) work_l 0)) (work_l)) )
  **  ((( &( "y" ) )) # Int  |-> (Znth second work_l 0))
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "active" ) )) # Int  |-> (active - 1 ))
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray.full weights n weights_l )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
|--
  “ ((total + (x + (Znth second work_l 0) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (total + (x + (Znth second work_l 0) ) )) ”
) \/
(
forall (weights_l: (@list Z)) (weights: Z) (n: Z) (work_l: (@list Z)) (active: Z) (i: Z) (first: Z) (second: Z) (x: Z) (total: Z)  (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Z) (weights_l)) = n)) (PreH5 : (((@Zlength Z) (work_l)) = n)) (PreH6 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH7 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH8 : (1 <= active)) (PreH9 : (active < n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i < n)) (PreH13 : (0 <= first)) (PreH14 : (first < n)) (PreH15 : (0 <= second)) (PreH16 : (second < i)) (PreH17 : (second < n)) (PreH18 : (1 <= x)) (PreH19 : (x <= 8000)) (PreH20 : (0 <= total)) (PreH21 : (total <= 56000)) (PreH22 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH23 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH24 : (HuffmanFirstHeld weights_l work_l active x total )) (PreH25 : (HuffmanMinScan work_l i second )),
  ((( &( "merged" ) )) # Int  |-> (x + (Znth second work_l 0) ))
  **  (IntArray.full ( &( "work" ) ) n ((@replace_Znth Z) (second) ((Znth (active - 1 ) work_l 0)) (work_l)) )
  **  ((( &( "y" ) )) # Int  |-> (Znth second work_l 0))
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "active" ) )) # Int  |-> (active - 1 ))
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray.full weights n weights_l )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
|--
  “ ((total + (x + (Znth second work_l 0) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (total + (x + (Znth second work_l 0) ) )) ”
).

Definition huffman_cost_safety_wit_23_split_goal_1 :=
forall (weights_l: (@list Z)) (weights: Z) (n: Z) (work_l: (@list Z)) (active: Z) (i: Z) (first: Z) (second: Z) (x: Z) (total: Z)  (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Z) (weights_l)) = n)) (PreH5 : (((@Zlength Z) (work_l)) = n)) (PreH6 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH7 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH8 : (1 <= active)) (PreH9 : (active < n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i < n)) (PreH13 : (0 <= first)) (PreH14 : (first < n)) (PreH15 : (0 <= second)) (PreH16 : (second < i)) (PreH17 : (second < n)) (PreH18 : (1 <= x)) (PreH19 : (x <= 8000)) (PreH20 : (0 <= total)) (PreH21 : (total <= 56000)) (PreH22 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH23 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH24 : (HuffmanFirstHeld weights_l work_l active x total )) (PreH25 : (HuffmanMinScan work_l i second )),
  ((( &( "merged" ) )) # Int  |-> (x + (Znth second work_l 0) ))
  **  (IntArray.full ( &( "work" ) ) n ((@replace_Znth Z) (second) ((Znth (active - 1 ) work_l 0)) (work_l)) )
  **  ((( &( "y" ) )) # Int  |-> (Znth second work_l 0))
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "active" ) )) # Int  |-> (active - 1 ))
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray.full weights n weights_l )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
|--
  “ ((total + (x + (Znth second work_l 0) ) ) <= INT_MAX) ”
.

Definition huffman_cost_safety_wit_23_split_goal_2 :=
forall (weights_l: (@list Z)) (weights: Z) (n: Z) (work_l: (@list Z)) (active: Z) (i: Z) (first: Z) (second: Z) (x: Z) (total: Z)  (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Z) (weights_l)) = n)) (PreH5 : (((@Zlength Z) (work_l)) = n)) (PreH6 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH7 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH8 : (1 <= active)) (PreH9 : (active < n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i < n)) (PreH13 : (0 <= first)) (PreH14 : (first < n)) (PreH15 : (0 <= second)) (PreH16 : (second < i)) (PreH17 : (second < n)) (PreH18 : (1 <= x)) (PreH19 : (x <= 8000)) (PreH20 : (0 <= total)) (PreH21 : (total <= 56000)) (PreH22 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH23 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH24 : (HuffmanFirstHeld weights_l work_l active x total )) (PreH25 : (HuffmanMinScan work_l i second )),
  ((( &( "merged" ) )) # Int  |-> (x + (Znth second work_l 0) ))
  **  (IntArray.full ( &( "work" ) ) n ((@replace_Znth Z) (second) ((Znth (active - 1 ) work_l 0)) (work_l)) )
  **  ((( &( "y" ) )) # Int  |-> (Znth second work_l 0))
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "active" ) )) # Int  |-> (active - 1 ))
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray.full weights n weights_l )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
|--
  “ ((INT_MIN) <= (total + (x + (Znth second work_l 0) ) )) ”
.

Definition huffman_cost_safety_wit_24 :=
forall (weights_l: (@list Z)) (weights: Z) (n: Z) (work_l: (@list Z)) (active: Z) (i: Z) (first: Z) (second: Z) (x: Z) (total: Z)  (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Z) (weights_l)) = n)) (PreH5 : (((@Zlength Z) (work_l)) = n)) (PreH6 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH7 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH8 : (1 <= active)) (PreH9 : (active < n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i < n)) (PreH13 : (0 <= first)) (PreH14 : (first < n)) (PreH15 : (0 <= second)) (PreH16 : (second < i)) (PreH17 : (second < n)) (PreH18 : (1 <= x)) (PreH19 : (x <= 8000)) (PreH20 : (0 <= total)) (PreH21 : (total <= 56000)) (PreH22 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH23 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH24 : (HuffmanFirstHeld weights_l work_l active x total )) (PreH25 : (HuffmanMinScan work_l i second )),
  (IntArray.full ( &( "work" ) ) n ((@replace_Znth Z) ((active - 1 )) ((x + (Znth second work_l 0) )) (((@replace_Znth Z) (second) ((Znth (active - 1 ) work_l 0)) (work_l)))) )
  **  ((( &( "merged" ) )) # Int  |-> (x + (Znth second work_l 0) ))
  **  ((( &( "y" ) )) # Int  |-> (Znth second work_l 0))
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "active" ) )) # Int  |-> (active - 1 ))
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "total" ) )) # Int  |-> (total + (x + (Znth second work_l 0) ) ))
  **  (IntArray.full weights n weights_l )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
|--
  “ (((active - 1 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((active - 1 ) + 1 )) ”
.

Definition huffman_cost_safety_wit_25 :=
forall (weights_l: (@list Z)) (weights: Z) (n: Z) (work_l: (@list Z)) (active: Z) (i: Z) (first: Z) (second: Z) (x: Z) (total: Z)  (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Z) (weights_l)) = n)) (PreH5 : (((@Zlength Z) (work_l)) = n)) (PreH6 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH7 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH8 : (1 <= active)) (PreH9 : (active < n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i < n)) (PreH13 : (0 <= first)) (PreH14 : (first < n)) (PreH15 : (0 <= second)) (PreH16 : (second < i)) (PreH17 : (second < n)) (PreH18 : (1 <= x)) (PreH19 : (x <= 8000)) (PreH20 : (0 <= total)) (PreH21 : (total <= 56000)) (PreH22 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH23 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH24 : (HuffmanFirstHeld weights_l work_l active x total )) (PreH25 : (HuffmanMinScan work_l i second )),
  (IntArray.full ( &( "work" ) ) n ((@replace_Znth Z) ((active - 1 )) ((x + (Znth second work_l 0) )) (((@replace_Znth Z) (second) ((Znth (active - 1 ) work_l 0)) (work_l)))) )
  **  ((( &( "merged" ) )) # Int  |-> (x + (Znth second work_l 0) ))
  **  ((( &( "y" ) )) # Int  |-> (Znth second work_l 0))
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "active" ) )) # Int  |-> (active - 1 ))
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "total" ) )) # Int  |-> (total + (x + (Znth second work_l 0) ) ))
  **  (IntArray.full weights n weights_l )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition huffman_cost_entail_wit_1 :=
(
forall (weights_l: (@list Z)) (weights: Z) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 8)) (PreH3 : (((@Zlength Z) (weights_l)) = n)) (PreH4 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) weights_l )),
  (IntArray.undef_full ( &( "work" ) ) 8 )
  **  (IntArray.full weights n weights_l )
|--
  EX (copied: (@list Z))  (remaining: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ (((@Zlength Z) (weights_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) weights_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) weights_l ) ”
  &&  “ (weights_l = ((@app Z) (copied) (remaining))) ”
  &&  “ (((@Zlength Z) (copied)) = 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  (IntArray.full weights n weights_l )
  **  (IntArray.seg ( &( "work" ) ) 0 0 copied )
  **  (IntArray.undef_seg ( &( "work" ) ) 0 n )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
) \/
(
forall (weights_l: (@list Z)) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 8)) (PreH3 : (((@Zlength Z) (weights_l)) = n)) (PreH4 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) weights_l )),
  (IntArray.undef_full ( &( "work" ) ) 8 )
|--
  EX (remaining: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ (((@Zlength Z) (weights_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) weights_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) weights_l ) ”
  &&  “ (weights_l = ((@app Z) ((@nil Z)) (remaining))) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  (IntArray.undef_seg ( &( "work" ) ) 0 n )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
).

Definition huffman_cost_entail_wit_2 :=
(
forall (weights_l: (@list Z)) (weights: Z) (n: Z) (copied: (@list Z)) (remaining: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Z) (weights_l)) = n)) (PreH5 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH6 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH7 : (weights_l = ((@app Z) (copied) (remaining)))) (PreH8 : (((@Zlength Z) (copied)) = i)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)),
  (IntArray.seg ( &( "work" ) ) 0 (i + 1 ) ((@app Z) (copied) (((@cons Z) ((Znth i weights_l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "work" ) ) (i + 1 ) n )
  **  (IntArray.full weights n weights_l )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
|--
  EX (copied_2: (@list Z))  (remaining_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ (((@Zlength Z) (weights_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) weights_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) weights_l ) ”
  &&  “ (weights_l = ((@app Z) (copied_2) (remaining_2))) ”
  &&  “ (((@Zlength Z) (copied_2)) = (i + 1 )) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  (IntArray.full weights n weights_l )
  **  (IntArray.seg ( &( "work" ) ) 0 (i + 1 ) copied_2 )
  **  (IntArray.undef_seg ( &( "work" ) ) (i + 1 ) n )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
) \/
(
forall (weights_l: (@list Z)) (n: Z) (copied: (@list Z)) (remaining: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Z) (weights_l)) = n)) (PreH5 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH6 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH7 : (weights_l = ((@app Z) (copied) (remaining)))) (PreH8 : (((@Zlength Z) (copied)) = i)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)),
  TT && emp 
|--
  EX (remaining_2: (@list Z)) ,
  “ (((@app Z) (copied) (remaining)) = ((@app Z) (((@app Z) (copied) (((@cons Z) ((Znth ((@Zlength Z) (copied)) ((@app Z) (copied) (remaining)) 0)) ((@nil Z)))))) (remaining_2))) ”
  &&  “ (((@Zlength Z) (((@app Z) (copied) (((@cons Z) ((Znth ((@Zlength Z) (copied)) ((@app Z) (copied) (remaining)) 0)) ((@nil Z))))))) = (((@Zlength Z) (copied)) + 1 )) ”
  &&  “ (0 <= (((@Zlength Z) (copied)) + 1 )) ”
  &&  “ ((((@Zlength Z) (copied)) + 1 ) <= ((@Zlength Z) (((@app Z) (copied) (remaining))))) ”
  &&  emp
).

Definition huffman_cost_entail_wit_3 :=
(
forall (weights_l: (@list Z)) (weights: Z) (n: Z) (copied: (@list Z)) (remaining: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Z) (weights_l)) = n)) (PreH5 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH6 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH7 : (weights_l = ((@app Z) (copied) (remaining)))) (PreH8 : (((@Zlength Z) (copied)) = i)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)),
  (IntArray.full weights n weights_l )
  **  (IntArray.seg ( &( "work" ) ) 0 i copied )
  **  (IntArray.undef_seg ( &( "work" ) ) i n )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
|--
  EX (work_l: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ (((@Zlength Z) (weights_l)) = n) ”
  &&  “ (((@Zlength Z) (work_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) weights_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) weights_l ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 56000) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (n) (work_l)) ) ”
  &&  “ ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (n) (work_l)) ) ”
  &&  “ (HuffmanProgress weights_l work_l n 0 ) ”
  &&  (IntArray.full weights n weights_l )
  **  (IntArray.full ( &( "work" ) ) n work_l )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
) \/
(
forall (weights_l: (@list Z)) (n: Z) (copied: (@list Z)) (remaining: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Z) (weights_l)) = n)) (PreH5 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH6 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH7 : (weights_l = ((@app Z) (copied) (remaining)))) (PreH8 : (((@Zlength Z) (copied)) = i)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)),
  TT && emp 
|--
  “ (HuffmanProgress weights_l copied n 0 ) ”
  &&  “ ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (n) (copied)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (n) (copied)) ) ”
  &&  emp
).

Definition huffman_cost_entail_wit_3_split_goal_1 :=
forall (weights_l: (@list Z)) (n: Z) (copied: (@list Z)) (remaining: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Z) (weights_l)) = n)) (PreH5 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH6 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH7 : (weights_l = ((@app Z) (copied) (remaining)))) (PreH8 : (((@Zlength Z) (copied)) = i)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)),
  (HuffmanProgress weights_l copied n 0 )
.

Definition huffman_cost_entail_wit_3_split_goal_2 :=
forall (weights_l: (@list Z)) (n: Z) (copied: (@list Z)) (remaining: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Z) (weights_l)) = n)) (PreH5 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH6 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH7 : (weights_l = ((@app Z) (copied) (remaining)))) (PreH8 : (((@Zlength Z) (copied)) = i)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)),
  ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (n) (copied)) )
.

Definition huffman_cost_entail_wit_3_split_goal_3 :=
forall (weights_l: (@list Z)) (n: Z) (copied: (@list Z)) (remaining: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Z) (weights_l)) = n)) (PreH5 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH6 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH7 : (weights_l = ((@app Z) (copied) (remaining)))) (PreH8 : (((@Zlength Z) (copied)) = i)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)),
  ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (n) (copied)) )
.

Definition huffman_cost_entail_wit_4 :=
(
forall (weights_l: (@list Z)) (weights: Z) (n: Z) (work_l: (@list Z)) (active: Z) (total: Z)  (PreH1 : (active > 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Z) (weights_l)) = n)) (PreH5 : (((@Zlength Z) (work_l)) = n)) (PreH6 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH7 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH8 : (1 <= active)) (PreH9 : (active <= n)) (PreH10 : (0 <= total)) (PreH11 : (total <= 56000)) (PreH12 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH13 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH14 : (HuffmanProgress weights_l work_l active total )),
  (IntArray.full weights n weights_l )
  **  (IntArray.full ( &( "work" ) ) n work_l )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
|--
  EX (work_l_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ (((@Zlength Z) (weights_l)) = n) ”
  &&  “ (((@Zlength Z) (work_l_2)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) weights_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) weights_l ) ”
  &&  “ (2 <= active) ”
  &&  “ (active <= n) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= active) ”
  &&  “ (1 <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < 1) ”
  &&  “ (0 < n) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 56000) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l_2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l_2)) ) ”
  &&  “ (HuffmanProgress weights_l work_l_2 active total ) ”
  &&  “ (HuffmanMinScan work_l_2 1 0 ) ”
  &&  (IntArray.full weights n weights_l )
  **  (IntArray.full ( &( "work" ) ) n work_l_2 )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
) \/
(
forall (weights_l: (@list Z)) (n: Z) (work_l: (@list Z)) (active: Z) (total: Z)  (PreH1 : (active > 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Z) (weights_l)) = n)) (PreH5 : (((@Zlength Z) (work_l)) = n)) (PreH6 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH7 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH8 : (1 <= active)) (PreH9 : (active <= n)) (PreH10 : (0 <= total)) (PreH11 : (total <= 56000)) (PreH12 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH13 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH14 : (HuffmanProgress weights_l work_l active total )),
  TT && emp 
|--
  “ (HuffmanMinScan work_l 1 0 ) ”
  &&  emp
).

Definition huffman_cost_entail_wit_4_split_goal_1 :=
forall (weights_l: (@list Z)) (n: Z) (work_l: (@list Z)) (active: Z) (total: Z)  (PreH1 : (active > 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Z) (weights_l)) = n)) (PreH5 : (((@Zlength Z) (work_l)) = n)) (PreH6 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH7 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH8 : (1 <= active)) (PreH9 : (active <= n)) (PreH10 : (0 <= total)) (PreH11 : (total <= 56000)) (PreH12 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH13 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH14 : (HuffmanProgress weights_l work_l active total )),
  (HuffmanMinScan work_l 1 0 )
.

Definition huffman_cost_entail_wit_5 :=
forall (weights_l: (@list Z)) (weights: Z) (n: Z) (work_l: (@list Z)) (active: Z) (i: Z) (first: Z) (total: Z)  (PreH1 : (i < active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Z) (weights_l)) = n)) (PreH5 : (((@Zlength Z) (work_l)) = n)) (PreH6 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH7 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH8 : (2 <= active)) (PreH9 : (active <= n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i <= n)) (PreH13 : (0 <= first)) (PreH14 : (first < i)) (PreH15 : (first < n)) (PreH16 : (0 <= total)) (PreH17 : (total <= 56000)) (PreH18 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH19 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH20 : (HuffmanProgress weights_l work_l active total )) (PreH21 : (HuffmanMinScan work_l i first )),
  (IntArray.full weights n weights_l )
  **  (IntArray.full ( &( "work" ) ) n work_l )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
|--
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i < active) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ (((@Zlength Z) (weights_l)) = n) ”
  &&  “ (((@Zlength Z) (work_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) weights_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) weights_l ) ”
  &&  “ (2 <= active) ”
  &&  “ (active <= n) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= active) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= first) ”
  &&  “ (first < i) ”
  &&  “ (first < n) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 56000) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) ) ”
  &&  “ ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) ) ”
  &&  “ (HuffmanProgress weights_l work_l active total ) ”
  &&  “ (HuffmanMinScan work_l i first ) ”
  &&  (IntArray.full weights n weights_l )
  **  (IntArray.full ( &( "work" ) ) n work_l )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
.

Definition huffman_cost_entail_wit_6_1 :=
(
forall (weights_l: (@list Z)) (weights: Z) (n: Z) (work_l: (@list Z)) (active: Z) (i: Z) (first: Z) (total: Z)  (PreH1 : ((Znth i work_l 0) < (Znth first work_l 0))) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (i < active)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength Z) (weights_l)) = n)) (PreH8 : (((@Zlength Z) (work_l)) = n)) (PreH9 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH10 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH11 : (2 <= active)) (PreH12 : (active <= n)) (PreH13 : (1 <= i)) (PreH14 : (i <= active)) (PreH15 : (i <= n)) (PreH16 : (0 <= first)) (PreH17 : (first < i)) (PreH18 : (first < n)) (PreH19 : (0 <= total)) (PreH20 : (total <= 56000)) (PreH21 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH22 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH23 : (HuffmanProgress weights_l work_l active total )) (PreH24 : (HuffmanMinScan work_l i first )),
  (IntArray.full ( &( "work" ) ) n work_l )
  **  (IntArray.full weights n weights_l )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
|--
  EX (work_l_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ (((@Zlength Z) (weights_l)) = n) ”
  &&  “ (((@Zlength Z) (work_l_2)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) weights_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) weights_l ) ”
  &&  “ (2 <= active) ”
  &&  “ (active <= n) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= active) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < (i + 1 )) ”
  &&  “ (i < n) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 56000) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l_2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l_2)) ) ”
  &&  “ (HuffmanProgress weights_l work_l_2 active total ) ”
  &&  “ (HuffmanMinScan work_l_2 (i + 1 ) i ) ”
  &&  (IntArray.full weights n weights_l )
  **  (IntArray.full ( &( "work" ) ) n work_l_2 )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
) \/
(
forall (weights_l: (@list Z)) (n: Z) (work_l: (@list Z)) (active: Z) (i: Z) (first: Z) (total: Z)  (PreH1 : ((Znth i work_l 0) < (Znth first work_l 0))) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (i < active)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength Z) (weights_l)) = n)) (PreH8 : (((@Zlength Z) (work_l)) = n)) (PreH9 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH10 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH11 : (2 <= active)) (PreH12 : (active <= n)) (PreH13 : (1 <= i)) (PreH14 : (i <= active)) (PreH15 : (i <= n)) (PreH16 : (0 <= first)) (PreH17 : (first < i)) (PreH18 : (first < n)) (PreH19 : (0 <= total)) (PreH20 : (total <= 56000)) (PreH21 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH22 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH23 : (HuffmanProgress weights_l work_l active total )) (PreH24 : (HuffmanMinScan work_l i first )),
  TT && emp 
|--
  “ (HuffmanMinScan work_l (i + 1 ) i ) ”
  &&  emp
).

Definition huffman_cost_entail_wit_6_1_split_goal_1 :=
forall (weights_l: (@list Z)) (n: Z) (work_l: (@list Z)) (active: Z) (i: Z) (first: Z) (total: Z)  (PreH1 : ((Znth i work_l 0) < (Znth first work_l 0))) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (i < active)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength Z) (weights_l)) = n)) (PreH8 : (((@Zlength Z) (work_l)) = n)) (PreH9 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH10 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH11 : (2 <= active)) (PreH12 : (active <= n)) (PreH13 : (1 <= i)) (PreH14 : (i <= active)) (PreH15 : (i <= n)) (PreH16 : (0 <= first)) (PreH17 : (first < i)) (PreH18 : (first < n)) (PreH19 : (0 <= total)) (PreH20 : (total <= 56000)) (PreH21 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH22 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH23 : (HuffmanProgress weights_l work_l active total )) (PreH24 : (HuffmanMinScan work_l i first )),
  (HuffmanMinScan work_l (i + 1 ) i )
.

Definition huffman_cost_entail_wit_6_2 :=
(
forall (weights_l: (@list Z)) (weights: Z) (n: Z) (work_l: (@list Z)) (active: Z) (i: Z) (first: Z) (total: Z)  (PreH1 : ((Znth i work_l 0) >= (Znth first work_l 0))) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (i < active)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength Z) (weights_l)) = n)) (PreH8 : (((@Zlength Z) (work_l)) = n)) (PreH9 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH10 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH11 : (2 <= active)) (PreH12 : (active <= n)) (PreH13 : (1 <= i)) (PreH14 : (i <= active)) (PreH15 : (i <= n)) (PreH16 : (0 <= first)) (PreH17 : (first < i)) (PreH18 : (first < n)) (PreH19 : (0 <= total)) (PreH20 : (total <= 56000)) (PreH21 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH22 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH23 : (HuffmanProgress weights_l work_l active total )) (PreH24 : (HuffmanMinScan work_l i first )),
  (IntArray.full ( &( "work" ) ) n work_l )
  **  (IntArray.full weights n weights_l )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
|--
  EX (work_l_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ (((@Zlength Z) (weights_l)) = n) ”
  &&  “ (((@Zlength Z) (work_l_2)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) weights_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) weights_l ) ”
  &&  “ (2 <= active) ”
  &&  “ (active <= n) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= active) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= first) ”
  &&  “ (first < (i + 1 )) ”
  &&  “ (first < n) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 56000) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l_2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l_2)) ) ”
  &&  “ (HuffmanProgress weights_l work_l_2 active total ) ”
  &&  “ (HuffmanMinScan work_l_2 (i + 1 ) first ) ”
  &&  (IntArray.full weights n weights_l )
  **  (IntArray.full ( &( "work" ) ) n work_l_2 )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
) \/
(
forall (weights_l: (@list Z)) (n: Z) (work_l: (@list Z)) (active: Z) (i: Z) (first: Z) (total: Z)  (PreH1 : ((Znth i work_l 0) >= (Znth first work_l 0))) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (i < active)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength Z) (weights_l)) = n)) (PreH8 : (((@Zlength Z) (work_l)) = n)) (PreH9 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH10 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH11 : (2 <= active)) (PreH12 : (active <= n)) (PreH13 : (1 <= i)) (PreH14 : (i <= active)) (PreH15 : (i <= n)) (PreH16 : (0 <= first)) (PreH17 : (first < i)) (PreH18 : (first < n)) (PreH19 : (0 <= total)) (PreH20 : (total <= 56000)) (PreH21 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH22 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH23 : (HuffmanProgress weights_l work_l active total )) (PreH24 : (HuffmanMinScan work_l i first )),
  TT && emp 
|--
  “ (HuffmanMinScan work_l (i + 1 ) first ) ”
  &&  emp
).

Definition huffman_cost_entail_wit_6_2_split_goal_1 :=
forall (weights_l: (@list Z)) (n: Z) (work_l: (@list Z)) (active: Z) (i: Z) (first: Z) (total: Z)  (PreH1 : ((Znth i work_l 0) >= (Znth first work_l 0))) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (i < active)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength Z) (weights_l)) = n)) (PreH8 : (((@Zlength Z) (work_l)) = n)) (PreH9 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH10 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH11 : (2 <= active)) (PreH12 : (active <= n)) (PreH13 : (1 <= i)) (PreH14 : (i <= active)) (PreH15 : (i <= n)) (PreH16 : (0 <= first)) (PreH17 : (first < i)) (PreH18 : (first < n)) (PreH19 : (0 <= total)) (PreH20 : (total <= 56000)) (PreH21 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH22 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH23 : (HuffmanProgress weights_l work_l active total )) (PreH24 : (HuffmanMinScan work_l i first )),
  (HuffmanMinScan work_l (i + 1 ) first )
.

Definition huffman_cost_entail_wit_7 :=
(
forall (weights_l: (@list Z)) (weights: Z) (n: Z) (work_l: (@list Z)) (active: Z) (i: Z) (first: Z) (total: Z)  (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Z) (weights_l)) = n)) (PreH5 : (((@Zlength Z) (work_l)) = n)) (PreH6 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH7 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH8 : (2 <= active)) (PreH9 : (active <= n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i <= n)) (PreH13 : (0 <= first)) (PreH14 : (first < i)) (PreH15 : (first < n)) (PreH16 : (0 <= total)) (PreH17 : (total <= 56000)) (PreH18 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH19 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH20 : (HuffmanProgress weights_l work_l active total )) (PreH21 : (HuffmanMinScan work_l i first )),
  (IntArray.full ( &( "work" ) ) n ((@replace_Znth Z) (first) ((Znth (active - 1 ) work_l 0)) (work_l)) )
  **  (IntArray.full weights n weights_l )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
|--
  EX (work_l_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ (((@Zlength Z) (weights_l)) = n) ”
  &&  “ (((@Zlength Z) (work_l_2)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) weights_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) weights_l ) ”
  &&  “ (1 <= (active - 1 )) ”
  &&  “ ((active - 1 ) < n) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (active - 1 )) ”
  &&  “ (1 < n) ”
  &&  “ (0 <= first) ”
  &&  “ (first < n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < 1) ”
  &&  “ (0 < n) ”
  &&  “ (1 <= (Znth first work_l 0)) ”
  &&  “ ((Znth first work_l 0) <= 8000) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 56000) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) ((active - 1 )) (work_l_2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) ((active - 1 )) (work_l_2)) ) ”
  &&  “ (HuffmanFirstHeld weights_l work_l_2 (active - 1 ) (Znth first work_l 0) total ) ”
  &&  “ (HuffmanMinScan work_l_2 1 0 ) ”
  &&  (IntArray.full weights n weights_l )
  **  (IntArray.full ( &( "work" ) ) n work_l_2 )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
) \/
(
forall (weights_l: (@list Z)) (n: Z) (work_l: (@list Z)) (active: Z) (i: Z) (first: Z) (total: Z)  (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Z) (weights_l)) = n)) (PreH5 : (((@Zlength Z) (work_l)) = n)) (PreH6 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH7 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH8 : (2 <= active)) (PreH9 : (active <= n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i <= n)) (PreH13 : (0 <= first)) (PreH14 : (first < i)) (PreH15 : (first < n)) (PreH16 : (0 <= total)) (PreH17 : (total <= 56000)) (PreH18 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH19 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH20 : (HuffmanProgress weights_l work_l active total )) (PreH21 : (HuffmanMinScan work_l i first )),
  TT && emp 
|--
  “ (HuffmanMinScan ((@replace_Znth Z) (first) ((Znth (active - 1 ) work_l 0)) (work_l)) 1 0 ) ”
  &&  “ (HuffmanFirstHeld weights_l ((@replace_Znth Z) (first) ((Znth (active - 1 ) work_l 0)) (work_l)) (active - 1 ) (Znth first work_l 0) total ) ”
  &&  “ ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) ((active - 1 )) (((@replace_Znth Z) (first) ((Znth (active - 1 ) work_l 0)) (work_l)))) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) ((active - 1 )) (((@replace_Znth Z) (first) ((Znth (active - 1 ) work_l 0)) (work_l)))) ) ”
  &&  “ ((Znth first work_l 0) <= 8000) ”
  &&  “ (1 <= (Znth first work_l 0)) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (first) ((Znth (active - 1 ) work_l 0)) (work_l)))) = n) ”
  &&  emp
).

Definition huffman_cost_entail_wit_7_split_goal_1 :=
forall (weights_l: (@list Z)) (n: Z) (work_l: (@list Z)) (active: Z) (i: Z) (first: Z) (total: Z)  (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Z) (weights_l)) = n)) (PreH5 : (((@Zlength Z) (work_l)) = n)) (PreH6 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH7 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH8 : (2 <= active)) (PreH9 : (active <= n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i <= n)) (PreH13 : (0 <= first)) (PreH14 : (first < i)) (PreH15 : (first < n)) (PreH16 : (0 <= total)) (PreH17 : (total <= 56000)) (PreH18 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH19 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH20 : (HuffmanProgress weights_l work_l active total )) (PreH21 : (HuffmanMinScan work_l i first )),
  (HuffmanMinScan ((@replace_Znth Z) (first) ((Znth (active - 1 ) work_l 0)) (work_l)) 1 0 )
.

Definition huffman_cost_entail_wit_7_split_goal_2 :=
forall (weights_l: (@list Z)) (n: Z) (work_l: (@list Z)) (active: Z) (i: Z) (first: Z) (total: Z)  (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Z) (weights_l)) = n)) (PreH5 : (((@Zlength Z) (work_l)) = n)) (PreH6 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH7 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH8 : (2 <= active)) (PreH9 : (active <= n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i <= n)) (PreH13 : (0 <= first)) (PreH14 : (first < i)) (PreH15 : (first < n)) (PreH16 : (0 <= total)) (PreH17 : (total <= 56000)) (PreH18 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH19 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH20 : (HuffmanProgress weights_l work_l active total )) (PreH21 : (HuffmanMinScan work_l i first )),
  (HuffmanFirstHeld weights_l ((@replace_Znth Z) (first) ((Znth (active - 1 ) work_l 0)) (work_l)) (active - 1 ) (Znth first work_l 0) total )
.

Definition huffman_cost_entail_wit_7_split_goal_3 :=
forall (weights_l: (@list Z)) (n: Z) (work_l: (@list Z)) (active: Z) (i: Z) (first: Z) (total: Z)  (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Z) (weights_l)) = n)) (PreH5 : (((@Zlength Z) (work_l)) = n)) (PreH6 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH7 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH8 : (2 <= active)) (PreH9 : (active <= n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i <= n)) (PreH13 : (0 <= first)) (PreH14 : (first < i)) (PreH15 : (first < n)) (PreH16 : (0 <= total)) (PreH17 : (total <= 56000)) (PreH18 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH19 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH20 : (HuffmanProgress weights_l work_l active total )) (PreH21 : (HuffmanMinScan work_l i first )),
  ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) ((active - 1 )) (((@replace_Znth Z) (first) ((Znth (active - 1 ) work_l 0)) (work_l)))) )
.

Definition huffman_cost_entail_wit_7_split_goal_4 :=
forall (weights_l: (@list Z)) (n: Z) (work_l: (@list Z)) (active: Z) (i: Z) (first: Z) (total: Z)  (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Z) (weights_l)) = n)) (PreH5 : (((@Zlength Z) (work_l)) = n)) (PreH6 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH7 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH8 : (2 <= active)) (PreH9 : (active <= n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i <= n)) (PreH13 : (0 <= first)) (PreH14 : (first < i)) (PreH15 : (first < n)) (PreH16 : (0 <= total)) (PreH17 : (total <= 56000)) (PreH18 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH19 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH20 : (HuffmanProgress weights_l work_l active total )) (PreH21 : (HuffmanMinScan work_l i first )),
  ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) ((active - 1 )) (((@replace_Znth Z) (first) ((Znth (active - 1 ) work_l 0)) (work_l)))) )
.

Definition huffman_cost_entail_wit_7_split_goal_5 :=
forall (weights_l: (@list Z)) (n: Z) (work_l: (@list Z)) (active: Z) (i: Z) (first: Z) (total: Z)  (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Z) (weights_l)) = n)) (PreH5 : (((@Zlength Z) (work_l)) = n)) (PreH6 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH7 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH8 : (2 <= active)) (PreH9 : (active <= n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i <= n)) (PreH13 : (0 <= first)) (PreH14 : (first < i)) (PreH15 : (first < n)) (PreH16 : (0 <= total)) (PreH17 : (total <= 56000)) (PreH18 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH19 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH20 : (HuffmanProgress weights_l work_l active total )) (PreH21 : (HuffmanMinScan work_l i first )),
  ((Znth first work_l 0) <= 8000)
.

Definition huffman_cost_entail_wit_7_split_goal_6 :=
forall (weights_l: (@list Z)) (n: Z) (work_l: (@list Z)) (active: Z) (i: Z) (first: Z) (total: Z)  (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Z) (weights_l)) = n)) (PreH5 : (((@Zlength Z) (work_l)) = n)) (PreH6 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH7 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH8 : (2 <= active)) (PreH9 : (active <= n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i <= n)) (PreH13 : (0 <= first)) (PreH14 : (first < i)) (PreH15 : (first < n)) (PreH16 : (0 <= total)) (PreH17 : (total <= 56000)) (PreH18 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH19 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH20 : (HuffmanProgress weights_l work_l active total )) (PreH21 : (HuffmanMinScan work_l i first )),
  (1 <= (Znth first work_l 0))
.

Definition huffman_cost_entail_wit_7_split_goal_7 :=
forall (weights_l: (@list Z)) (n: Z) (work_l: (@list Z)) (active: Z) (i: Z) (first: Z) (total: Z)  (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Z) (weights_l)) = n)) (PreH5 : (((@Zlength Z) (work_l)) = n)) (PreH6 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH7 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH8 : (2 <= active)) (PreH9 : (active <= n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i <= n)) (PreH13 : (0 <= first)) (PreH14 : (first < i)) (PreH15 : (first < n)) (PreH16 : (0 <= total)) (PreH17 : (total <= 56000)) (PreH18 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH19 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH20 : (HuffmanProgress weights_l work_l active total )) (PreH21 : (HuffmanMinScan work_l i first )),
  (((@Zlength Z) (((@replace_Znth Z) (first) ((Znth (active - 1 ) work_l 0)) (work_l)))) = n)
.

Definition huffman_cost_entail_wit_8_1 :=
(
forall (weights_l: (@list Z)) (weights: Z) (n: Z) (work_l: (@list Z)) (active: Z) (i: Z) (first: Z) (second: Z) (x: Z) (total: Z)  (PreH1 : ((Znth i work_l 0) < (Znth second work_l 0))) (PreH2 : (i < active)) (PreH3 : (1 <= n)) (PreH4 : (n <= 8)) (PreH5 : (((@Zlength Z) (weights_l)) = n)) (PreH6 : (((@Zlength Z) (work_l)) = n)) (PreH7 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH8 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH9 : (1 <= active)) (PreH10 : (active < n)) (PreH11 : (1 <= i)) (PreH12 : (i <= active)) (PreH13 : (i < n)) (PreH14 : (0 <= first)) (PreH15 : (first < n)) (PreH16 : (0 <= second)) (PreH17 : (second < i)) (PreH18 : (second < n)) (PreH19 : (1 <= x)) (PreH20 : (x <= 8000)) (PreH21 : (0 <= total)) (PreH22 : (total <= 56000)) (PreH23 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH24 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH25 : (HuffmanFirstHeld weights_l work_l active x total )) (PreH26 : (HuffmanMinScan work_l i second )),
  (IntArray.full ( &( "work" ) ) n work_l )
  **  (IntArray.full weights n weights_l )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
|--
  EX (work_l_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ (((@Zlength Z) (weights_l)) = n) ”
  &&  “ (((@Zlength Z) (work_l_2)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) weights_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) weights_l ) ”
  &&  “ (1 <= active) ”
  &&  “ (active < n) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= active) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ (0 <= first) ”
  &&  “ (first < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < (i + 1 )) ”
  &&  “ (i < n) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= 8000) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 56000) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l_2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l_2)) ) ”
  &&  “ (HuffmanFirstHeld weights_l work_l_2 active x total ) ”
  &&  “ (HuffmanMinScan work_l_2 (i + 1 ) i ) ”
  &&  (IntArray.full weights n weights_l )
  **  (IntArray.full ( &( "work" ) ) n work_l_2 )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
) \/
(
forall (weights_l: (@list Z)) (n: Z) (work_l: (@list Z)) (active: Z) (i: Z) (first: Z) (second: Z) (x: Z) (total: Z)  (PreH1 : ((Znth i work_l 0) < (Znth second work_l 0))) (PreH2 : (i < active)) (PreH3 : (1 <= n)) (PreH4 : (n <= 8)) (PreH5 : (((@Zlength Z) (weights_l)) = n)) (PreH6 : (((@Zlength Z) (work_l)) = n)) (PreH7 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH8 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH9 : (1 <= active)) (PreH10 : (active < n)) (PreH11 : (1 <= i)) (PreH12 : (i <= active)) (PreH13 : (i < n)) (PreH14 : (0 <= first)) (PreH15 : (first < n)) (PreH16 : (0 <= second)) (PreH17 : (second < i)) (PreH18 : (second < n)) (PreH19 : (1 <= x)) (PreH20 : (x <= 8000)) (PreH21 : (0 <= total)) (PreH22 : (total <= 56000)) (PreH23 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH24 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH25 : (HuffmanFirstHeld weights_l work_l active x total )) (PreH26 : (HuffmanMinScan work_l i second )),
  TT && emp 
|--
  “ (HuffmanMinScan work_l (i + 1 ) i ) ”
  &&  emp
).

Definition huffman_cost_entail_wit_8_1_split_goal_1 :=
forall (weights_l: (@list Z)) (n: Z) (work_l: (@list Z)) (active: Z) (i: Z) (first: Z) (second: Z) (x: Z) (total: Z)  (PreH1 : ((Znth i work_l 0) < (Znth second work_l 0))) (PreH2 : (i < active)) (PreH3 : (1 <= n)) (PreH4 : (n <= 8)) (PreH5 : (((@Zlength Z) (weights_l)) = n)) (PreH6 : (((@Zlength Z) (work_l)) = n)) (PreH7 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH8 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH9 : (1 <= active)) (PreH10 : (active < n)) (PreH11 : (1 <= i)) (PreH12 : (i <= active)) (PreH13 : (i < n)) (PreH14 : (0 <= first)) (PreH15 : (first < n)) (PreH16 : (0 <= second)) (PreH17 : (second < i)) (PreH18 : (second < n)) (PreH19 : (1 <= x)) (PreH20 : (x <= 8000)) (PreH21 : (0 <= total)) (PreH22 : (total <= 56000)) (PreH23 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH24 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH25 : (HuffmanFirstHeld weights_l work_l active x total )) (PreH26 : (HuffmanMinScan work_l i second )),
  (HuffmanMinScan work_l (i + 1 ) i )
.

Definition huffman_cost_entail_wit_8_2 :=
(
forall (weights_l: (@list Z)) (weights: Z) (n: Z) (work_l: (@list Z)) (active: Z) (i: Z) (first: Z) (second: Z) (x: Z) (total: Z)  (PreH1 : ((Znth i work_l 0) >= (Znth second work_l 0))) (PreH2 : (i < active)) (PreH3 : (1 <= n)) (PreH4 : (n <= 8)) (PreH5 : (((@Zlength Z) (weights_l)) = n)) (PreH6 : (((@Zlength Z) (work_l)) = n)) (PreH7 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH8 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH9 : (1 <= active)) (PreH10 : (active < n)) (PreH11 : (1 <= i)) (PreH12 : (i <= active)) (PreH13 : (i < n)) (PreH14 : (0 <= first)) (PreH15 : (first < n)) (PreH16 : (0 <= second)) (PreH17 : (second < i)) (PreH18 : (second < n)) (PreH19 : (1 <= x)) (PreH20 : (x <= 8000)) (PreH21 : (0 <= total)) (PreH22 : (total <= 56000)) (PreH23 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH24 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH25 : (HuffmanFirstHeld weights_l work_l active x total )) (PreH26 : (HuffmanMinScan work_l i second )),
  (IntArray.full ( &( "work" ) ) n work_l )
  **  (IntArray.full weights n weights_l )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
|--
  EX (work_l_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ (((@Zlength Z) (weights_l)) = n) ”
  &&  “ (((@Zlength Z) (work_l_2)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) weights_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) weights_l ) ”
  &&  “ (1 <= active) ”
  &&  “ (active < n) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= active) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ (0 <= first) ”
  &&  “ (first < n) ”
  &&  “ (0 <= second) ”
  &&  “ (second < (i + 1 )) ”
  &&  “ (second < n) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= 8000) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 56000) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l_2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l_2)) ) ”
  &&  “ (HuffmanFirstHeld weights_l work_l_2 active x total ) ”
  &&  “ (HuffmanMinScan work_l_2 (i + 1 ) second ) ”
  &&  (IntArray.full weights n weights_l )
  **  (IntArray.full ( &( "work" ) ) n work_l_2 )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
) \/
(
forall (weights_l: (@list Z)) (n: Z) (work_l: (@list Z)) (active: Z) (i: Z) (first: Z) (second: Z) (x: Z) (total: Z)  (PreH1 : ((Znth i work_l 0) >= (Znth second work_l 0))) (PreH2 : (i < active)) (PreH3 : (1 <= n)) (PreH4 : (n <= 8)) (PreH5 : (((@Zlength Z) (weights_l)) = n)) (PreH6 : (((@Zlength Z) (work_l)) = n)) (PreH7 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH8 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH9 : (1 <= active)) (PreH10 : (active < n)) (PreH11 : (1 <= i)) (PreH12 : (i <= active)) (PreH13 : (i < n)) (PreH14 : (0 <= first)) (PreH15 : (first < n)) (PreH16 : (0 <= second)) (PreH17 : (second < i)) (PreH18 : (second < n)) (PreH19 : (1 <= x)) (PreH20 : (x <= 8000)) (PreH21 : (0 <= total)) (PreH22 : (total <= 56000)) (PreH23 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH24 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH25 : (HuffmanFirstHeld weights_l work_l active x total )) (PreH26 : (HuffmanMinScan work_l i second )),
  TT && emp 
|--
  “ (HuffmanMinScan work_l (i + 1 ) second ) ”
  &&  emp
).

Definition huffman_cost_entail_wit_8_2_split_goal_1 :=
forall (weights_l: (@list Z)) (n: Z) (work_l: (@list Z)) (active: Z) (i: Z) (first: Z) (second: Z) (x: Z) (total: Z)  (PreH1 : ((Znth i work_l 0) >= (Znth second work_l 0))) (PreH2 : (i < active)) (PreH3 : (1 <= n)) (PreH4 : (n <= 8)) (PreH5 : (((@Zlength Z) (weights_l)) = n)) (PreH6 : (((@Zlength Z) (work_l)) = n)) (PreH7 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH8 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH9 : (1 <= active)) (PreH10 : (active < n)) (PreH11 : (1 <= i)) (PreH12 : (i <= active)) (PreH13 : (i < n)) (PreH14 : (0 <= first)) (PreH15 : (first < n)) (PreH16 : (0 <= second)) (PreH17 : (second < i)) (PreH18 : (second < n)) (PreH19 : (1 <= x)) (PreH20 : (x <= 8000)) (PreH21 : (0 <= total)) (PreH22 : (total <= 56000)) (PreH23 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH24 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH25 : (HuffmanFirstHeld weights_l work_l active x total )) (PreH26 : (HuffmanMinScan work_l i second )),
  (HuffmanMinScan work_l (i + 1 ) second )
.

Definition huffman_cost_entail_wit_9 :=
(
forall (weights_l: (@list Z)) (weights: Z) (n: Z) (work_l: (@list Z)) (active: Z) (i: Z) (first: Z) (second: Z) (x: Z) (total: Z)  (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Z) (weights_l)) = n)) (PreH5 : (((@Zlength Z) (work_l)) = n)) (PreH6 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH7 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH8 : (1 <= active)) (PreH9 : (active < n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i < n)) (PreH13 : (0 <= first)) (PreH14 : (first < n)) (PreH15 : (0 <= second)) (PreH16 : (second < i)) (PreH17 : (second < n)) (PreH18 : (1 <= x)) (PreH19 : (x <= 8000)) (PreH20 : (0 <= total)) (PreH21 : (total <= 56000)) (PreH22 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH23 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH24 : (HuffmanFirstHeld weights_l work_l active x total )) (PreH25 : (HuffmanMinScan work_l i second )),
  (IntArray.full ( &( "work" ) ) n ((@replace_Znth Z) ((active - 1 )) ((x + (Znth second work_l 0) )) (((@replace_Znth Z) (second) ((Znth (active - 1 ) work_l 0)) (work_l)))) )
  **  (IntArray.full weights n weights_l )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
|--
  EX (work_l_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ (((@Zlength Z) (weights_l)) = n) ”
  &&  “ (((@Zlength Z) (work_l_2)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) weights_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) weights_l ) ”
  &&  “ (1 <= ((active - 1 ) + 1 )) ”
  &&  “ (((active - 1 ) + 1 ) <= n) ”
  &&  “ (0 <= (total + (x + (Znth second work_l 0) ) )) ”
  &&  “ ((total + (x + (Znth second work_l 0) ) ) <= 56000) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (((active - 1 ) + 1 )) (work_l_2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (((active - 1 ) + 1 )) (work_l_2)) ) ”
  &&  “ (HuffmanProgress weights_l work_l_2 ((active - 1 ) + 1 ) (total + (x + (Znth second work_l 0) ) ) ) ”
  &&  (IntArray.full weights n weights_l )
  **  (IntArray.full ( &( "work" ) ) n work_l_2 )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
) \/
(
forall (weights_l: (@list Z)) (n: Z) (work_l: (@list Z)) (active: Z) (i: Z) (first: Z) (second: Z) (x: Z) (total: Z)  (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Z) (weights_l)) = n)) (PreH5 : (((@Zlength Z) (work_l)) = n)) (PreH6 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH7 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH8 : (1 <= active)) (PreH9 : (active < n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i < n)) (PreH13 : (0 <= first)) (PreH14 : (first < n)) (PreH15 : (0 <= second)) (PreH16 : (second < i)) (PreH17 : (second < n)) (PreH18 : (1 <= x)) (PreH19 : (x <= 8000)) (PreH20 : (0 <= total)) (PreH21 : (total <= 56000)) (PreH22 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH23 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH24 : (HuffmanFirstHeld weights_l work_l active x total )) (PreH25 : (HuffmanMinScan work_l i second )),
  TT && emp 
|--
  “ (HuffmanProgress weights_l ((@replace_Znth Z) ((active - 1 )) ((x + (Znth second work_l 0) )) (((@replace_Znth Z) (second) ((Znth (active - 1 ) work_l 0)) (work_l)))) ((active - 1 ) + 1 ) (total + (x + (Znth second work_l 0) ) ) ) ”
  &&  “ ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (((active - 1 ) + 1 )) (((@replace_Znth Z) ((active - 1 )) ((x + (Znth second work_l 0) )) (((@replace_Znth Z) (second) ((Znth (active - 1 ) work_l 0)) (work_l)))))) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (((active - 1 ) + 1 )) (((@replace_Znth Z) ((active - 1 )) ((x + (Znth second work_l 0) )) (((@replace_Znth Z) (second) ((Znth (active - 1 ) work_l 0)) (work_l)))))) ) ”
  &&  “ ((total + (x + (Znth second work_l 0) ) ) <= 56000) ”
  &&  “ (0 <= (total + (x + (Znth second work_l 0) ) )) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) ((active - 1 )) ((x + (Znth second work_l 0) )) (((@replace_Znth Z) (second) ((Znth (active - 1 ) work_l 0)) (work_l)))))) = n) ”
  &&  emp
).

Definition huffman_cost_entail_wit_9_split_goal_1 :=
forall (weights_l: (@list Z)) (n: Z) (work_l: (@list Z)) (active: Z) (i: Z) (first: Z) (second: Z) (x: Z) (total: Z)  (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Z) (weights_l)) = n)) (PreH5 : (((@Zlength Z) (work_l)) = n)) (PreH6 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH7 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH8 : (1 <= active)) (PreH9 : (active < n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i < n)) (PreH13 : (0 <= first)) (PreH14 : (first < n)) (PreH15 : (0 <= second)) (PreH16 : (second < i)) (PreH17 : (second < n)) (PreH18 : (1 <= x)) (PreH19 : (x <= 8000)) (PreH20 : (0 <= total)) (PreH21 : (total <= 56000)) (PreH22 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH23 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH24 : (HuffmanFirstHeld weights_l work_l active x total )) (PreH25 : (HuffmanMinScan work_l i second )),
  (HuffmanProgress weights_l ((@replace_Znth Z) ((active - 1 )) ((x + (Znth second work_l 0) )) (((@replace_Znth Z) (second) ((Znth (active - 1 ) work_l 0)) (work_l)))) ((active - 1 ) + 1 ) (total + (x + (Znth second work_l 0) ) ) )
.

Definition huffman_cost_entail_wit_9_split_goal_2 :=
forall (weights_l: (@list Z)) (n: Z) (work_l: (@list Z)) (active: Z) (i: Z) (first: Z) (second: Z) (x: Z) (total: Z)  (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Z) (weights_l)) = n)) (PreH5 : (((@Zlength Z) (work_l)) = n)) (PreH6 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH7 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH8 : (1 <= active)) (PreH9 : (active < n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i < n)) (PreH13 : (0 <= first)) (PreH14 : (first < n)) (PreH15 : (0 <= second)) (PreH16 : (second < i)) (PreH17 : (second < n)) (PreH18 : (1 <= x)) (PreH19 : (x <= 8000)) (PreH20 : (0 <= total)) (PreH21 : (total <= 56000)) (PreH22 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH23 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH24 : (HuffmanFirstHeld weights_l work_l active x total )) (PreH25 : (HuffmanMinScan work_l i second )),
  ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (((active - 1 ) + 1 )) (((@replace_Znth Z) ((active - 1 )) ((x + (Znth second work_l 0) )) (((@replace_Znth Z) (second) ((Znth (active - 1 ) work_l 0)) (work_l)))))) )
.

Definition huffman_cost_entail_wit_9_split_goal_3 :=
forall (weights_l: (@list Z)) (n: Z) (work_l: (@list Z)) (active: Z) (i: Z) (first: Z) (second: Z) (x: Z) (total: Z)  (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Z) (weights_l)) = n)) (PreH5 : (((@Zlength Z) (work_l)) = n)) (PreH6 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH7 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH8 : (1 <= active)) (PreH9 : (active < n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i < n)) (PreH13 : (0 <= first)) (PreH14 : (first < n)) (PreH15 : (0 <= second)) (PreH16 : (second < i)) (PreH17 : (second < n)) (PreH18 : (1 <= x)) (PreH19 : (x <= 8000)) (PreH20 : (0 <= total)) (PreH21 : (total <= 56000)) (PreH22 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH23 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH24 : (HuffmanFirstHeld weights_l work_l active x total )) (PreH25 : (HuffmanMinScan work_l i second )),
  ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (((active - 1 ) + 1 )) (((@replace_Znth Z) ((active - 1 )) ((x + (Znth second work_l 0) )) (((@replace_Znth Z) (second) ((Znth (active - 1 ) work_l 0)) (work_l)))))) )
.

Definition huffman_cost_entail_wit_9_split_goal_4 :=
forall (weights_l: (@list Z)) (n: Z) (work_l: (@list Z)) (active: Z) (i: Z) (first: Z) (second: Z) (x: Z) (total: Z)  (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Z) (weights_l)) = n)) (PreH5 : (((@Zlength Z) (work_l)) = n)) (PreH6 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH7 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH8 : (1 <= active)) (PreH9 : (active < n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i < n)) (PreH13 : (0 <= first)) (PreH14 : (first < n)) (PreH15 : (0 <= second)) (PreH16 : (second < i)) (PreH17 : (second < n)) (PreH18 : (1 <= x)) (PreH19 : (x <= 8000)) (PreH20 : (0 <= total)) (PreH21 : (total <= 56000)) (PreH22 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH23 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH24 : (HuffmanFirstHeld weights_l work_l active x total )) (PreH25 : (HuffmanMinScan work_l i second )),
  ((total + (x + (Znth second work_l 0) ) ) <= 56000)
.

Definition huffman_cost_entail_wit_9_split_goal_5 :=
forall (weights_l: (@list Z)) (n: Z) (work_l: (@list Z)) (active: Z) (i: Z) (first: Z) (second: Z) (x: Z) (total: Z)  (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Z) (weights_l)) = n)) (PreH5 : (((@Zlength Z) (work_l)) = n)) (PreH6 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH7 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH8 : (1 <= active)) (PreH9 : (active < n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i < n)) (PreH13 : (0 <= first)) (PreH14 : (first < n)) (PreH15 : (0 <= second)) (PreH16 : (second < i)) (PreH17 : (second < n)) (PreH18 : (1 <= x)) (PreH19 : (x <= 8000)) (PreH20 : (0 <= total)) (PreH21 : (total <= 56000)) (PreH22 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH23 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH24 : (HuffmanFirstHeld weights_l work_l active x total )) (PreH25 : (HuffmanMinScan work_l i second )),
  (0 <= (total + (x + (Znth second work_l 0) ) ))
.

Definition huffman_cost_entail_wit_9_split_goal_6 :=
forall (weights_l: (@list Z)) (n: Z) (work_l: (@list Z)) (active: Z) (i: Z) (first: Z) (second: Z) (x: Z) (total: Z)  (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Z) (weights_l)) = n)) (PreH5 : (((@Zlength Z) (work_l)) = n)) (PreH6 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH7 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH8 : (1 <= active)) (PreH9 : (active < n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i < n)) (PreH13 : (0 <= first)) (PreH14 : (first < n)) (PreH15 : (0 <= second)) (PreH16 : (second < i)) (PreH17 : (second < n)) (PreH18 : (1 <= x)) (PreH19 : (x <= 8000)) (PreH20 : (0 <= total)) (PreH21 : (total <= 56000)) (PreH22 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH23 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH24 : (HuffmanFirstHeld weights_l work_l active x total )) (PreH25 : (HuffmanMinScan work_l i second )),
  (((@Zlength Z) (((@replace_Znth Z) ((active - 1 )) ((x + (Znth second work_l 0) )) (((@replace_Znth Z) (second) ((Znth (active - 1 ) work_l 0)) (work_l)))))) = n)
.

Definition huffman_cost_entail_wit_10 :=
(
forall (weights_l: (@list Z)) (weights: Z) (n: Z) (work_l: (@list Z)) (active: Z) (total: Z)  (PreH1 : (active <= 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Z) (weights_l)) = n)) (PreH5 : (((@Zlength Z) (work_l)) = n)) (PreH6 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH7 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH8 : (1 <= active)) (PreH9 : (active <= n)) (PreH10 : (0 <= total)) (PreH11 : (total <= 56000)) (PreH12 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH13 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH14 : (HuffmanProgress weights_l work_l active total )),
  (IntArray.full weights n weights_l )
  **  (IntArray.full ( &( "work" ) ) n work_l )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
|--
  “ (active = 1) ”
  &&  “ (HuffmanOptimalCost weights_l total ) ”
  &&  (IntArray.full weights n weights_l )
  **  (IntArray.undef_full ( &( "work" ) ) 8 )
) \/
(
forall (weights_l: (@list Z)) (n: Z) (work_l: (@list Z)) (active: Z) (total: Z)  (PreH1 : (active <= 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Z) (weights_l)) = n)) (PreH5 : (((@Zlength Z) (work_l)) = n)) (PreH6 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH7 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH8 : (1 <= active)) (PreH9 : (active <= n)) (PreH10 : (0 <= total)) (PreH11 : (total <= 56000)) (PreH12 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH13 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH14 : (HuffmanProgress weights_l work_l active total )),
  (IntArray.full ( &( "work" ) ) n work_l )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
|--
  “ (HuffmanOptimalCost weights_l total ) ”
  &&  (IntArray.undef_full ( &( "work" ) ) 8 )
).

Definition huffman_cost_entail_wit_10_split_goal_1 :=
forall (weights_l: (@list Z)) (n: Z) (work_l: (@list Z)) (active: Z) (total: Z)  (PreH1 : (active <= 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Z) (weights_l)) = n)) (PreH5 : (((@Zlength Z) (work_l)) = n)) (PreH6 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH7 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH8 : (1 <= active)) (PreH9 : (active <= n)) (PreH10 : (0 <= total)) (PreH11 : (total <= 56000)) (PreH12 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH13 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH14 : (HuffmanProgress weights_l work_l active total )),
  (IntArray.full ( &( "work" ) ) n work_l )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
|--
  “ (HuffmanOptimalCost weights_l total ) ”
.

Definition huffman_cost_entail_wit_10_split_goal_spatial :=
forall (weights_l: (@list Z)) (n: Z) (work_l: (@list Z)) (active: Z) (total: Z)  (PreH1 : (active <= 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Z) (weights_l)) = n)) (PreH5 : (((@Zlength Z) (work_l)) = n)) (PreH6 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH7 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH8 : (1 <= active)) (PreH9 : (active <= n)) (PreH10 : (0 <= total)) (PreH11 : (total <= 56000)) (PreH12 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH13 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH14 : (HuffmanProgress weights_l work_l active total )),
  (IntArray.full ( &( "work" ) ) n work_l )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
|--
  (IntArray.undef_full ( &( "work" ) ) 8 )
.

Definition huffman_cost_return_wit_1 :=
forall (weights_l: (@list Z)) (weights: Z) (n: Z) (active: Z) (total: Z)  (PreH1 : (active = 1)) (PreH2 : (HuffmanOptimalCost weights_l total )),
  (IntArray.full weights n weights_l )
|--
  “ (HuffmanOptimalCost weights_l total ) ”
  &&  (IntArray.full weights n weights_l )
.

Definition huffman_cost_partial_solve_wit_1 :=
forall (weights_l: (@list Z)) (weights: Z) (n: Z) (copied: (@list Z)) (remaining: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Z) (weights_l)) = n)) (PreH5 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH6 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH7 : (weights_l = ((@app Z) (copied) (remaining)))) (PreH8 : (((@Zlength Z) (copied)) = i)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)),
  (IntArray.full weights n weights_l )
  **  (IntArray.seg ( &( "work" ) ) 0 i copied )
  **  (IntArray.undef_seg ( &( "work" ) ) i n )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ (((@Zlength Z) (weights_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) weights_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) weights_l ) ”
  &&  “ (weights_l = ((@app Z) (copied) (remaining))) ”
  &&  “ (((@Zlength Z) (copied)) = i) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  (((weights + (i * sizeof(INT)))) # Int  |-> (Znth i weights_l 0))
  **  (IntArray.missing_i weights i 0 n weights_l )
  **  (IntArray.seg ( &( "work" ) ) 0 i copied )
  **  (IntArray.undef_seg ( &( "work" ) ) i n )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
.

Definition huffman_cost_partial_solve_wit_2 :=
forall (weights_l: (@list Z)) (weights: Z) (n: Z) (copied: (@list Z)) (remaining: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Z) (weights_l)) = n)) (PreH5 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH6 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH7 : (weights_l = ((@app Z) (copied) (remaining)))) (PreH8 : (((@Zlength Z) (copied)) = i)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)),
  (IntArray.full weights n weights_l )
  **  (IntArray.seg ( &( "work" ) ) 0 i copied )
  **  (IntArray.undef_seg ( &( "work" ) ) i n )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ (((@Zlength Z) (weights_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) weights_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) weights_l ) ”
  &&  “ (weights_l = ((@app Z) (copied) (remaining))) ”
  &&  “ (((@Zlength Z) (copied)) = i) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  (((( &( "work" ) ) + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ( &( "work" ) ) (i + 1 ) n )
  **  (IntArray.full weights n weights_l )
  **  (IntArray.seg ( &( "work" ) ) 0 i copied )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
.

Definition huffman_cost_partial_solve_wit_3 :=
forall (weights_l: (@list Z)) (weights: Z) (n: Z) (work_l: (@list Z)) (active: Z) (i: Z) (first: Z) (total: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (i < active)) (PreH4 : (1 <= n)) (PreH5 : (n <= 8)) (PreH6 : (((@Zlength Z) (weights_l)) = n)) (PreH7 : (((@Zlength Z) (work_l)) = n)) (PreH8 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH9 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH10 : (2 <= active)) (PreH11 : (active <= n)) (PreH12 : (1 <= i)) (PreH13 : (i <= active)) (PreH14 : (i <= n)) (PreH15 : (0 <= first)) (PreH16 : (first < i)) (PreH17 : (first < n)) (PreH18 : (0 <= total)) (PreH19 : (total <= 56000)) (PreH20 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH21 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH22 : (HuffmanProgress weights_l work_l active total )) (PreH23 : (HuffmanMinScan work_l i first )),
  (IntArray.full weights n weights_l )
  **  (IntArray.full ( &( "work" ) ) n work_l )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
|--
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i < active) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ (((@Zlength Z) (weights_l)) = n) ”
  &&  “ (((@Zlength Z) (work_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) weights_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) weights_l ) ”
  &&  “ (2 <= active) ”
  &&  “ (active <= n) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= active) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= first) ”
  &&  “ (first < i) ”
  &&  “ (first < n) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 56000) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) ) ”
  &&  “ ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) ) ”
  &&  “ (HuffmanProgress weights_l work_l active total ) ”
  &&  “ (HuffmanMinScan work_l i first ) ”
  &&  (((( &( "work" ) ) + (i * sizeof(INT)))) # Int  |-> (Znth i work_l 0))
  **  (IntArray.missing_i ( &( "work" ) ) i 0 n work_l )
  **  (IntArray.full weights n weights_l )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
.

Definition huffman_cost_partial_solve_wit_4 :=
forall (weights_l: (@list Z)) (weights: Z) (n: Z) (work_l: (@list Z)) (active: Z) (i: Z) (first: Z) (total: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (i < active)) (PreH4 : (1 <= n)) (PreH5 : (n <= 8)) (PreH6 : (((@Zlength Z) (weights_l)) = n)) (PreH7 : (((@Zlength Z) (work_l)) = n)) (PreH8 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH9 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH10 : (2 <= active)) (PreH11 : (active <= n)) (PreH12 : (1 <= i)) (PreH13 : (i <= active)) (PreH14 : (i <= n)) (PreH15 : (0 <= first)) (PreH16 : (first < i)) (PreH17 : (first < n)) (PreH18 : (0 <= total)) (PreH19 : (total <= 56000)) (PreH20 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH21 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH22 : (HuffmanProgress weights_l work_l active total )) (PreH23 : (HuffmanMinScan work_l i first )),
  (IntArray.full ( &( "work" ) ) n work_l )
  **  (IntArray.full weights n weights_l )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
|--
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i < active) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ (((@Zlength Z) (weights_l)) = n) ”
  &&  “ (((@Zlength Z) (work_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) weights_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) weights_l ) ”
  &&  “ (2 <= active) ”
  &&  “ (active <= n) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= active) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= first) ”
  &&  “ (first < i) ”
  &&  “ (first < n) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 56000) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) ) ”
  &&  “ ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) ) ”
  &&  “ (HuffmanProgress weights_l work_l active total ) ”
  &&  “ (HuffmanMinScan work_l i first ) ”
  &&  (((( &( "work" ) ) + (first * sizeof(INT)))) # Int  |-> (Znth first work_l 0))
  **  (IntArray.missing_i ( &( "work" ) ) first 0 n work_l )
  **  (IntArray.full weights n weights_l )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
.

Definition huffman_cost_partial_solve_wit_5 :=
forall (weights_l: (@list Z)) (weights: Z) (n: Z) (work_l: (@list Z)) (active: Z) (i: Z) (first: Z) (total: Z)  (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Z) (weights_l)) = n)) (PreH5 : (((@Zlength Z) (work_l)) = n)) (PreH6 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH7 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH8 : (2 <= active)) (PreH9 : (active <= n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i <= n)) (PreH13 : (0 <= first)) (PreH14 : (first < i)) (PreH15 : (first < n)) (PreH16 : (0 <= total)) (PreH17 : (total <= 56000)) (PreH18 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH19 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH20 : (HuffmanProgress weights_l work_l active total )) (PreH21 : (HuffmanMinScan work_l i first )),
  (IntArray.full weights n weights_l )
  **  (IntArray.full ( &( "work" ) ) n work_l )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
|--
  “ (i >= active) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ (((@Zlength Z) (weights_l)) = n) ”
  &&  “ (((@Zlength Z) (work_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) weights_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) weights_l ) ”
  &&  “ (2 <= active) ”
  &&  “ (active <= n) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= active) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= first) ”
  &&  “ (first < i) ”
  &&  “ (first < n) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 56000) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) ) ”
  &&  “ ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) ) ”
  &&  “ (HuffmanProgress weights_l work_l active total ) ”
  &&  “ (HuffmanMinScan work_l i first ) ”
  &&  (((( &( "work" ) ) + (first * sizeof(INT)))) # Int  |-> (Znth first work_l 0))
  **  (IntArray.missing_i ( &( "work" ) ) first 0 n work_l )
  **  (IntArray.full weights n weights_l )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
.

Definition huffman_cost_partial_solve_wit_6 :=
forall (weights_l: (@list Z)) (weights: Z) (n: Z) (work_l: (@list Z)) (active: Z) (i: Z) (first: Z) (total: Z)  (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Z) (weights_l)) = n)) (PreH5 : (((@Zlength Z) (work_l)) = n)) (PreH6 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH7 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH8 : (2 <= active)) (PreH9 : (active <= n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i <= n)) (PreH13 : (0 <= first)) (PreH14 : (first < i)) (PreH15 : (first < n)) (PreH16 : (0 <= total)) (PreH17 : (total <= 56000)) (PreH18 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH19 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH20 : (HuffmanProgress weights_l work_l active total )) (PreH21 : (HuffmanMinScan work_l i first )),
  (IntArray.full ( &( "work" ) ) n work_l )
  **  (IntArray.full weights n weights_l )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
|--
  “ (i >= active) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ (((@Zlength Z) (weights_l)) = n) ”
  &&  “ (((@Zlength Z) (work_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) weights_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) weights_l ) ”
  &&  “ (2 <= active) ”
  &&  “ (active <= n) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= active) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= first) ”
  &&  “ (first < i) ”
  &&  “ (first < n) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 56000) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) ) ”
  &&  “ ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) ) ”
  &&  “ (HuffmanProgress weights_l work_l active total ) ”
  &&  “ (HuffmanMinScan work_l i first ) ”
  &&  (((( &( "work" ) ) + ((active - 1 ) * sizeof(INT)))) # Int  |-> (Znth (active - 1 ) work_l 0))
  **  (IntArray.missing_i ( &( "work" ) ) (active - 1 ) 0 n work_l )
  **  (IntArray.full weights n weights_l )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
.

Definition huffman_cost_partial_solve_wit_7 :=
forall (weights_l: (@list Z)) (weights: Z) (n: Z) (work_l: (@list Z)) (active: Z) (i: Z) (first: Z) (total: Z)  (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Z) (weights_l)) = n)) (PreH5 : (((@Zlength Z) (work_l)) = n)) (PreH6 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH7 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH8 : (2 <= active)) (PreH9 : (active <= n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i <= n)) (PreH13 : (0 <= first)) (PreH14 : (first < i)) (PreH15 : (first < n)) (PreH16 : (0 <= total)) (PreH17 : (total <= 56000)) (PreH18 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH19 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH20 : (HuffmanProgress weights_l work_l active total )) (PreH21 : (HuffmanMinScan work_l i first )),
  (IntArray.full ( &( "work" ) ) n work_l )
  **  (IntArray.full weights n weights_l )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
|--
  “ (i >= active) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ (((@Zlength Z) (weights_l)) = n) ”
  &&  “ (((@Zlength Z) (work_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) weights_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) weights_l ) ”
  &&  “ (2 <= active) ”
  &&  “ (active <= n) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= active) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= first) ”
  &&  “ (first < i) ”
  &&  “ (first < n) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 56000) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) ) ”
  &&  “ ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) ) ”
  &&  “ (HuffmanProgress weights_l work_l active total ) ”
  &&  “ (HuffmanMinScan work_l i first ) ”
  &&  (((( &( "work" ) ) + (first * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "work" ) ) first 0 n work_l )
  **  (IntArray.full weights n weights_l )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
.

Definition huffman_cost_partial_solve_wit_8 :=
forall (weights_l: (@list Z)) (weights: Z) (n: Z) (work_l: (@list Z)) (active: Z) (i: Z) (first: Z) (second: Z) (x: Z) (total: Z)  (PreH1 : (i < active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Z) (weights_l)) = n)) (PreH5 : (((@Zlength Z) (work_l)) = n)) (PreH6 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH7 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH8 : (1 <= active)) (PreH9 : (active < n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i < n)) (PreH13 : (0 <= first)) (PreH14 : (first < n)) (PreH15 : (0 <= second)) (PreH16 : (second < i)) (PreH17 : (second < n)) (PreH18 : (1 <= x)) (PreH19 : (x <= 8000)) (PreH20 : (0 <= total)) (PreH21 : (total <= 56000)) (PreH22 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH23 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH24 : (HuffmanFirstHeld weights_l work_l active x total )) (PreH25 : (HuffmanMinScan work_l i second )),
  (IntArray.full weights n weights_l )
  **  (IntArray.full ( &( "work" ) ) n work_l )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
|--
  “ (i < active) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ (((@Zlength Z) (weights_l)) = n) ”
  &&  “ (((@Zlength Z) (work_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) weights_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) weights_l ) ”
  &&  “ (1 <= active) ”
  &&  “ (active < n) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= active) ”
  &&  “ (i < n) ”
  &&  “ (0 <= first) ”
  &&  “ (first < n) ”
  &&  “ (0 <= second) ”
  &&  “ (second < i) ”
  &&  “ (second < n) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= 8000) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 56000) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) ) ”
  &&  “ ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) ) ”
  &&  “ (HuffmanFirstHeld weights_l work_l active x total ) ”
  &&  “ (HuffmanMinScan work_l i second ) ”
  &&  (((( &( "work" ) ) + (i * sizeof(INT)))) # Int  |-> (Znth i work_l 0))
  **  (IntArray.missing_i ( &( "work" ) ) i 0 n work_l )
  **  (IntArray.full weights n weights_l )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
.

Definition huffman_cost_partial_solve_wit_9 :=
forall (weights_l: (@list Z)) (weights: Z) (n: Z) (work_l: (@list Z)) (active: Z) (i: Z) (first: Z) (second: Z) (x: Z) (total: Z)  (PreH1 : (i < active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Z) (weights_l)) = n)) (PreH5 : (((@Zlength Z) (work_l)) = n)) (PreH6 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH7 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH8 : (1 <= active)) (PreH9 : (active < n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i < n)) (PreH13 : (0 <= first)) (PreH14 : (first < n)) (PreH15 : (0 <= second)) (PreH16 : (second < i)) (PreH17 : (second < n)) (PreH18 : (1 <= x)) (PreH19 : (x <= 8000)) (PreH20 : (0 <= total)) (PreH21 : (total <= 56000)) (PreH22 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH23 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH24 : (HuffmanFirstHeld weights_l work_l active x total )) (PreH25 : (HuffmanMinScan work_l i second )),
  (IntArray.full ( &( "work" ) ) n work_l )
  **  (IntArray.full weights n weights_l )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
|--
  “ (i < active) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ (((@Zlength Z) (weights_l)) = n) ”
  &&  “ (((@Zlength Z) (work_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) weights_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) weights_l ) ”
  &&  “ (1 <= active) ”
  &&  “ (active < n) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= active) ”
  &&  “ (i < n) ”
  &&  “ (0 <= first) ”
  &&  “ (first < n) ”
  &&  “ (0 <= second) ”
  &&  “ (second < i) ”
  &&  “ (second < n) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= 8000) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 56000) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) ) ”
  &&  “ ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) ) ”
  &&  “ (HuffmanFirstHeld weights_l work_l active x total ) ”
  &&  “ (HuffmanMinScan work_l i second ) ”
  &&  (((( &( "work" ) ) + (second * sizeof(INT)))) # Int  |-> (Znth second work_l 0))
  **  (IntArray.missing_i ( &( "work" ) ) second 0 n work_l )
  **  (IntArray.full weights n weights_l )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
.

Definition huffman_cost_partial_solve_wit_10 :=
forall (weights_l: (@list Z)) (weights: Z) (n: Z) (work_l: (@list Z)) (active: Z) (i: Z) (first: Z) (second: Z) (x: Z) (total: Z)  (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Z) (weights_l)) = n)) (PreH5 : (((@Zlength Z) (work_l)) = n)) (PreH6 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH7 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH8 : (1 <= active)) (PreH9 : (active < n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i < n)) (PreH13 : (0 <= first)) (PreH14 : (first < n)) (PreH15 : (0 <= second)) (PreH16 : (second < i)) (PreH17 : (second < n)) (PreH18 : (1 <= x)) (PreH19 : (x <= 8000)) (PreH20 : (0 <= total)) (PreH21 : (total <= 56000)) (PreH22 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH23 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH24 : (HuffmanFirstHeld weights_l work_l active x total )) (PreH25 : (HuffmanMinScan work_l i second )),
  (IntArray.full weights n weights_l )
  **  (IntArray.full ( &( "work" ) ) n work_l )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
|--
  “ (i >= active) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ (((@Zlength Z) (weights_l)) = n) ”
  &&  “ (((@Zlength Z) (work_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) weights_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) weights_l ) ”
  &&  “ (1 <= active) ”
  &&  “ (active < n) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= active) ”
  &&  “ (i < n) ”
  &&  “ (0 <= first) ”
  &&  “ (first < n) ”
  &&  “ (0 <= second) ”
  &&  “ (second < i) ”
  &&  “ (second < n) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= 8000) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 56000) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) ) ”
  &&  “ ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) ) ”
  &&  “ (HuffmanFirstHeld weights_l work_l active x total ) ”
  &&  “ (HuffmanMinScan work_l i second ) ”
  &&  (((( &( "work" ) ) + (second * sizeof(INT)))) # Int  |-> (Znth second work_l 0))
  **  (IntArray.missing_i ( &( "work" ) ) second 0 n work_l )
  **  (IntArray.full weights n weights_l )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
.

Definition huffman_cost_partial_solve_wit_11 :=
forall (weights_l: (@list Z)) (weights: Z) (n: Z) (work_l: (@list Z)) (active: Z) (i: Z) (first: Z) (second: Z) (x: Z) (total: Z)  (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Z) (weights_l)) = n)) (PreH5 : (((@Zlength Z) (work_l)) = n)) (PreH6 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH7 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH8 : (1 <= active)) (PreH9 : (active < n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i < n)) (PreH13 : (0 <= first)) (PreH14 : (first < n)) (PreH15 : (0 <= second)) (PreH16 : (second < i)) (PreH17 : (second < n)) (PreH18 : (1 <= x)) (PreH19 : (x <= 8000)) (PreH20 : (0 <= total)) (PreH21 : (total <= 56000)) (PreH22 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH23 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH24 : (HuffmanFirstHeld weights_l work_l active x total )) (PreH25 : (HuffmanMinScan work_l i second )),
  (IntArray.full ( &( "work" ) ) n work_l )
  **  (IntArray.full weights n weights_l )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
|--
  “ (i >= active) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ (((@Zlength Z) (weights_l)) = n) ”
  &&  “ (((@Zlength Z) (work_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) weights_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) weights_l ) ”
  &&  “ (1 <= active) ”
  &&  “ (active < n) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= active) ”
  &&  “ (i < n) ”
  &&  “ (0 <= first) ”
  &&  “ (first < n) ”
  &&  “ (0 <= second) ”
  &&  “ (second < i) ”
  &&  “ (second < n) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= 8000) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 56000) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) ) ”
  &&  “ ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) ) ”
  &&  “ (HuffmanFirstHeld weights_l work_l active x total ) ”
  &&  “ (HuffmanMinScan work_l i second ) ”
  &&  (((( &( "work" ) ) + ((active - 1 ) * sizeof(INT)))) # Int  |-> (Znth (active - 1 ) work_l 0))
  **  (IntArray.missing_i ( &( "work" ) ) (active - 1 ) 0 n work_l )
  **  (IntArray.full weights n weights_l )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
.

Definition huffman_cost_partial_solve_wit_12 :=
forall (weights_l: (@list Z)) (weights: Z) (n: Z) (work_l: (@list Z)) (active: Z) (i: Z) (first: Z) (second: Z) (x: Z) (total: Z)  (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Z) (weights_l)) = n)) (PreH5 : (((@Zlength Z) (work_l)) = n)) (PreH6 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH7 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH8 : (1 <= active)) (PreH9 : (active < n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i < n)) (PreH13 : (0 <= first)) (PreH14 : (first < n)) (PreH15 : (0 <= second)) (PreH16 : (second < i)) (PreH17 : (second < n)) (PreH18 : (1 <= x)) (PreH19 : (x <= 8000)) (PreH20 : (0 <= total)) (PreH21 : (total <= 56000)) (PreH22 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH23 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH24 : (HuffmanFirstHeld weights_l work_l active x total )) (PreH25 : (HuffmanMinScan work_l i second )),
  (IntArray.full ( &( "work" ) ) n work_l )
  **  (IntArray.full weights n weights_l )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
|--
  “ (i >= active) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ (((@Zlength Z) (weights_l)) = n) ”
  &&  “ (((@Zlength Z) (work_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) weights_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) weights_l ) ”
  &&  “ (1 <= active) ”
  &&  “ (active < n) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= active) ”
  &&  “ (i < n) ”
  &&  “ (0 <= first) ”
  &&  “ (first < n) ”
  &&  “ (0 <= second) ”
  &&  “ (second < i) ”
  &&  “ (second < n) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= 8000) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 56000) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) ) ”
  &&  “ ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) ) ”
  &&  “ (HuffmanFirstHeld weights_l work_l active x total ) ”
  &&  “ (HuffmanMinScan work_l i second ) ”
  &&  (((( &( "work" ) ) + (second * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "work" ) ) second 0 n work_l )
  **  (IntArray.full weights n weights_l )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
.

Definition huffman_cost_partial_solve_wit_13 :=
forall (weights_l: (@list Z)) (weights: Z) (n: Z) (work_l: (@list Z)) (active: Z) (i: Z) (first: Z) (second: Z) (x: Z) (total: Z)  (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Z) (weights_l)) = n)) (PreH5 : (((@Zlength Z) (work_l)) = n)) (PreH6 : ((@Forall Z) (Z.le (1)) weights_l )) (PreH7 : ((@Forall Z) (Z.ge (1000)) weights_l )) (PreH8 : (1 <= active)) (PreH9 : (active < n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i < n)) (PreH13 : (0 <= first)) (PreH14 : (first < n)) (PreH15 : (0 <= second)) (PreH16 : (second < i)) (PreH17 : (second < n)) (PreH18 : (1 <= x)) (PreH19 : (x <= 8000)) (PreH20 : (0 <= total)) (PreH21 : (total <= 56000)) (PreH22 : ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) )) (PreH23 : ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) )) (PreH24 : (HuffmanFirstHeld weights_l work_l active x total )) (PreH25 : (HuffmanMinScan work_l i second )),
  (IntArray.full ( &( "work" ) ) n ((@replace_Znth Z) (second) ((Znth (active - 1 ) work_l 0)) (work_l)) )
  **  (IntArray.full weights n weights_l )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
|--
  “ (i >= active) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ (((@Zlength Z) (weights_l)) = n) ”
  &&  “ (((@Zlength Z) (work_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) weights_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) weights_l ) ”
  &&  “ (1 <= active) ”
  &&  “ (active < n) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= active) ”
  &&  “ (i < n) ”
  &&  “ (0 <= first) ”
  &&  “ (first < n) ”
  &&  “ (0 <= second) ”
  &&  “ (second < i) ”
  &&  “ (second < n) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= 8000) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 56000) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@sublist Z) (0) (active) (work_l)) ) ”
  &&  “ ((@Forall Z) (Z.ge (8000)) ((@sublist Z) (0) (active) (work_l)) ) ”
  &&  “ (HuffmanFirstHeld weights_l work_l active x total ) ”
  &&  “ (HuffmanMinScan work_l i second ) ”
  &&  (((( &( "work" ) ) + ((active - 1 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "work" ) ) (active - 1 ) 0 n ((@replace_Znth Z) (second) ((Znth (active - 1 ) work_l 0)) (work_l)) )
  **  (IntArray.full weights n weights_l )
  **  (IntArray.undef_seg ( &( "work" ) ) n 8 )
.

Module Type VC_Correct.


Axiom proof_of_huffman_cost_safety_wit_1 : huffman_cost_safety_wit_1.
Axiom proof_of_huffman_cost_safety_wit_2 : huffman_cost_safety_wit_2.
Axiom proof_of_huffman_cost_safety_wit_3 : huffman_cost_safety_wit_3.
Axiom proof_of_huffman_cost_safety_wit_4 : huffman_cost_safety_wit_4.
Axiom proof_of_huffman_cost_safety_wit_5 : huffman_cost_safety_wit_5.
Axiom proof_of_huffman_cost_safety_wit_6 : huffman_cost_safety_wit_6.
Axiom proof_of_huffman_cost_safety_wit_7 : huffman_cost_safety_wit_7.
Axiom proof_of_huffman_cost_safety_wit_8 : huffman_cost_safety_wit_8.
Axiom proof_of_huffman_cost_safety_wit_9 : huffman_cost_safety_wit_9.
Axiom proof_of_huffman_cost_safety_wit_10 : huffman_cost_safety_wit_10.
Axiom proof_of_huffman_cost_safety_wit_11 : huffman_cost_safety_wit_11.
Axiom proof_of_huffman_cost_safety_wit_12 : huffman_cost_safety_wit_12.
Axiom proof_of_huffman_cost_safety_wit_13 : huffman_cost_safety_wit_13.
Axiom proof_of_huffman_cost_safety_wit_14 : huffman_cost_safety_wit_14.
Axiom proof_of_huffman_cost_safety_wit_15 : huffman_cost_safety_wit_15.
Axiom proof_of_huffman_cost_safety_wit_16 : huffman_cost_safety_wit_16.
Axiom proof_of_huffman_cost_safety_wit_17 : huffman_cost_safety_wit_17.
Axiom proof_of_huffman_cost_safety_wit_18 : huffman_cost_safety_wit_18.
Axiom proof_of_huffman_cost_safety_wit_19 : huffman_cost_safety_wit_19.
Axiom proof_of_huffman_cost_safety_wit_20 : huffman_cost_safety_wit_20.
Axiom proof_of_huffman_cost_safety_wit_21 : huffman_cost_safety_wit_21.
Axiom proof_of_huffman_cost_safety_wit_22 : huffman_cost_safety_wit_22.
Axiom proof_of_huffman_cost_safety_wit_23 : huffman_cost_safety_wit_23.
Axiom proof_of_huffman_cost_safety_wit_24 : huffman_cost_safety_wit_24.
Axiom proof_of_huffman_cost_safety_wit_25 : huffman_cost_safety_wit_25.
Axiom proof_of_huffman_cost_entail_wit_1 : huffman_cost_entail_wit_1.
Axiom proof_of_huffman_cost_entail_wit_2 : huffman_cost_entail_wit_2.
Axiom proof_of_huffman_cost_entail_wit_3 : huffman_cost_entail_wit_3.
Axiom proof_of_huffman_cost_entail_wit_4 : huffman_cost_entail_wit_4.
Axiom proof_of_huffman_cost_entail_wit_5 : huffman_cost_entail_wit_5.
Axiom proof_of_huffman_cost_entail_wit_6_1 : huffman_cost_entail_wit_6_1.
Axiom proof_of_huffman_cost_entail_wit_6_2 : huffman_cost_entail_wit_6_2.
Axiom proof_of_huffman_cost_entail_wit_7 : huffman_cost_entail_wit_7.
Axiom proof_of_huffman_cost_entail_wit_8_1 : huffman_cost_entail_wit_8_1.
Axiom proof_of_huffman_cost_entail_wit_8_2 : huffman_cost_entail_wit_8_2.
Axiom proof_of_huffman_cost_entail_wit_9 : huffman_cost_entail_wit_9.
Axiom proof_of_huffman_cost_entail_wit_10 : huffman_cost_entail_wit_10.
Axiom proof_of_huffman_cost_return_wit_1 : huffman_cost_return_wit_1.
Axiom proof_of_huffman_cost_partial_solve_wit_1 : huffman_cost_partial_solve_wit_1.
Axiom proof_of_huffman_cost_partial_solve_wit_2 : huffman_cost_partial_solve_wit_2.
Axiom proof_of_huffman_cost_partial_solve_wit_3 : huffman_cost_partial_solve_wit_3.
Axiom proof_of_huffman_cost_partial_solve_wit_4 : huffman_cost_partial_solve_wit_4.
Axiom proof_of_huffman_cost_partial_solve_wit_5 : huffman_cost_partial_solve_wit_5.
Axiom proof_of_huffman_cost_partial_solve_wit_6 : huffman_cost_partial_solve_wit_6.
Axiom proof_of_huffman_cost_partial_solve_wit_7 : huffman_cost_partial_solve_wit_7.
Axiom proof_of_huffman_cost_partial_solve_wit_8 : huffman_cost_partial_solve_wit_8.
Axiom proof_of_huffman_cost_partial_solve_wit_9 : huffman_cost_partial_solve_wit_9.
Axiom proof_of_huffman_cost_partial_solve_wit_10 : huffman_cost_partial_solve_wit_10.
Axiom proof_of_huffman_cost_partial_solve_wit_11 : huffman_cost_partial_solve_wit_11.
Axiom proof_of_huffman_cost_partial_solve_wit_12 : huffman_cost_partial_solve_wit_12.
Axiom proof_of_huffman_cost_partial_solve_wit_13 : huffman_cost_partial_solve_wit_13.

End VC_Correct.
