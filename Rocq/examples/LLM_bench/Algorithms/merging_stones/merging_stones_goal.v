From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.merging_stones.merging_stones_lib.
Local Open Scope sac.
From SimpleC.Verification Require Import array2_strategy_goal.
From SimpleC.Verification Require Import array2_strategy_proof.

Module Specs.
Module mergingStones.
Definition default : naive_C_Rules.Spec ([ * i32; i32], i32)%ctype :=
  fun F =>
ALL (stones_l: (@list Z)),
HoareFun ([ * i32; i32], i32)%ctype
  (fun '((_ as stones), (_ as n)) =>
  (“ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ (((@Zlength Z) (stones_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) stones_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) stones_l ) ”
  &&  (IntArray.full stones n stones_l )))
  (fun '((_ as stones), (_ as n)) retval =>
  (“ (StoneMinimumCost stones_l retval ) ”
  &&  (IntArray.full stones n stones_l )))
  F.
End mergingStones.
End Specs.

Module FnPtrSpec.
Module mergingStones.
Definition default : Assertion :=
  func_ptr_spec ( &( "mergingStones" ) ) Specs.mergingStones.default.
End mergingStones.
End FnPtrSpec.

(*----- Function mergingStones -----*)

Definition mergingStones_safety_wit_1 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 8)) (PreH3 : (((@Zlength Z) (stones_l)) = n)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )),
  ((( &( "k" ) )) # Int  |->_)
  **  (IntArray.undef_full ( &( "dp" ) ) 64 )
  **  (IntArray.undef_full ( &( "prefix" ) ) 9 )
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full stones n stones_l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mergingStones_safety_wit_2 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (dp_flat: (@list Z)) (k: Z)  (PreH1 : (0 <= k)) (PreH2 : (k <= (n * n ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 8)) (PreH5 : (((@Zlength Z) (stones_l)) = n)) (PreH6 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH7 : ((@Forall Z) (Z.ge (1000)) stones_l )),
  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full stones n stones_l )
  **  (IntArray.undef_full ( &( "prefix" ) ) 9 )
  **  (IntArray.seg ( &( "dp" ) ) 0 k dp_flat )
  **  (IntArray.undef_seg ( &( "dp" ) ) k 64 )
|--
  “ ((n * n ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n * n )) ”
.

Definition mergingStones_safety_wit_3 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (dp_flat: (@list Z)) (k: Z)  (PreH1 : (k < (n * n ))) (PreH2 : (0 <= k)) (PreH3 : (k <= (n * n ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 8)) (PreH6 : (((@Zlength Z) (stones_l)) = n)) (PreH7 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH8 : ((@Forall Z) (Z.ge (1000)) stones_l )),
  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full stones n stones_l )
  **  (IntArray.undef_full ( &( "prefix" ) ) 9 )
  **  (IntArray.seg ( &( "dp" ) ) 0 k dp_flat )
  **  (IntArray.undef_seg ( &( "dp" ) ) k 64 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mergingStones_safety_wit_4 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (dp_flat: (@list Z)) (k: Z)  (PreH1 : (k < (n * n ))) (PreH2 : (0 <= k)) (PreH3 : (k <= (n * n ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 8)) (PreH6 : (((@Zlength Z) (stones_l)) = n)) (PreH7 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH8 : ((@Forall Z) (Z.ge (1000)) stones_l )),
  (IntArray.seg ( &( "dp" ) ) 0 (k + 1 ) ((@app Z) (dp_flat) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 64 )
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full stones n stones_l )
  **  (IntArray.undef_full ( &( "prefix" ) ) 9 )
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition mergingStones_safety_wit_5 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (dp_flat: (@list Z)) (k: Z)  (PreH1 : (k < (n * n ))) (PreH2 : (0 <= k)) (PreH3 : (k <= (n * n ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 8)) (PreH6 : (((@Zlength Z) (stones_l)) = n)) (PreH7 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH8 : ((@Forall Z) (Z.ge (1000)) stones_l )),
  (IntArray.seg ( &( "dp" ) ) 0 (k + 1 ) ((@app Z) (dp_flat) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 64 )
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full stones n stones_l )
  **  (IntArray.undef_full ( &( "prefix" ) ) 9 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mergingStones_safety_wit_6 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (dp_flat: (@list Z)) (k: Z)  (PreH1 : (k >= (n * n ))) (PreH2 : (0 <= k)) (PreH3 : (k <= (n * n ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 8)) (PreH6 : (((@Zlength Z) (stones_l)) = n)) (PreH7 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH8 : ((@Forall Z) (Z.ge (1000)) stones_l )),
  ((( &( "width" ) )) # Int  |-> n)
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full stones n stones_l )
  **  (IntArray.undef_full ( &( "prefix" ) ) 9 )
  **  (IntArray.seg ( &( "dp" ) ) 0 k dp_flat )
  **  (IntArray.undef_seg ( &( "dp" ) ) k 64 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mergingStones_safety_wit_7 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (dp_flat: (@list Z)) (k: Z)  (PreH1 : (k >= (n * n ))) (PreH2 : (0 <= k)) (PreH3 : (k <= (n * n ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 8)) (PreH6 : (((@Zlength Z) (stones_l)) = n)) (PreH7 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH8 : ((@Forall Z) (Z.ge (1000)) stones_l )),
  ((( &( "width" ) )) # Int  |-> n)
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full stones n stones_l )
  **  (IntArray.undef_full ( &( "prefix" ) ) 9 )
  **  (IntArray.seg ( &( "dp" ) ) 0 k dp_flat )
  **  (IntArray.undef_seg ( &( "dp" ) ) k 64 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mergingStones_safety_wit_8 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (dp_flat: (@list Z)) (k: Z)  (PreH1 : (k >= (n * n ))) (PreH2 : (0 <= k)) (PreH3 : (k <= (n * n ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 8)) (PreH6 : (((@Zlength Z) (stones_l)) = n)) (PreH7 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH8 : ((@Forall Z) (Z.ge (1000)) stones_l )),
  ((( &( "i" ) )) # Int  |->_)
  **  (((( &( "prefix" ) ) + (0 * sizeof(INT)))) # Int  |-> 0)
  **  (IntArray.undef_seg ( &( "prefix" ) ) 1 9 )
  **  ((( &( "width" ) )) # Int  |-> n)
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full stones n stones_l )
  **  (IntArray.seg ( &( "dp" ) ) 0 k dp_flat )
  **  (IntArray.undef_seg ( &( "dp" ) ) k 64 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mergingStones_safety_wit_9 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_init: (@list (@list Z))) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_init)) )) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (StonePrefixProgress stones_l prefix_l i )),
  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "width" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full stones n stones_l )
  **  (IntArray.seg ( &( "prefix" ) ) 0 (i + 1 ) prefix_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (i + 1 ) (n + 1 ) )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_init )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition mergingStones_safety_wit_10 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_init: (@list (@list Z))) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_init)) )) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (StonePrefixProgress stones_l prefix_l i )),
  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "width" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full stones n stones_l )
  **  (IntArray.seg ( &( "prefix" ) ) 0 (i + 1 ) prefix_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (i + 1 ) (n + 1 ) )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_init )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mergingStones_safety_wit_11 :=
(
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_init: (@list (@list Z))) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_init)) )) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (StonePrefixProgress stones_l prefix_l i )),
  (IntArray.full stones n stones_l )
  **  (IntArray.seg ( &( "prefix" ) ) 0 (i + 1 ) prefix_l )
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "width" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_seg ( &( "prefix" ) ) (i + 1 ) (n + 1 ) )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_init )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ (((Znth (i - 0 ) prefix_l 0) + (Znth i stones_l 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (i - 0 ) prefix_l 0) + (Znth i stones_l 0) )) ”
) \/
(
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_init: (@list (@list Z))) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_init)) )) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (StonePrefixProgress stones_l prefix_l i )),
  (IntArray.full stones n stones_l )
  **  (IntArray.seg ( &( "prefix" ) ) 0 (i + 1 ) prefix_l )
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "width" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_seg ( &( "prefix" ) ) (i + 1 ) (n + 1 ) )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_init )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ (((Znth (i - 0 ) prefix_l 0) + (Znth i stones_l 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (i - 0 ) prefix_l 0) + (Znth i stones_l 0) )) ”
).

Definition mergingStones_safety_wit_11_split_goal_1 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_init: (@list (@list Z))) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_init)) )) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (StonePrefixProgress stones_l prefix_l i )),
  (IntArray.full stones n stones_l )
  **  (IntArray.seg ( &( "prefix" ) ) 0 (i + 1 ) prefix_l )
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "width" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_seg ( &( "prefix" ) ) (i + 1 ) (n + 1 ) )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_init )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ (((Znth (i - 0 ) prefix_l 0) + (Znth i stones_l 0) ) <= INT_MAX) ”
.

Definition mergingStones_safety_wit_11_split_goal_2 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_init: (@list (@list Z))) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_init)) )) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (StonePrefixProgress stones_l prefix_l i )),
  (IntArray.full stones n stones_l )
  **  (IntArray.seg ( &( "prefix" ) ) 0 (i + 1 ) prefix_l )
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "width" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_seg ( &( "prefix" ) ) (i + 1 ) (n + 1 ) )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_init )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ ((INT_MIN) <= ((Znth (i - 0 ) prefix_l 0) + (Znth i stones_l 0) )) ”
.

Definition mergingStones_safety_wit_12 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_init: (@list (@list Z))) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_init)) )) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (StonePrefixProgress stones_l prefix_l i )),
  (IntArray.seg ( &( "prefix" ) ) 0 ((i + 1 ) + 1 ) ((@app Z) (prefix_l) (((@cons Z) (((Znth (i - 0 ) prefix_l 0) + (Znth i stones_l 0) )) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "prefix" ) ) ((i + 1 ) + 1 ) (n + 1 ) )
  **  (IntArray.full stones n stones_l )
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "width" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray2.full ( &( "dp" ) ) n n dp_init )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition mergingStones_safety_wit_13 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_init: (@list (@list Z))) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_init)) )) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (StonePrefixProgress stones_l prefix_l i )),
  (IntArray.seg ( &( "prefix" ) ) 0 ((i + 1 ) + 1 ) ((@app Z) (prefix_l) (((@cons Z) (((Znth (i - 0 ) prefix_l 0) + (Znth i stones_l 0) )) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "prefix" ) ) ((i + 1 ) + 1 ) (n + 1 ) )
  **  (IntArray.full stones n stones_l )
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "width" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray2.full ( &( "dp" ) ) n n dp_init )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mergingStones_safety_wit_14 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_init: (@list (@list Z))) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_init)) )) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (StonePrefixProgress stones_l prefix_l i )),
  ((( &( "row" ) )) # Int  |->_)
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "width" ) )) # Int  |-> n)
  **  (IntArray.full stones n stones_l )
  **  (IntArray.seg ( &( "prefix" ) ) 0 (i + 1 ) prefix_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (i + 1 ) (n + 1 ) )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_init )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mergingStones_safety_wit_15 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (row: Z)  (PreH1 : (row < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (0 <= row)) (PreH9 : (row <= n)) (PreH10 : (StoneZeroRows dp_l row )),
  ((( &( "col" ) )) # Int  |->_)
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "width" ) )) # Int  |-> n)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mergingStones_safety_wit_16 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (row: Z) (col: Z)  (PreH1 : (col < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (0 <= row)) (PreH9 : (row < n)) (PreH10 : (0 <= col)) (PreH11 : (col <= n)) (PreH12 : (StoneZeroProgress dp_l row col )),
  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "width" ) )) # Int  |-> n)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ ((row * n ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (row * n )) ”
.

Definition mergingStones_safety_wit_17 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (row: Z) (col: Z)  (PreH1 : (col < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (0 <= row)) (PreH9 : (row < n)) (PreH10 : (0 <= col)) (PreH11 : (col <= n)) (PreH12 : (StoneZeroProgress dp_l row col )),
  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "width" ) )) # Int  |-> n)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mergingStones_safety_wit_18 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (row: Z) (col: Z)  (PreH1 : (col < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (0 <= row)) (PreH9 : (row < n)) (PreH10 : (0 <= col)) (PreH11 : (col <= n)) (PreH12 : (StoneZeroProgress dp_l row col )),
  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "width" ) )) # Int  |-> n)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mergingStones_safety_wit_19 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (row: Z) (col: Z)  `(Inhabited (@list Z)) (PreH1 : (col < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (0 <= row)) (PreH9 : (row < n)) (PreH10 : (0 <= col)) (PreH11 : (col <= n)) (PreH12 : (StoneZeroProgress dp_l row col )),
  (((( &( "dp" ) ) + (((row * n ) + col ) * sizeof(INT)))) # Int  |-> 0)
  **  (IntArray.missing_i (( &( "dp" ) ) + ((row * n ) * sizeof(INT))) col 0 n (Znth row dp_l inhabitant) )
  **  (IntArray2.missing_i ( &( "dp" ) ) row 0 n n dp_l )
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "width" ) )) # Int  |-> n)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ ((col + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (col + 1 )) ”
.

Definition mergingStones_safety_wit_20 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (row: Z) (col: Z)  `(Inhabited (@list Z)) (PreH1 : (col < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (0 <= row)) (PreH9 : (row < n)) (PreH10 : (0 <= col)) (PreH11 : (col <= n)) (PreH12 : (StoneZeroProgress dp_l row col )),
  (((( &( "dp" ) ) + (((row * n ) + col ) * sizeof(INT)))) # Int  |-> 0)
  **  (IntArray.missing_i (( &( "dp" ) ) + ((row * n ) * sizeof(INT))) col 0 n (Znth row dp_l inhabitant) )
  **  (IntArray2.missing_i ( &( "dp" ) ) row 0 n n dp_l )
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "width" ) )) # Int  |-> n)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mergingStones_safety_wit_21 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (row: Z) (col: Z)  (PreH1 : (col >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (0 <= row)) (PreH9 : (row < n)) (PreH10 : (0 <= col)) (PreH11 : (col <= n)) (PreH12 : (StoneZeroProgress dp_l row col )),
  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "width" ) )) # Int  |-> n)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ ((row + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (row + 1 )) ”
.

Definition mergingStones_safety_wit_22 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (row: Z) (col: Z)  (PreH1 : (col >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (0 <= row)) (PreH9 : (row < n)) (PreH10 : (0 <= col)) (PreH11 : (col <= n)) (PreH12 : (StoneZeroProgress dp_l row col )),
  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "width" ) )) # Int  |-> n)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mergingStones_safety_wit_23 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (row: Z)  (PreH1 : (row >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (0 <= row)) (PreH9 : (row <= n)) (PreH10 : (StoneZeroRows dp_l row )),
  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "width" ) )) # Int  |-> n)
  **  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition mergingStones_safety_wit_24 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z)  (PreH1 : (len <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (2 <= len)) (PreH9 : (len <= (n + 1 ))) (PreH10 : (StoneLenDone stones_l dp_l n len )),
  ((( &( "left" ) )) # Int  |->_)
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "width" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mergingStones_safety_wit_25 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z) (left: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 8)) (PreH3 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH4 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH5 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH6 : (StonePrefixDone stones_l prefix_l n )) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= left)) (PreH10 : (left <= ((n - len ) + 1 ))) (PreH11 : (StoneLeftProgress stones_l dp_l n len left )),
  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "width" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ ((left + len ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (left + len )) ”
.

Definition mergingStones_safety_wit_26 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z) (left: Z)  (PreH1 : ((left + len ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 <= left)) (PreH11 : (left <= ((n - len ) + 1 ))) (PreH12 : (StoneLeftProgress stones_l dp_l n len left )),
  ((( &( "right" ) )) # Int  |->_)
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "width" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ (((left + len ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((left + len ) - 1 )) ”
.

Definition mergingStones_safety_wit_27 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z) (left: Z)  (PreH1 : ((left + len ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 <= left)) (PreH11 : (left <= ((n - len ) + 1 ))) (PreH12 : (StoneLeftProgress stones_l dp_l n len left )),
  ((( &( "right" ) )) # Int  |->_)
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "width" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ ((left + len ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (left + len )) ”
.

Definition mergingStones_safety_wit_28 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z) (left: Z)  (PreH1 : ((left + len ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 <= left)) (PreH11 : (left <= ((n - len ) + 1 ))) (PreH12 : (StoneLeftProgress stones_l dp_l n len left )),
  ((( &( "right" ) )) # Int  |->_)
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "width" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mergingStones_safety_wit_29 :=
(
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z) (left: Z)  (PreH1 : ((left + len ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 <= left)) (PreH11 : (left <= ((n - len ) + 1 ))) (PreH12 : (StoneLeftProgress stones_l dp_l n len left )),
  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  ((( &( "interval_sum" ) )) # Int  |->_)
  **  ((( &( "right" ) )) # Int  |-> ((left + len ) - 1 ))
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "width" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  (IntArray.full stones n stones_l )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ (((Znth (((left + len ) - 1 ) + 1 ) prefix_l 0) - (Znth left prefix_l 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (((left + len ) - 1 ) + 1 ) prefix_l 0) - (Znth left prefix_l 0) )) ”
) \/
(
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z) (left: Z)  (PreH1 : ((left + len ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 <= left)) (PreH11 : (left <= ((n - len ) + 1 ))) (PreH12 : (StoneLeftProgress stones_l dp_l n len left )),
  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  ((( &( "interval_sum" ) )) # Int  |->_)
  **  ((( &( "right" ) )) # Int  |-> ((left + len ) - 1 ))
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "width" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  (IntArray.full stones n stones_l )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ (((Znth (((left + len ) - 1 ) + 1 ) prefix_l 0) - (Znth left prefix_l 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (((left + len ) - 1 ) + 1 ) prefix_l 0) - (Znth left prefix_l 0) )) ”
).

Definition mergingStones_safety_wit_29_split_goal_1 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z) (left: Z)  (PreH1 : ((left + len ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 <= left)) (PreH11 : (left <= ((n - len ) + 1 ))) (PreH12 : (StoneLeftProgress stones_l dp_l n len left )),
  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  ((( &( "interval_sum" ) )) # Int  |->_)
  **  ((( &( "right" ) )) # Int  |-> ((left + len ) - 1 ))
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "width" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  (IntArray.full stones n stones_l )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ (((Znth (((left + len ) - 1 ) + 1 ) prefix_l 0) - (Znth left prefix_l 0) ) <= INT_MAX) ”
.

Definition mergingStones_safety_wit_29_split_goal_2 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z) (left: Z)  (PreH1 : ((left + len ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 <= left)) (PreH11 : (left <= ((n - len ) + 1 ))) (PreH12 : (StoneLeftProgress stones_l dp_l n len left )),
  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  ((( &( "interval_sum" ) )) # Int  |->_)
  **  ((( &( "right" ) )) # Int  |-> ((left + len ) - 1 ))
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "width" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  (IntArray.full stones n stones_l )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ ((INT_MIN) <= ((Znth (((left + len ) - 1 ) + 1 ) prefix_l 0) - (Znth left prefix_l 0) )) ”
.

Definition mergingStones_safety_wit_30 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z) (left: Z)  (PreH1 : ((left + len ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 <= left)) (PreH11 : (left <= ((n - len ) + 1 ))) (PreH12 : (StoneLeftProgress stones_l dp_l n len left )),
  ((( &( "interval_sum" ) )) # Int  |->_)
  **  ((( &( "right" ) )) # Int  |-> ((left + len ) - 1 ))
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "width" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ ((((left + len ) - 1 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((left + len ) - 1 ) + 1 )) ”
.

Definition mergingStones_safety_wit_31 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z) (left: Z)  (PreH1 : ((left + len ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 <= left)) (PreH11 : (left <= ((n - len ) + 1 ))) (PreH12 : (StoneLeftProgress stones_l dp_l n len left )),
  ((( &( "interval_sum" ) )) # Int  |->_)
  **  ((( &( "right" ) )) # Int  |-> ((left + len ) - 1 ))
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "width" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mergingStones_safety_wit_32 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z) (left: Z)  (PreH1 : ((left + len ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 <= left)) (PreH11 : (left <= ((n - len ) + 1 ))) (PreH12 : (StoneLeftProgress stones_l dp_l n len left )),
  ((( &( "best" ) )) # Int  |->_)
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  ((( &( "interval_sum" ) )) # Int  |-> ((Znth (((left + len ) - 1 ) + 1 ) prefix_l 0) - (Znth left prefix_l 0) ))
  **  ((( &( "right" ) )) # Int  |-> ((left + len ) - 1 ))
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "width" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  (IntArray.full stones n stones_l )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ (1000000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000000) ”
.

Definition mergingStones_safety_wit_33 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z) (left: Z) (right: Z) (split: Z) (interval_sum: Z) (best: Z)  (PreH1 : (split < right)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 <= left)) (PreH11 : ((left + len ) <= n)) (PreH12 : (right = ((left + len ) - 1 ))) (PreH13 : (left <= split)) (PreH14 : (split <= right)) (PreH15 : (interval_sum = (sum (((@sublist Z) (left) ((right + 1 )) (stones_l)))))) (PreH16 : (2 <= interval_sum)) (PreH17 : (interval_sum <= 8000)) (PreH18 : (0 <= best)) (PreH19 : (best <= 1000000)) (PreH20 : (StoneSplitProgress stones_l dp_l n len left split best )),
  ((( &( "left_value" ) )) # Int  |->_)
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "width" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "interval_sum" ) )) # Int  |-> interval_sum)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ ((left * n ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (left * n )) ”
.

Definition mergingStones_safety_wit_34 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z) (left: Z) (right: Z) (split: Z) (interval_sum: Z) (best: Z)  (PreH1 : (split < right)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 <= left)) (PreH11 : ((left + len ) <= n)) (PreH12 : (right = ((left + len ) - 1 ))) (PreH13 : (left <= split)) (PreH14 : (split <= right)) (PreH15 : (interval_sum = (sum (((@sublist Z) (left) ((right + 1 )) (stones_l)))))) (PreH16 : (2 <= interval_sum)) (PreH17 : (interval_sum <= 8000)) (PreH18 : (0 <= best)) (PreH19 : (best <= 1000000)) (PreH20 : (StoneSplitProgress stones_l dp_l n len left split best )),
  ((( &( "left_value" ) )) # Int  |->_)
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "width" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "interval_sum" ) )) # Int  |-> interval_sum)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mergingStones_safety_wit_35 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z) (left: Z) (right: Z) (split: Z) (interval_sum: Z) (best: Z) (left_value: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 8)) (PreH3 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH4 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH5 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH6 : (StonePrefixDone stones_l prefix_l n )) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= left)) (PreH10 : ((left + len ) <= n)) (PreH11 : (right = ((left + len ) - 1 ))) (PreH12 : (left <= split)) (PreH13 : (split <= right)) (PreH14 : (interval_sum = (sum (((@sublist Z) (left) ((right + 1 )) (stones_l)))))) (PreH15 : (2 <= interval_sum)) (PreH16 : (interval_sum <= 8000)) (PreH17 : (0 <= best)) (PreH18 : (best <= 1000000)) (PreH19 : (StoneSplitProgress stones_l dp_l n len left split best )) (PreH20 : (split < right)) (PreH21 : (left_value = (Znth split (Znth left dp_l inhabitant) 0))),
  ((( &( "right_value" ) )) # Int  |->_)
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "width" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "interval_sum" ) )) # Int  |-> interval_sum)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "left_value" ) )) # Int  |-> left_value)
  **  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ (((split + 1 ) * n ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((split + 1 ) * n )) ”
.

Definition mergingStones_safety_wit_36 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z) (left: Z) (right: Z) (split: Z) (interval_sum: Z) (best: Z) (left_value: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 8)) (PreH3 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH4 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH5 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH6 : (StonePrefixDone stones_l prefix_l n )) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= left)) (PreH10 : ((left + len ) <= n)) (PreH11 : (right = ((left + len ) - 1 ))) (PreH12 : (left <= split)) (PreH13 : (split <= right)) (PreH14 : (interval_sum = (sum (((@sublist Z) (left) ((right + 1 )) (stones_l)))))) (PreH15 : (2 <= interval_sum)) (PreH16 : (interval_sum <= 8000)) (PreH17 : (0 <= best)) (PreH18 : (best <= 1000000)) (PreH19 : (StoneSplitProgress stones_l dp_l n len left split best )) (PreH20 : (split < right)) (PreH21 : (left_value = (Znth split (Znth left dp_l inhabitant) 0))),
  ((( &( "right_value" ) )) # Int  |->_)
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "width" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "interval_sum" ) )) # Int  |-> interval_sum)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "left_value" ) )) # Int  |-> left_value)
  **  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ ((split + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (split + 1 )) ”
.

Definition mergingStones_safety_wit_37 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z) (left: Z) (right: Z) (split: Z) (interval_sum: Z) (best: Z) (left_value: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 8)) (PreH3 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH4 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH5 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH6 : (StonePrefixDone stones_l prefix_l n )) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= left)) (PreH10 : ((left + len ) <= n)) (PreH11 : (right = ((left + len ) - 1 ))) (PreH12 : (left <= split)) (PreH13 : (split <= right)) (PreH14 : (interval_sum = (sum (((@sublist Z) (left) ((right + 1 )) (stones_l)))))) (PreH15 : (2 <= interval_sum)) (PreH16 : (interval_sum <= 8000)) (PreH17 : (0 <= best)) (PreH18 : (best <= 1000000)) (PreH19 : (StoneSplitProgress stones_l dp_l n len left split best )) (PreH20 : (split < right)) (PreH21 : (left_value = (Znth split (Znth left dp_l inhabitant) 0))),
  ((( &( "right_value" ) )) # Int  |->_)
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "width" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "interval_sum" ) )) # Int  |-> interval_sum)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "left_value" ) )) # Int  |-> left_value)
  **  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mergingStones_safety_wit_38 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z) (left: Z) (right: Z) (split: Z) (interval_sum: Z) (best: Z) (left_value: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 8)) (PreH3 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH4 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH5 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH6 : (StonePrefixDone stones_l prefix_l n )) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= left)) (PreH10 : ((left + len ) <= n)) (PreH11 : (right = ((left + len ) - 1 ))) (PreH12 : (left <= split)) (PreH13 : (split <= right)) (PreH14 : (interval_sum = (sum (((@sublist Z) (left) ((right + 1 )) (stones_l)))))) (PreH15 : (2 <= interval_sum)) (PreH16 : (interval_sum <= 8000)) (PreH17 : (0 <= best)) (PreH18 : (best <= 1000000)) (PreH19 : (StoneSplitProgress stones_l dp_l n len left split best )) (PreH20 : (split < right)) (PreH21 : (left_value = (Znth split (Znth left dp_l inhabitant) 0))),
  ((( &( "right_value" ) )) # Int  |->_)
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "width" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "interval_sum" ) )) # Int  |-> interval_sum)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "left_value" ) )) # Int  |-> left_value)
  **  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mergingStones_safety_wit_39 :=
(
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z) (left: Z) (right: Z) (split: Z) (interval_sum: Z) (best: Z) (left_value: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 8)) (PreH3 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH4 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH5 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH6 : (StonePrefixDone stones_l prefix_l n )) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= left)) (PreH10 : ((left + len ) <= n)) (PreH11 : (right = ((left + len ) - 1 ))) (PreH12 : (left <= split)) (PreH13 : (split <= right)) (PreH14 : (interval_sum = (sum (((@sublist Z) (left) ((right + 1 )) (stones_l)))))) (PreH15 : (2 <= interval_sum)) (PreH16 : (interval_sum <= 8000)) (PreH17 : (0 <= best)) (PreH18 : (best <= 1000000)) (PreH19 : (StoneSplitProgress stones_l dp_l n len left split best )) (PreH20 : (split < right)) (PreH21 : (left_value = (Znth split (Znth left dp_l inhabitant) 0))),
  ((( &( "candidate" ) )) # Int  |->_)
  **  (((( &( "dp" ) ) + ((((split + 1 ) * n ) + right ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (right) ((Znth (split + 1 ) dp_l inhabitant)) (0)))
  **  (IntArray.missing_i (( &( "dp" ) ) + (((split + 1 ) * n ) * sizeof(INT))) right 0 n (Znth (split + 1 ) dp_l inhabitant) )
  **  (IntArray2.missing_i ( &( "dp" ) ) (split + 1 ) 0 n n dp_l )
  **  ((( &( "right_value" ) )) # Int  |-> ((@Znth Z) (right) ((Znth (split + 1 ) dp_l inhabitant)) (0)))
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "width" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "interval_sum" ) )) # Int  |-> interval_sum)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "left_value" ) )) # Int  |-> left_value)
  **  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ (((left_value + ((@Znth Z) (right) ((Znth (split + 1 ) dp_l inhabitant)) (0)) ) + interval_sum ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((left_value + ((@Znth Z) (right) ((Znth (split + 1 ) dp_l inhabitant)) (0)) ) + interval_sum )) ”
) \/
(
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z) (left: Z) (right: Z) (split: Z) (interval_sum: Z) (best: Z) (left_value: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 8)) (PreH3 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH4 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH5 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH6 : (StonePrefixDone stones_l prefix_l n )) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= left)) (PreH10 : ((left + len ) <= n)) (PreH11 : (right = ((left + len ) - 1 ))) (PreH12 : (left <= split)) (PreH13 : (split <= right)) (PreH14 : (interval_sum = (sum (((@sublist Z) (left) ((right + 1 )) (stones_l)))))) (PreH15 : (2 <= interval_sum)) (PreH16 : (interval_sum <= 8000)) (PreH17 : (0 <= best)) (PreH18 : (best <= 1000000)) (PreH19 : (StoneSplitProgress stones_l dp_l n len left split best )) (PreH20 : (split < right)) (PreH21 : (left_value = (Znth split (Znth left dp_l inhabitant) 0))),
  ((( &( "candidate" ) )) # Int  |->_)
  **  (((( &( "dp" ) ) + ((((split + 1 ) * n ) + right ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (right) ((Znth (split + 1 ) dp_l inhabitant)) (0)))
  **  (IntArray.missing_i (( &( "dp" ) ) + (((split + 1 ) * n ) * sizeof(INT))) right 0 n (Znth (split + 1 ) dp_l inhabitant) )
  **  (IntArray2.missing_i ( &( "dp" ) ) (split + 1 ) 0 n n dp_l )
  **  ((( &( "right_value" ) )) # Int  |-> ((@Znth Z) (right) ((Znth (split + 1 ) dp_l inhabitant)) (0)))
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "width" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "interval_sum" ) )) # Int  |-> interval_sum)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "left_value" ) )) # Int  |-> left_value)
  **  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ (((left_value + ((@Znth Z) (right) ((Znth (split + 1 ) dp_l inhabitant)) (0)) ) + interval_sum ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((left_value + ((@Znth Z) (right) ((Znth (split + 1 ) dp_l inhabitant)) (0)) ) + interval_sum )) ”
).

Definition mergingStones_safety_wit_39_split_goal_1 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z) (left: Z) (right: Z) (split: Z) (interval_sum: Z) (best: Z) (left_value: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 8)) (PreH3 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH4 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH5 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH6 : (StonePrefixDone stones_l prefix_l n )) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= left)) (PreH10 : ((left + len ) <= n)) (PreH11 : (right = ((left + len ) - 1 ))) (PreH12 : (left <= split)) (PreH13 : (split <= right)) (PreH14 : (interval_sum = (sum (((@sublist Z) (left) ((right + 1 )) (stones_l)))))) (PreH15 : (2 <= interval_sum)) (PreH16 : (interval_sum <= 8000)) (PreH17 : (0 <= best)) (PreH18 : (best <= 1000000)) (PreH19 : (StoneSplitProgress stones_l dp_l n len left split best )) (PreH20 : (split < right)) (PreH21 : (left_value = (Znth split (Znth left dp_l inhabitant) 0))),
  ((( &( "candidate" ) )) # Int  |->_)
  **  (((( &( "dp" ) ) + ((((split + 1 ) * n ) + right ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (right) ((Znth (split + 1 ) dp_l inhabitant)) (0)))
  **  (IntArray.missing_i (( &( "dp" ) ) + (((split + 1 ) * n ) * sizeof(INT))) right 0 n (Znth (split + 1 ) dp_l inhabitant) )
  **  (IntArray2.missing_i ( &( "dp" ) ) (split + 1 ) 0 n n dp_l )
  **  ((( &( "right_value" ) )) # Int  |-> ((@Znth Z) (right) ((Znth (split + 1 ) dp_l inhabitant)) (0)))
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "width" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "interval_sum" ) )) # Int  |-> interval_sum)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "left_value" ) )) # Int  |-> left_value)
  **  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ (((left_value + ((@Znth Z) (right) ((Znth (split + 1 ) dp_l inhabitant)) (0)) ) + interval_sum ) <= INT_MAX) ”
.

Definition mergingStones_safety_wit_39_split_goal_2 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z) (left: Z) (right: Z) (split: Z) (interval_sum: Z) (best: Z) (left_value: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 8)) (PreH3 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH4 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH5 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH6 : (StonePrefixDone stones_l prefix_l n )) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= left)) (PreH10 : ((left + len ) <= n)) (PreH11 : (right = ((left + len ) - 1 ))) (PreH12 : (left <= split)) (PreH13 : (split <= right)) (PreH14 : (interval_sum = (sum (((@sublist Z) (left) ((right + 1 )) (stones_l)))))) (PreH15 : (2 <= interval_sum)) (PreH16 : (interval_sum <= 8000)) (PreH17 : (0 <= best)) (PreH18 : (best <= 1000000)) (PreH19 : (StoneSplitProgress stones_l dp_l n len left split best )) (PreH20 : (split < right)) (PreH21 : (left_value = (Znth split (Znth left dp_l inhabitant) 0))),
  ((( &( "candidate" ) )) # Int  |->_)
  **  (((( &( "dp" ) ) + ((((split + 1 ) * n ) + right ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (right) ((Znth (split + 1 ) dp_l inhabitant)) (0)))
  **  (IntArray.missing_i (( &( "dp" ) ) + (((split + 1 ) * n ) * sizeof(INT))) right 0 n (Znth (split + 1 ) dp_l inhabitant) )
  **  (IntArray2.missing_i ( &( "dp" ) ) (split + 1 ) 0 n n dp_l )
  **  ((( &( "right_value" ) )) # Int  |-> ((@Znth Z) (right) ((Znth (split + 1 ) dp_l inhabitant)) (0)))
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "width" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "interval_sum" ) )) # Int  |-> interval_sum)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "left_value" ) )) # Int  |-> left_value)
  **  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ ((INT_MIN) <= ((left_value + ((@Znth Z) (right) ((Znth (split + 1 ) dp_l inhabitant)) (0)) ) + interval_sum )) ”
.

Definition mergingStones_safety_wit_40 :=
(
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z) (left: Z) (right: Z) (split: Z) (interval_sum: Z) (best: Z) (left_value: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 8)) (PreH3 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH4 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH5 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH6 : (StonePrefixDone stones_l prefix_l n )) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= left)) (PreH10 : ((left + len ) <= n)) (PreH11 : (right = ((left + len ) - 1 ))) (PreH12 : (left <= split)) (PreH13 : (split <= right)) (PreH14 : (interval_sum = (sum (((@sublist Z) (left) ((right + 1 )) (stones_l)))))) (PreH15 : (2 <= interval_sum)) (PreH16 : (interval_sum <= 8000)) (PreH17 : (0 <= best)) (PreH18 : (best <= 1000000)) (PreH19 : (StoneSplitProgress stones_l dp_l n len left split best )) (PreH20 : (split < right)) (PreH21 : (left_value = (Znth split (Znth left dp_l inhabitant) 0))),
  ((( &( "candidate" ) )) # Int  |->_)
  **  (((( &( "dp" ) ) + ((((split + 1 ) * n ) + right ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (right) ((Znth (split + 1 ) dp_l inhabitant)) (0)))
  **  (IntArray.missing_i (( &( "dp" ) ) + (((split + 1 ) * n ) * sizeof(INT))) right 0 n (Znth (split + 1 ) dp_l inhabitant) )
  **  (IntArray2.missing_i ( &( "dp" ) ) (split + 1 ) 0 n n dp_l )
  **  ((( &( "right_value" ) )) # Int  |-> ((@Znth Z) (right) ((Znth (split + 1 ) dp_l inhabitant)) (0)))
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "width" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "interval_sum" ) )) # Int  |-> interval_sum)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "left_value" ) )) # Int  |-> left_value)
  **  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ ((left_value + ((@Znth Z) (right) ((Znth (split + 1 ) dp_l inhabitant)) (0)) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (left_value + ((@Znth Z) (right) ((Znth (split + 1 ) dp_l inhabitant)) (0)) )) ”
) \/
(
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z) (left: Z) (right: Z) (split: Z) (interval_sum: Z) (best: Z) (left_value: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 8)) (PreH3 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH4 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH5 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH6 : (StonePrefixDone stones_l prefix_l n )) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= left)) (PreH10 : ((left + len ) <= n)) (PreH11 : (right = ((left + len ) - 1 ))) (PreH12 : (left <= split)) (PreH13 : (split <= right)) (PreH14 : (interval_sum = (sum (((@sublist Z) (left) ((right + 1 )) (stones_l)))))) (PreH15 : (2 <= interval_sum)) (PreH16 : (interval_sum <= 8000)) (PreH17 : (0 <= best)) (PreH18 : (best <= 1000000)) (PreH19 : (StoneSplitProgress stones_l dp_l n len left split best )) (PreH20 : (split < right)) (PreH21 : (left_value = (Znth split (Znth left dp_l inhabitant) 0))),
  ((( &( "candidate" ) )) # Int  |->_)
  **  (((( &( "dp" ) ) + ((((split + 1 ) * n ) + right ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (right) ((Znth (split + 1 ) dp_l inhabitant)) (0)))
  **  (IntArray.missing_i (( &( "dp" ) ) + (((split + 1 ) * n ) * sizeof(INT))) right 0 n (Znth (split + 1 ) dp_l inhabitant) )
  **  (IntArray2.missing_i ( &( "dp" ) ) (split + 1 ) 0 n n dp_l )
  **  ((( &( "right_value" ) )) # Int  |-> ((@Znth Z) (right) ((Znth (split + 1 ) dp_l inhabitant)) (0)))
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "width" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "interval_sum" ) )) # Int  |-> interval_sum)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "left_value" ) )) # Int  |-> left_value)
  **  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ ((left_value + ((@Znth Z) (right) ((Znth (split + 1 ) dp_l inhabitant)) (0)) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (left_value + ((@Znth Z) (right) ((Znth (split + 1 ) dp_l inhabitant)) (0)) )) ”
).

Definition mergingStones_safety_wit_40_split_goal_1 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z) (left: Z) (right: Z) (split: Z) (interval_sum: Z) (best: Z) (left_value: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 8)) (PreH3 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH4 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH5 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH6 : (StonePrefixDone stones_l prefix_l n )) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= left)) (PreH10 : ((left + len ) <= n)) (PreH11 : (right = ((left + len ) - 1 ))) (PreH12 : (left <= split)) (PreH13 : (split <= right)) (PreH14 : (interval_sum = (sum (((@sublist Z) (left) ((right + 1 )) (stones_l)))))) (PreH15 : (2 <= interval_sum)) (PreH16 : (interval_sum <= 8000)) (PreH17 : (0 <= best)) (PreH18 : (best <= 1000000)) (PreH19 : (StoneSplitProgress stones_l dp_l n len left split best )) (PreH20 : (split < right)) (PreH21 : (left_value = (Znth split (Znth left dp_l inhabitant) 0))),
  ((( &( "candidate" ) )) # Int  |->_)
  **  (((( &( "dp" ) ) + ((((split + 1 ) * n ) + right ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (right) ((Znth (split + 1 ) dp_l inhabitant)) (0)))
  **  (IntArray.missing_i (( &( "dp" ) ) + (((split + 1 ) * n ) * sizeof(INT))) right 0 n (Znth (split + 1 ) dp_l inhabitant) )
  **  (IntArray2.missing_i ( &( "dp" ) ) (split + 1 ) 0 n n dp_l )
  **  ((( &( "right_value" ) )) # Int  |-> ((@Znth Z) (right) ((Znth (split + 1 ) dp_l inhabitant)) (0)))
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "width" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "interval_sum" ) )) # Int  |-> interval_sum)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "left_value" ) )) # Int  |-> left_value)
  **  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ ((left_value + ((@Znth Z) (right) ((Znth (split + 1 ) dp_l inhabitant)) (0)) ) <= INT_MAX) ”
.

Definition mergingStones_safety_wit_40_split_goal_2 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z) (left: Z) (right: Z) (split: Z) (interval_sum: Z) (best: Z) (left_value: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 8)) (PreH3 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH4 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH5 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH6 : (StonePrefixDone stones_l prefix_l n )) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= left)) (PreH10 : ((left + len ) <= n)) (PreH11 : (right = ((left + len ) - 1 ))) (PreH12 : (left <= split)) (PreH13 : (split <= right)) (PreH14 : (interval_sum = (sum (((@sublist Z) (left) ((right + 1 )) (stones_l)))))) (PreH15 : (2 <= interval_sum)) (PreH16 : (interval_sum <= 8000)) (PreH17 : (0 <= best)) (PreH18 : (best <= 1000000)) (PreH19 : (StoneSplitProgress stones_l dp_l n len left split best )) (PreH20 : (split < right)) (PreH21 : (left_value = (Znth split (Znth left dp_l inhabitant) 0))),
  ((( &( "candidate" ) )) # Int  |->_)
  **  (((( &( "dp" ) ) + ((((split + 1 ) * n ) + right ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (right) ((Znth (split + 1 ) dp_l inhabitant)) (0)))
  **  (IntArray.missing_i (( &( "dp" ) ) + (((split + 1 ) * n ) * sizeof(INT))) right 0 n (Znth (split + 1 ) dp_l inhabitant) )
  **  (IntArray2.missing_i ( &( "dp" ) ) (split + 1 ) 0 n n dp_l )
  **  ((( &( "right_value" ) )) # Int  |-> ((@Znth Z) (right) ((Znth (split + 1 ) dp_l inhabitant)) (0)))
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "width" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "interval_sum" ) )) # Int  |-> interval_sum)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "left_value" ) )) # Int  |-> left_value)
  **  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ ((INT_MIN) <= (left_value + ((@Znth Z) (right) ((Znth (split + 1 ) dp_l inhabitant)) (0)) )) ”
.

Definition mergingStones_safety_wit_41 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z) (left: Z) (right: Z) (split: Z) (interval_sum: Z) (best: Z) (left_value: Z)  `(Inhabited (@list Z)) (PreH1 : (((left_value + ((@Znth Z) (right) ((Znth (split + 1 ) dp_l inhabitant)) (0)) ) + interval_sum ) < best)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 <= left)) (PreH11 : ((left + len ) <= n)) (PreH12 : (right = ((left + len ) - 1 ))) (PreH13 : (left <= split)) (PreH14 : (split <= right)) (PreH15 : (interval_sum = (sum (((@sublist Z) (left) ((right + 1 )) (stones_l)))))) (PreH16 : (2 <= interval_sum)) (PreH17 : (interval_sum <= 8000)) (PreH18 : (0 <= best)) (PreH19 : (best <= 1000000)) (PreH20 : (StoneSplitProgress stones_l dp_l n len left split best )) (PreH21 : (split < right)) (PreH22 : (left_value = (Znth split (Znth left dp_l inhabitant) 0))),
  (((( &( "dp" ) ) + ((((split + 1 ) * n ) + right ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (right) ((Znth (split + 1 ) dp_l inhabitant)) (0)))
  **  (IntArray.missing_i (( &( "dp" ) ) + (((split + 1 ) * n ) * sizeof(INT))) right 0 n (Znth (split + 1 ) dp_l inhabitant) )
  **  (IntArray2.missing_i ( &( "dp" ) ) (split + 1 ) 0 n n dp_l )
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "width" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "interval_sum" ) )) # Int  |-> interval_sum)
  **  ((( &( "best" ) )) # Int  |-> ((left_value + ((@Znth Z) (right) ((Znth (split + 1 ) dp_l inhabitant)) (0)) ) + interval_sum ))
  **  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ ((split + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (split + 1 )) ”
.

Definition mergingStones_safety_wit_42 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z) (left: Z) (right: Z) (split: Z) (interval_sum: Z) (best: Z) (left_value: Z)  `(Inhabited (@list Z)) (PreH1 : (((left_value + ((@Znth Z) (right) ((Znth (split + 1 ) dp_l inhabitant)) (0)) ) + interval_sum ) < best)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 <= left)) (PreH11 : ((left + len ) <= n)) (PreH12 : (right = ((left + len ) - 1 ))) (PreH13 : (left <= split)) (PreH14 : (split <= right)) (PreH15 : (interval_sum = (sum (((@sublist Z) (left) ((right + 1 )) (stones_l)))))) (PreH16 : (2 <= interval_sum)) (PreH17 : (interval_sum <= 8000)) (PreH18 : (0 <= best)) (PreH19 : (best <= 1000000)) (PreH20 : (StoneSplitProgress stones_l dp_l n len left split best )) (PreH21 : (split < right)) (PreH22 : (left_value = (Znth split (Znth left dp_l inhabitant) 0))),
  (((( &( "dp" ) ) + ((((split + 1 ) * n ) + right ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (right) ((Znth (split + 1 ) dp_l inhabitant)) (0)))
  **  (IntArray.missing_i (( &( "dp" ) ) + (((split + 1 ) * n ) * sizeof(INT))) right 0 n (Znth (split + 1 ) dp_l inhabitant) )
  **  (IntArray2.missing_i ( &( "dp" ) ) (split + 1 ) 0 n n dp_l )
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "width" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "interval_sum" ) )) # Int  |-> interval_sum)
  **  ((( &( "best" ) )) # Int  |-> ((left_value + ((@Znth Z) (right) ((Znth (split + 1 ) dp_l inhabitant)) (0)) ) + interval_sum ))
  **  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mergingStones_safety_wit_43 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z) (left: Z) (right: Z) (split: Z) (interval_sum: Z) (best: Z) (left_value: Z)  `(Inhabited (@list Z)) (PreH1 : (((left_value + ((@Znth Z) (right) ((Znth (split + 1 ) dp_l inhabitant)) (0)) ) + interval_sum ) >= best)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 <= left)) (PreH11 : ((left + len ) <= n)) (PreH12 : (right = ((left + len ) - 1 ))) (PreH13 : (left <= split)) (PreH14 : (split <= right)) (PreH15 : (interval_sum = (sum (((@sublist Z) (left) ((right + 1 )) (stones_l)))))) (PreH16 : (2 <= interval_sum)) (PreH17 : (interval_sum <= 8000)) (PreH18 : (0 <= best)) (PreH19 : (best <= 1000000)) (PreH20 : (StoneSplitProgress stones_l dp_l n len left split best )) (PreH21 : (split < right)) (PreH22 : (left_value = (Znth split (Znth left dp_l inhabitant) 0))),
  (((( &( "dp" ) ) + ((((split + 1 ) * n ) + right ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (right) ((Znth (split + 1 ) dp_l inhabitant)) (0)))
  **  (IntArray.missing_i (( &( "dp" ) ) + (((split + 1 ) * n ) * sizeof(INT))) right 0 n (Znth (split + 1 ) dp_l inhabitant) )
  **  (IntArray2.missing_i ( &( "dp" ) ) (split + 1 ) 0 n n dp_l )
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "width" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "interval_sum" ) )) # Int  |-> interval_sum)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ ((split + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (split + 1 )) ”
.

Definition mergingStones_safety_wit_44 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z) (left: Z) (right: Z) (split: Z) (interval_sum: Z) (best: Z) (left_value: Z)  `(Inhabited (@list Z)) (PreH1 : (((left_value + ((@Znth Z) (right) ((Znth (split + 1 ) dp_l inhabitant)) (0)) ) + interval_sum ) >= best)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 <= left)) (PreH11 : ((left + len ) <= n)) (PreH12 : (right = ((left + len ) - 1 ))) (PreH13 : (left <= split)) (PreH14 : (split <= right)) (PreH15 : (interval_sum = (sum (((@sublist Z) (left) ((right + 1 )) (stones_l)))))) (PreH16 : (2 <= interval_sum)) (PreH17 : (interval_sum <= 8000)) (PreH18 : (0 <= best)) (PreH19 : (best <= 1000000)) (PreH20 : (StoneSplitProgress stones_l dp_l n len left split best )) (PreH21 : (split < right)) (PreH22 : (left_value = (Znth split (Znth left dp_l inhabitant) 0))),
  (((( &( "dp" ) ) + ((((split + 1 ) * n ) + right ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (right) ((Znth (split + 1 ) dp_l inhabitant)) (0)))
  **  (IntArray.missing_i (( &( "dp" ) ) + (((split + 1 ) * n ) * sizeof(INT))) right 0 n (Znth (split + 1 ) dp_l inhabitant) )
  **  (IntArray2.missing_i ( &( "dp" ) ) (split + 1 ) 0 n n dp_l )
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "width" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "interval_sum" ) )) # Int  |-> interval_sum)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mergingStones_safety_wit_45 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z) (left: Z) (right: Z) (split: Z) (interval_sum: Z) (best: Z)  (PreH1 : (split >= right)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 <= left)) (PreH11 : ((left + len ) <= n)) (PreH12 : (right = ((left + len ) - 1 ))) (PreH13 : (left <= split)) (PreH14 : (split <= right)) (PreH15 : (interval_sum = (sum (((@sublist Z) (left) ((right + 1 )) (stones_l)))))) (PreH16 : (2 <= interval_sum)) (PreH17 : (interval_sum <= 8000)) (PreH18 : (0 <= best)) (PreH19 : (best <= 1000000)) (PreH20 : (StoneSplitProgress stones_l dp_l n len left split best )),
  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "width" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "interval_sum" ) )) # Int  |-> interval_sum)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ ((left * n ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (left * n )) ”
.

Definition mergingStones_safety_wit_46 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z) (left: Z) (right: Z) (split: Z) (interval_sum: Z) (best: Z)  (PreH1 : (split >= right)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 <= left)) (PreH11 : ((left + len ) <= n)) (PreH12 : (right = ((left + len ) - 1 ))) (PreH13 : (left <= split)) (PreH14 : (split <= right)) (PreH15 : (interval_sum = (sum (((@sublist Z) (left) ((right + 1 )) (stones_l)))))) (PreH16 : (2 <= interval_sum)) (PreH17 : (interval_sum <= 8000)) (PreH18 : (0 <= best)) (PreH19 : (best <= 1000000)) (PreH20 : (StoneSplitProgress stones_l dp_l n len left split best )),
  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "width" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "interval_sum" ) )) # Int  |-> interval_sum)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mergingStones_safety_wit_47 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z) (left: Z) (right: Z) (split: Z) (interval_sum: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (split >= right)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 <= left)) (PreH11 : ((left + len ) <= n)) (PreH12 : (right = ((left + len ) - 1 ))) (PreH13 : (left <= split)) (PreH14 : (split <= right)) (PreH15 : (interval_sum = (sum (((@sublist Z) (left) ((right + 1 )) (stones_l)))))) (PreH16 : (2 <= interval_sum)) (PreH17 : (interval_sum <= 8000)) (PreH18 : (0 <= best)) (PreH19 : (best <= 1000000)) (PreH20 : (StoneSplitProgress stones_l dp_l n len left split best )),
  (((( &( "dp" ) ) + (((left * n ) + right ) * sizeof(INT)))) # Int  |-> best)
  **  (IntArray.missing_i (( &( "dp" ) ) + ((left * n ) * sizeof(INT))) right 0 n (Znth left dp_l inhabitant) )
  **  (IntArray2.missing_i ( &( "dp" ) ) left 0 n n dp_l )
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "width" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ ((left + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (left + 1 )) ”
.

Definition mergingStones_safety_wit_48 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z) (left: Z) (right: Z) (split: Z) (interval_sum: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (split >= right)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 <= left)) (PreH11 : ((left + len ) <= n)) (PreH12 : (right = ((left + len ) - 1 ))) (PreH13 : (left <= split)) (PreH14 : (split <= right)) (PreH15 : (interval_sum = (sum (((@sublist Z) (left) ((right + 1 )) (stones_l)))))) (PreH16 : (2 <= interval_sum)) (PreH17 : (interval_sum <= 8000)) (PreH18 : (0 <= best)) (PreH19 : (best <= 1000000)) (PreH20 : (StoneSplitProgress stones_l dp_l n len left split best )),
  (((( &( "dp" ) ) + (((left * n ) + right ) * sizeof(INT)))) # Int  |-> best)
  **  (IntArray.missing_i (( &( "dp" ) ) + ((left * n ) * sizeof(INT))) right 0 n (Znth left dp_l inhabitant) )
  **  (IntArray2.missing_i ( &( "dp" ) ) left 0 n n dp_l )
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "width" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mergingStones_safety_wit_49 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z) (left: Z)  (PreH1 : ((left + len ) > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 <= left)) (PreH11 : (left <= ((n - len ) + 1 ))) (PreH12 : (StoneLeftProgress stones_l dp_l n len left )),
  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "width" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ ((len + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (len + 1 )) ”
.

Definition mergingStones_safety_wit_50 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z) (left: Z)  (PreH1 : ((left + len ) > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 <= left)) (PreH11 : (left <= ((n - len ) + 1 ))) (PreH12 : (StoneLeftProgress stones_l dp_l n len left )),
  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "width" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mergingStones_safety_wit_51 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z)  (PreH1 : (len > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (2 <= len)) (PreH9 : (len <= (n + 1 ))) (PreH10 : (StoneLenDone stones_l dp_l n len )),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "width" ) )) # Int  |-> n)
  **  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition mergingStones_safety_wit_52 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z)  (PreH1 : (len > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (2 <= len)) (PreH9 : (len <= (n + 1 ))) (PreH10 : (StoneLenDone stones_l dp_l n len )),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "width" ) )) # Int  |-> n)
  **  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ ((0 * n ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (0 * n )) ”
.

Definition mergingStones_safety_wit_53 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z)  (PreH1 : (len > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (2 <= len)) (PreH9 : (len <= (n + 1 ))) (PreH10 : (StoneLenDone stones_l dp_l n len )),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "width" ) )) # Int  |-> n)
  **  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mergingStones_safety_wit_54 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z)  (PreH1 : (len > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (2 <= len)) (PreH9 : (len <= (n + 1 ))) (PreH10 : (StoneLenDone stones_l dp_l n len )),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "width" ) )) # Int  |-> n)
  **  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mergingStones_safety_wit_55 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z)  (PreH1 : (len > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (2 <= len)) (PreH9 : (len <= (n + 1 ))) (PreH10 : (StoneLenDone stones_l dp_l n len )),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "stones" ) )) # Ptr  |-> stones)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "width" ) )) # Int  |-> n)
  **  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mergingStones_entail_wit_1 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 8)) (PreH3 : (((@Zlength Z) (stones_l)) = n)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )),
  (IntArray.undef_full ( &( "dp" ) ) 64 )
  **  (IntArray.undef_full ( &( "prefix" ) ) 9 )
  **  (IntArray.full stones n stones_l )
|--
  EX (dp_flat: (@list Z)) ,
  “ (0 <= 0) ”
  &&  “ (0 <= (n * n )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ (((@Zlength Z) (stones_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) stones_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) stones_l ) ”
  &&  (IntArray.full stones n stones_l )
  **  (IntArray.undef_full ( &( "prefix" ) ) 9 )
  **  (IntArray.seg ( &( "dp" ) ) 0 0 dp_flat )
  **  (IntArray.undef_seg ( &( "dp" ) ) 0 64 )
.

Definition mergingStones_entail_wit_2 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (dp_flat: (@list Z)) (k: Z)  (PreH1 : (k < (n * n ))) (PreH2 : (0 <= k)) (PreH3 : (k <= (n * n ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 8)) (PreH6 : (((@Zlength Z) (stones_l)) = n)) (PreH7 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH8 : ((@Forall Z) (Z.ge (1000)) stones_l )),
  (IntArray.seg ( &( "dp" ) ) 0 (k + 1 ) ((@app Z) (dp_flat) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 64 )
  **  (IntArray.full stones n stones_l )
  **  (IntArray.undef_full ( &( "prefix" ) ) 9 )
|--
  EX (dp_flat_2: (@list Z)) ,
  “ (0 <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= (n * n )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ (((@Zlength Z) (stones_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) stones_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) stones_l ) ”
  &&  (IntArray.full stones n stones_l )
  **  (IntArray.undef_full ( &( "prefix" ) ) 9 )
  **  (IntArray.seg ( &( "dp" ) ) 0 (k + 1 ) dp_flat_2 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 64 )
.

Definition mergingStones_entail_wit_3 :=
(
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (dp_flat: (@list Z)) (k: Z)  (PreH1 : (k >= (n * n ))) (PreH2 : (0 <= k)) (PreH3 : (k <= (n * n ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 8)) (PreH6 : (((@Zlength Z) (stones_l)) = n)) (PreH7 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH8 : ((@Forall Z) (Z.ge (1000)) stones_l )),
  (((( &( "prefix" ) ) + (0 * sizeof(INT)))) # Int  |-> 0)
  **  (IntArray.undef_seg ( &( "prefix" ) ) 1 9 )
  **  (IntArray.full stones n stones_l )
  **  (IntArray.seg ( &( "dp" ) ) 0 k dp_flat )
  **  (IntArray.undef_seg ( &( "dp" ) ) k 64 )
|--
  EX (prefix_l: (@list Z))  (dp_init: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ ((@Forall Z) (Z.le (1)) stones_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) stones_l ) ”
  &&  “ ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_init)) ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (StonePrefixProgress stones_l prefix_l 0 ) ”
  &&  (IntArray.full stones n stones_l )
  **  (IntArray.seg ( &( "prefix" ) ) 0 (0 + 1 ) prefix_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (0 + 1 ) (n + 1 ) )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_init )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
) \/
(
forall (stones_l: (@list Z)) (n: Z) (dp_flat: (@list Z)) (k: Z)  (PreH1 : (0 <= INT_MAX)) (PreH2 : (0 >= INT_MIN)) (PreH3 : (k >= (n * n ))) (PreH4 : (0 <= k)) (PreH5 : (k <= (n * n ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 8)) (PreH8 : (((@Zlength Z) (stones_l)) = n)) (PreH9 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH10 : ((@Forall Z) (Z.ge (1000)) stones_l )),
  (((( &( "prefix" ) ) + (0 * sizeof(INT)))) # Int  |-> 0)
  **  (IntArray.undef_seg ( &( "prefix" ) ) 1 9 )
  **  (IntArray.seg ( &( "dp" ) ) 0 k dp_flat )
|--
  EX (prefix_l: (@list Z))  (dp_init: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ ((@Forall Z) (Z.le (1)) stones_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) stones_l ) ”
  &&  “ ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_init)) ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (StonePrefixProgress stones_l prefix_l 0 ) ”
  &&  (IntArray.seg ( &( "prefix" ) ) 0 (0 + 1 ) prefix_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (0 + 1 ) (n + 1 ) )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_init )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
).

Definition mergingStones_entail_wit_4 :=
(
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_init: (@list (@list Z))) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_init)) )) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (StonePrefixProgress stones_l prefix_l i )),
  (IntArray.seg ( &( "prefix" ) ) 0 ((i + 1 ) + 1 ) ((@app Z) (prefix_l) (((@cons Z) (((Znth (i - 0 ) prefix_l 0) + (Znth i stones_l 0) )) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "prefix" ) ) ((i + 1 ) + 1 ) (n + 1 ) )
  **  (IntArray.full stones n stones_l )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_init )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  EX (prefix_l_2: (@list Z))  (dp_init_2: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ ((@Forall Z) (Z.le (1)) stones_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) stones_l ) ”
  &&  “ ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_init_2)) ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (StonePrefixProgress stones_l prefix_l_2 (i + 1 ) ) ”
  &&  (IntArray.full stones n stones_l )
  **  (IntArray.seg ( &( "prefix" ) ) 0 ((i + 1 ) + 1 ) prefix_l_2 )
  **  (IntArray.undef_seg ( &( "prefix" ) ) ((i + 1 ) + 1 ) (n + 1 ) )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_init_2 )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
) \/
(
forall (stones_l: (@list Z)) (n: Z) (prefix_l: (@list Z)) (dp_init: (@list (@list Z))) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_init)) )) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (StonePrefixProgress stones_l prefix_l i )),
  TT && emp 
|--
  “ (StonePrefixProgress stones_l ((@app Z) (prefix_l) (((@cons Z) (((Znth (i - 0 ) prefix_l 0) + (Znth i stones_l 0) )) ((@nil Z))))) (i + 1 ) ) ”
  &&  emp
).

Definition mergingStones_entail_wit_4_split_goal_1 :=
forall (stones_l: (@list Z)) (n: Z) (prefix_l: (@list Z)) (dp_init: (@list (@list Z))) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_init)) )) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (StonePrefixProgress stones_l prefix_l i )),
  (StonePrefixProgress stones_l ((@app Z) (prefix_l) (((@cons Z) (((Znth (i - 0 ) prefix_l 0) + (Znth i stones_l 0) )) ((@nil Z))))) (i + 1 ) )
.

Definition mergingStones_entail_wit_5 :=
(
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_init: (@list (@list Z))) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_init)) )) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (StonePrefixProgress stones_l prefix_l i )),
  (IntArray.full stones n stones_l )
  **  (IntArray.seg ( &( "prefix" ) ) 0 (i + 1 ) prefix_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (i + 1 ) (n + 1 ) )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_init )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  EX (prefix_l_2: (@list Z))  (dp_l: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ ((@Forall Z) (Z.le (1)) stones_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) stones_l ) ”
  &&  “ ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) ) ”
  &&  “ (StonePrefixDone stones_l prefix_l_2 n ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (StoneZeroRows dp_l 0 ) ”
  &&  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l_2 )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
) \/
(
forall (stones_l: (@list Z)) (n: Z) (prefix_l: (@list Z)) (dp_init: (@list (@list Z))) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_init)) )) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (StonePrefixProgress stones_l prefix_l i )),
  TT && emp 
|--
  “ (StoneZeroRows dp_init 0 ) ”
  &&  “ (StonePrefixDone stones_l prefix_l n ) ”
  &&  emp
).

Definition mergingStones_entail_wit_5_split_goal_1 :=
forall (stones_l: (@list Z)) (n: Z) (prefix_l: (@list Z)) (dp_init: (@list (@list Z))) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_init)) )) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (StonePrefixProgress stones_l prefix_l i )),
  (StoneZeroRows dp_init 0 )
.

Definition mergingStones_entail_wit_5_split_goal_2 :=
forall (stones_l: (@list Z)) (n: Z) (prefix_l: (@list Z)) (dp_init: (@list (@list Z))) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_init)) )) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (StonePrefixProgress stones_l prefix_l i )),
  (StonePrefixDone stones_l prefix_l n )
.

Definition mergingStones_entail_wit_6 :=
(
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (row: Z)  (PreH1 : (row < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (0 <= row)) (PreH9 : (row <= n)) (PreH10 : (StoneZeroRows dp_l row )),
  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  EX (prefix_l_2: (@list Z))  (dp_l_2: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ ((@Forall Z) (Z.le (1)) stones_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) stones_l ) ”
  &&  “ ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l_2)) ) ”
  &&  “ (StonePrefixDone stones_l prefix_l_2 n ) ”
  &&  “ (0 <= row) ”
  &&  “ (row < n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (StoneZeroProgress dp_l_2 row 0 ) ”
  &&  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l_2 )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_l_2 )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
) \/
(
forall (stones_l: (@list Z)) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (row: Z)  (PreH1 : (row < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (0 <= row)) (PreH9 : (row <= n)) (PreH10 : (StoneZeroRows dp_l row )),
  TT && emp 
|--
  “ (StoneZeroProgress dp_l row 0 ) ”
  &&  emp
).

Definition mergingStones_entail_wit_6_split_goal_1 :=
forall (stones_l: (@list Z)) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (row: Z)  (PreH1 : (row < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (0 <= row)) (PreH9 : (row <= n)) (PreH10 : (StoneZeroRows dp_l row )),
  (StoneZeroProgress dp_l row 0 )
.

Definition mergingStones_entail_wit_7 :=
(
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (row: Z) (col: Z)  `(Inhabited (@list Z)) (PreH1 : (col < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (0 <= row)) (PreH9 : (row < n)) (PreH10 : (0 <= col)) (PreH11 : (col <= n)) (PreH12 : (StoneZeroProgress dp_l row col )),
  (((( &( "dp" ) ) + (((row * n ) + col ) * sizeof(INT)))) # Int  |-> 0)
  **  (IntArray.missing_i (( &( "dp" ) ) + ((row * n ) * sizeof(INT))) col 0 n (Znth row dp_l inhabitant) )
  **  (IntArray2.missing_i ( &( "dp" ) ) row 0 n n dp_l )
  **  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  EX (prefix_l_2: (@list Z))  (dp_l_2: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ ((@Forall Z) (Z.le (1)) stones_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) stones_l ) ”
  &&  “ ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l_2)) ) ”
  &&  “ (StonePrefixDone stones_l prefix_l_2 n ) ”
  &&  “ (0 <= row) ”
  &&  “ (row < n) ”
  &&  “ (0 <= (col + 1 )) ”
  &&  “ ((col + 1 ) <= n) ”
  &&  “ (StoneZeroProgress dp_l_2 row (col + 1 ) ) ”
  &&  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l_2 )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_l_2 )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
) \/
(
forall (stones_l: (@list Z)) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (row: Z) (col: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= INT_MAX)) (PreH2 : (0 >= INT_MIN)) (PreH3 : (col < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 8)) (PreH6 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH7 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH8 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH9 : (StonePrefixDone stones_l prefix_l n )) (PreH10 : (0 <= row)) (PreH11 : (row < n)) (PreH12 : (0 <= col)) (PreH13 : (col <= n)) (PreH14 : (StoneZeroProgress dp_l row col )),
  (((( &( "dp" ) ) + (((row * n ) + col ) * sizeof(INT)))) # Int  |-> 0)
  **  (IntArray.missing_i (( &( "dp" ) ) + ((row * n ) * sizeof(INT))) col 0 n (Znth row dp_l inhabitant) )
  **  (IntArray2.missing_i ( &( "dp" ) ) row 0 n n dp_l )
|--
  EX (dp_l_2: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ ((@Forall Z) (Z.le (1)) stones_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) stones_l ) ”
  &&  “ ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l_2)) ) ”
  &&  “ (StonePrefixDone stones_l prefix_l n ) ”
  &&  “ (0 <= row) ”
  &&  “ (row < n) ”
  &&  “ (0 <= (col + 1 )) ”
  &&  “ ((col + 1 ) <= n) ”
  &&  “ (StoneZeroProgress dp_l_2 row (col + 1 ) ) ”
  &&  (IntArray2.full ( &( "dp" ) ) n n dp_l_2 )
).

Definition mergingStones_entail_wit_8 :=
(
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (row: Z) (col: Z)  (PreH1 : (col >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (0 <= row)) (PreH9 : (row < n)) (PreH10 : (0 <= col)) (PreH11 : (col <= n)) (PreH12 : (StoneZeroProgress dp_l row col )),
  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  EX (prefix_l_2: (@list Z))  (dp_l_2: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ ((@Forall Z) (Z.le (1)) stones_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) stones_l ) ”
  &&  “ ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l_2)) ) ”
  &&  “ (StonePrefixDone stones_l prefix_l_2 n ) ”
  &&  “ (0 <= (row + 1 )) ”
  &&  “ ((row + 1 ) <= n) ”
  &&  “ (StoneZeroRows dp_l_2 (row + 1 ) ) ”
  &&  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l_2 )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_l_2 )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
) \/
(
forall (stones_l: (@list Z)) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (row: Z) (col: Z)  (PreH1 : (col >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (0 <= row)) (PreH9 : (row < n)) (PreH10 : (0 <= col)) (PreH11 : (col <= n)) (PreH12 : (StoneZeroProgress dp_l row col )),
  TT && emp 
|--
  “ (StoneZeroRows dp_l (row + 1 ) ) ”
  &&  emp
).

Definition mergingStones_entail_wit_8_split_goal_1 :=
forall (stones_l: (@list Z)) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (row: Z) (col: Z)  (PreH1 : (col >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (0 <= row)) (PreH9 : (row < n)) (PreH10 : (0 <= col)) (PreH11 : (col <= n)) (PreH12 : (StoneZeroProgress dp_l row col )),
  (StoneZeroRows dp_l (row + 1 ) )
.

Definition mergingStones_entail_wit_9 :=
(
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (row: Z)  (PreH1 : (row >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (0 <= row)) (PreH9 : (row <= n)) (PreH10 : (StoneZeroRows dp_l row )),
  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  EX (prefix_l_2: (@list Z))  (dp_l_2: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ ((@Forall Z) (Z.le (1)) stones_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) stones_l ) ”
  &&  “ ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l_2)) ) ”
  &&  “ (StonePrefixDone stones_l prefix_l_2 n ) ”
  &&  “ (2 <= 2) ”
  &&  “ (2 <= (n + 1 )) ”
  &&  “ (StoneLenDone stones_l dp_l_2 n 2 ) ”
  &&  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l_2 )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_l_2 )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
) \/
(
forall (stones_l: (@list Z)) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (row: Z)  (PreH1 : (row >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (0 <= row)) (PreH9 : (row <= n)) (PreH10 : (StoneZeroRows dp_l row )),
  TT && emp 
|--
  “ (StoneLenDone stones_l dp_l n 2 ) ”
  &&  emp
).

Definition mergingStones_entail_wit_9_split_goal_1 :=
forall (stones_l: (@list Z)) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (row: Z)  (PreH1 : (row >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (0 <= row)) (PreH9 : (row <= n)) (PreH10 : (StoneZeroRows dp_l row )),
  (StoneLenDone stones_l dp_l n 2 )
.

Definition mergingStones_entail_wit_10 :=
(
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z)  (PreH1 : (len <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (2 <= len)) (PreH9 : (len <= (n + 1 ))) (PreH10 : (StoneLenDone stones_l dp_l n len )),
  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  EX (prefix_l_2: (@list Z))  (dp_l_2: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ ((@Forall Z) (Z.le (1)) stones_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) stones_l ) ”
  &&  “ ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l_2)) ) ”
  &&  “ (StonePrefixDone stones_l prefix_l_2 n ) ”
  &&  “ (2 <= len) ”
  &&  “ (len <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= ((n - len ) + 1 )) ”
  &&  “ (StoneLeftProgress stones_l dp_l_2 n len 0 ) ”
  &&  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l_2 )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_l_2 )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
) \/
(
forall (stones_l: (@list Z)) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z)  (PreH1 : (len <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (2 <= len)) (PreH9 : (len <= (n + 1 ))) (PreH10 : (StoneLenDone stones_l dp_l n len )),
  TT && emp 
|--
  “ (StoneLeftProgress stones_l dp_l n len 0 ) ”
  &&  emp
).

Definition mergingStones_entail_wit_10_split_goal_1 :=
forall (stones_l: (@list Z)) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z)  (PreH1 : (len <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (2 <= len)) (PreH9 : (len <= (n + 1 ))) (PreH10 : (StoneLenDone stones_l dp_l n len )),
  (StoneLeftProgress stones_l dp_l n len 0 )
.

Definition mergingStones_entail_wit_11 :=
(
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z) (left: Z)  (PreH1 : ((left + len ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 <= left)) (PreH11 : (left <= ((n - len ) + 1 ))) (PreH12 : (StoneLeftProgress stones_l dp_l n len left )),
  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray.full stones n stones_l )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  EX (prefix_l_2: (@list Z))  (dp_l_2: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ ((@Forall Z) (Z.le (1)) stones_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) stones_l ) ”
  &&  “ ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l_2)) ) ”
  &&  “ (StonePrefixDone stones_l prefix_l_2 n ) ”
  &&  “ (2 <= len) ”
  &&  “ (len <= n) ”
  &&  “ (0 <= left) ”
  &&  “ ((left + len ) <= n) ”
  &&  “ (((left + len ) - 1 ) = ((left + len ) - 1 )) ”
  &&  “ (left <= left) ”
  &&  “ (left <= ((left + len ) - 1 )) ”
  &&  “ (((Znth (((left + len ) - 1 ) + 1 ) prefix_l 0) - (Znth left prefix_l 0) ) = (sum (((@sublist Z) (left) ((((left + len ) - 1 ) + 1 )) (stones_l))))) ”
  &&  “ (2 <= ((Znth (((left + len ) - 1 ) + 1 ) prefix_l 0) - (Znth left prefix_l 0) )) ”
  &&  “ (((Znth (((left + len ) - 1 ) + 1 ) prefix_l 0) - (Znth left prefix_l 0) ) <= 8000) ”
  &&  “ (0 <= 1000000) ”
  &&  “ (1000000 <= 1000000) ”
  &&  “ (StoneSplitProgress stones_l dp_l_2 n len left left 1000000 ) ”
  &&  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l_2 )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_l_2 )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
) \/
(
forall (stones_l: (@list Z)) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z) (left: Z)  (PreH1 : ((left + len ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 <= left)) (PreH11 : (left <= ((n - len ) + 1 ))) (PreH12 : (StoneLeftProgress stones_l dp_l n len left )),
  TT && emp 
|--
  “ (StoneSplitProgress stones_l dp_l n len left left 1000000 ) ”
  &&  “ (((Znth (((left + len ) - 1 ) + 1 ) prefix_l 0) - (Znth left prefix_l 0) ) <= 8000) ”
  &&  “ (2 <= ((Znth (((left + len ) - 1 ) + 1 ) prefix_l 0) - (Znth left prefix_l 0) )) ”
  &&  “ (((Znth (((left + len ) - 1 ) + 1 ) prefix_l 0) - (Znth left prefix_l 0) ) = (sum (((@sublist Z) (left) ((((left + len ) - 1 ) + 1 )) (stones_l))))) ”
  &&  emp
).

Definition mergingStones_entail_wit_11_split_goal_1 :=
forall (stones_l: (@list Z)) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z) (left: Z)  (PreH1 : ((left + len ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 <= left)) (PreH11 : (left <= ((n - len ) + 1 ))) (PreH12 : (StoneLeftProgress stones_l dp_l n len left )),
  (StoneSplitProgress stones_l dp_l n len left left 1000000 )
.

Definition mergingStones_entail_wit_11_split_goal_2 :=
forall (stones_l: (@list Z)) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z) (left: Z)  (PreH1 : ((left + len ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 <= left)) (PreH11 : (left <= ((n - len ) + 1 ))) (PreH12 : (StoneLeftProgress stones_l dp_l n len left )),
  (((Znth (((left + len ) - 1 ) + 1 ) prefix_l 0) - (Znth left prefix_l 0) ) <= 8000)
.

Definition mergingStones_entail_wit_11_split_goal_3 :=
forall (stones_l: (@list Z)) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z) (left: Z)  (PreH1 : ((left + len ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 <= left)) (PreH11 : (left <= ((n - len ) + 1 ))) (PreH12 : (StoneLeftProgress stones_l dp_l n len left )),
  (2 <= ((Znth (((left + len ) - 1 ) + 1 ) prefix_l 0) - (Znth left prefix_l 0) ))
.

Definition mergingStones_entail_wit_11_split_goal_4 :=
forall (stones_l: (@list Z)) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z) (left: Z)  (PreH1 : ((left + len ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 <= left)) (PreH11 : (left <= ((n - len ) + 1 ))) (PreH12 : (StoneLeftProgress stones_l dp_l n len left )),
  (((Znth (((left + len ) - 1 ) + 1 ) prefix_l 0) - (Znth left prefix_l 0) ) = (sum (((@sublist Z) (left) ((((left + len ) - 1 ) + 1 )) (stones_l)))))
.

Definition mergingStones_entail_wit_12 :=
(
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z) (left: Z) (right: Z) (split: Z) (interval_sum: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (split < right)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 <= left)) (PreH11 : ((left + len ) <= n)) (PreH12 : (right = ((left + len ) - 1 ))) (PreH13 : (left <= split)) (PreH14 : (split <= right)) (PreH15 : (interval_sum = (sum (((@sublist Z) (left) ((right + 1 )) (stones_l)))))) (PreH16 : (2 <= interval_sum)) (PreH17 : (interval_sum <= 8000)) (PreH18 : (0 <= best)) (PreH19 : (best <= 1000000)) (PreH20 : (StoneSplitProgress stones_l dp_l n len left split best )),
  (((( &( "dp" ) ) + (((left * n ) + split ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (split) ((Znth left dp_l inhabitant)) (0)))
  **  (IntArray.missing_i (( &( "dp" ) ) + ((left * n ) * sizeof(INT))) split 0 n (Znth left dp_l inhabitant) )
  **  (IntArray2.missing_i ( &( "dp" ) ) left 0 n n dp_l )
  **  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  EX (prefix_l_2: (@list Z))  (dp_l_2: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ ((@Forall Z) (Z.le (1)) stones_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) stones_l ) ”
  &&  “ ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l_2)) ) ”
  &&  “ (StonePrefixDone stones_l prefix_l_2 n ) ”
  &&  “ (2 <= len) ”
  &&  “ (len <= n) ”
  &&  “ (0 <= left) ”
  &&  “ ((left + len ) <= n) ”
  &&  “ (right = ((left + len ) - 1 )) ”
  &&  “ (left <= split) ”
  &&  “ (split <= right) ”
  &&  “ (interval_sum = (sum (((@sublist Z) (left) ((right + 1 )) (stones_l))))) ”
  &&  “ (2 <= interval_sum) ”
  &&  “ (interval_sum <= 8000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 1000000) ”
  &&  “ (StoneSplitProgress stones_l dp_l_2 n len left split best ) ”
  &&  “ (split < right) ”
  &&  “ (((@Znth Z) (split) ((Znth left dp_l inhabitant)) (0)) = (Znth split (Znth left dp_l_2 inhabitant) 0)) ”
  &&  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l_2 )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_l_2 )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
) \/
(
forall (stones_l: (@list Z)) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z) (left: Z) (right: Z) (split: Z) (interval_sum: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (split) ((Znth left dp_l inhabitant)) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) (split) ((Znth left dp_l inhabitant)) (0)) >= INT_MIN)) (PreH3 : (split < right)) (PreH4 : (1 <= n)) (PreH5 : (n <= 8)) (PreH6 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH7 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH8 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH9 : (StonePrefixDone stones_l prefix_l n )) (PreH10 : (2 <= len)) (PreH11 : (len <= n)) (PreH12 : (0 <= left)) (PreH13 : ((left + len ) <= n)) (PreH14 : (right = ((left + len ) - 1 ))) (PreH15 : (left <= split)) (PreH16 : (split <= right)) (PreH17 : (interval_sum = (sum (((@sublist Z) (left) ((right + 1 )) (stones_l)))))) (PreH18 : (2 <= interval_sum)) (PreH19 : (interval_sum <= 8000)) (PreH20 : (0 <= best)) (PreH21 : (best <= 1000000)) (PreH22 : (StoneSplitProgress stones_l dp_l n len left split best )),
  (((( &( "dp" ) ) + (((left * n ) + split ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (split) ((Znth left dp_l inhabitant)) (0)))
  **  (IntArray.missing_i (( &( "dp" ) ) + ((left * n ) * sizeof(INT))) split 0 n (Znth left dp_l inhabitant) )
  **  (IntArray2.missing_i ( &( "dp" ) ) left 0 n n dp_l )
|--
  EX (dp_l_2: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ ((@Forall Z) (Z.le (1)) stones_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) stones_l ) ”
  &&  “ ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l_2)) ) ”
  &&  “ (StonePrefixDone stones_l prefix_l n ) ”
  &&  “ (2 <= len) ”
  &&  “ (len <= n) ”
  &&  “ (0 <= left) ”
  &&  “ ((left + len ) <= n) ”
  &&  “ (right = ((left + len ) - 1 )) ”
  &&  “ (left <= split) ”
  &&  “ (split <= right) ”
  &&  “ (interval_sum = (sum (((@sublist Z) (left) ((right + 1 )) (stones_l))))) ”
  &&  “ (2 <= interval_sum) ”
  &&  “ (interval_sum <= 8000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 1000000) ”
  &&  “ (StoneSplitProgress stones_l dp_l_2 n len left split best ) ”
  &&  “ (split < right) ”
  &&  “ (((@Znth Z) (split) ((Znth left dp_l inhabitant)) (0)) = (Znth split (Znth left dp_l_2 inhabitant) 0)) ”
  &&  (IntArray2.full ( &( "dp" ) ) n n dp_l_2 )
).

Definition mergingStones_entail_wit_13_1 :=
(
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z) (left: Z) (right: Z) (split: Z) (interval_sum: Z) (best: Z) (left_value: Z)  `(Inhabited (@list Z)) (PreH1 : (((left_value + ((@Znth Z) (right) ((Znth (split + 1 ) dp_l inhabitant)) (0)) ) + interval_sum ) < best)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 <= left)) (PreH11 : ((left + len ) <= n)) (PreH12 : (right = ((left + len ) - 1 ))) (PreH13 : (left <= split)) (PreH14 : (split <= right)) (PreH15 : (interval_sum = (sum (((@sublist Z) (left) ((right + 1 )) (stones_l)))))) (PreH16 : (2 <= interval_sum)) (PreH17 : (interval_sum <= 8000)) (PreH18 : (0 <= best)) (PreH19 : (best <= 1000000)) (PreH20 : (StoneSplitProgress stones_l dp_l n len left split best )) (PreH21 : (split < right)) (PreH22 : (left_value = (Znth split (Znth left dp_l inhabitant) 0))),
  (((( &( "dp" ) ) + ((((split + 1 ) * n ) + right ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (right) ((Znth (split + 1 ) dp_l inhabitant)) (0)))
  **  (IntArray.missing_i (( &( "dp" ) ) + (((split + 1 ) * n ) * sizeof(INT))) right 0 n (Znth (split + 1 ) dp_l inhabitant) )
  **  (IntArray2.missing_i ( &( "dp" ) ) (split + 1 ) 0 n n dp_l )
  **  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  EX (prefix_l_2: (@list Z))  (dp_l_2: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ ((@Forall Z) (Z.le (1)) stones_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) stones_l ) ”
  &&  “ ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l_2)) ) ”
  &&  “ (StonePrefixDone stones_l prefix_l_2 n ) ”
  &&  “ (2 <= len) ”
  &&  “ (len <= n) ”
  &&  “ (0 <= left) ”
  &&  “ ((left + len ) <= n) ”
  &&  “ (right = ((left + len ) - 1 )) ”
  &&  “ (left <= (split + 1 )) ”
  &&  “ ((split + 1 ) <= right) ”
  &&  “ (interval_sum = (sum (((@sublist Z) (left) ((right + 1 )) (stones_l))))) ”
  &&  “ (2 <= interval_sum) ”
  &&  “ (interval_sum <= 8000) ”
  &&  “ (0 <= ((left_value + ((@Znth Z) (right) ((Znth (split + 1 ) dp_l inhabitant)) (0)) ) + interval_sum )) ”
  &&  “ (((left_value + ((@Znth Z) (right) ((Znth (split + 1 ) dp_l inhabitant)) (0)) ) + interval_sum ) <= 1000000) ”
  &&  “ (StoneSplitProgress stones_l dp_l_2 n len left (split + 1 ) ((left_value + ((@Znth Z) (right) ((Znth (split + 1 ) dp_l inhabitant)) (0)) ) + interval_sum ) ) ”
  &&  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l_2 )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_l_2 )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
) \/
(
forall (stones_l: (@list Z)) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z) (left: Z) (right: Z) (split: Z) (interval_sum: Z) (best: Z) (left_value: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (right) ((Znth (split + 1 ) dp_l inhabitant)) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) (right) ((Znth (split + 1 ) dp_l inhabitant)) (0)) >= INT_MIN)) (PreH3 : (((left_value + ((@Znth Z) (right) ((Znth (split + 1 ) dp_l inhabitant)) (0)) ) + interval_sum ) < best)) (PreH4 : (1 <= n)) (PreH5 : (n <= 8)) (PreH6 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH7 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH8 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH9 : (StonePrefixDone stones_l prefix_l n )) (PreH10 : (2 <= len)) (PreH11 : (len <= n)) (PreH12 : (0 <= left)) (PreH13 : ((left + len ) <= n)) (PreH14 : (right = ((left + len ) - 1 ))) (PreH15 : (left <= split)) (PreH16 : (split <= right)) (PreH17 : (interval_sum = (sum (((@sublist Z) (left) ((right + 1 )) (stones_l)))))) (PreH18 : (2 <= interval_sum)) (PreH19 : (interval_sum <= 8000)) (PreH20 : (0 <= best)) (PreH21 : (best <= 1000000)) (PreH22 : (StoneSplitProgress stones_l dp_l n len left split best )) (PreH23 : (split < right)) (PreH24 : (left_value = (Znth split (Znth left dp_l inhabitant) 0))),
  (((( &( "dp" ) ) + ((((split + 1 ) * n ) + right ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (right) ((Znth (split + 1 ) dp_l inhabitant)) (0)))
  **  (IntArray.missing_i (( &( "dp" ) ) + (((split + 1 ) * n ) * sizeof(INT))) right 0 n (Znth (split + 1 ) dp_l inhabitant) )
  **  (IntArray2.missing_i ( &( "dp" ) ) (split + 1 ) 0 n n dp_l )
|--
  EX (dp_l_2: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ ((@Forall Z) (Z.le (1)) stones_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) stones_l ) ”
  &&  “ ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l_2)) ) ”
  &&  “ (StonePrefixDone stones_l prefix_l n ) ”
  &&  “ (2 <= len) ”
  &&  “ (len <= n) ”
  &&  “ (0 <= left) ”
  &&  “ ((left + len ) <= n) ”
  &&  “ (right = ((left + len ) - 1 )) ”
  &&  “ (left <= (split + 1 )) ”
  &&  “ ((split + 1 ) <= right) ”
  &&  “ (interval_sum = (sum (((@sublist Z) (left) ((right + 1 )) (stones_l))))) ”
  &&  “ (2 <= interval_sum) ”
  &&  “ (interval_sum <= 8000) ”
  &&  “ (0 <= ((left_value + ((@Znth Z) (right) ((Znth (split + 1 ) dp_l inhabitant)) (0)) ) + interval_sum )) ”
  &&  “ (((left_value + ((@Znth Z) (right) ((Znth (split + 1 ) dp_l inhabitant)) (0)) ) + interval_sum ) <= 1000000) ”
  &&  “ (StoneSplitProgress stones_l dp_l_2 n len left (split + 1 ) ((left_value + ((@Znth Z) (right) ((Znth (split + 1 ) dp_l inhabitant)) (0)) ) + interval_sum ) ) ”
  &&  (IntArray2.full ( &( "dp" ) ) n n dp_l_2 )
).

Definition mergingStones_entail_wit_13_2 :=
(
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z) (left: Z) (right: Z) (split: Z) (interval_sum: Z) (best: Z) (left_value: Z)  `(Inhabited (@list Z)) (PreH1 : (((left_value + ((@Znth Z) (right) ((Znth (split + 1 ) dp_l inhabitant)) (0)) ) + interval_sum ) >= best)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 <= left)) (PreH11 : ((left + len ) <= n)) (PreH12 : (right = ((left + len ) - 1 ))) (PreH13 : (left <= split)) (PreH14 : (split <= right)) (PreH15 : (interval_sum = (sum (((@sublist Z) (left) ((right + 1 )) (stones_l)))))) (PreH16 : (2 <= interval_sum)) (PreH17 : (interval_sum <= 8000)) (PreH18 : (0 <= best)) (PreH19 : (best <= 1000000)) (PreH20 : (StoneSplitProgress stones_l dp_l n len left split best )) (PreH21 : (split < right)) (PreH22 : (left_value = (Znth split (Znth left dp_l inhabitant) 0))),
  (((( &( "dp" ) ) + ((((split + 1 ) * n ) + right ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (right) ((Znth (split + 1 ) dp_l inhabitant)) (0)))
  **  (IntArray.missing_i (( &( "dp" ) ) + (((split + 1 ) * n ) * sizeof(INT))) right 0 n (Znth (split + 1 ) dp_l inhabitant) )
  **  (IntArray2.missing_i ( &( "dp" ) ) (split + 1 ) 0 n n dp_l )
  **  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  EX (prefix_l_2: (@list Z))  (dp_l_2: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ ((@Forall Z) (Z.le (1)) stones_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) stones_l ) ”
  &&  “ ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l_2)) ) ”
  &&  “ (StonePrefixDone stones_l prefix_l_2 n ) ”
  &&  “ (2 <= len) ”
  &&  “ (len <= n) ”
  &&  “ (0 <= left) ”
  &&  “ ((left + len ) <= n) ”
  &&  “ (right = ((left + len ) - 1 )) ”
  &&  “ (left <= (split + 1 )) ”
  &&  “ ((split + 1 ) <= right) ”
  &&  “ (interval_sum = (sum (((@sublist Z) (left) ((right + 1 )) (stones_l))))) ”
  &&  “ (2 <= interval_sum) ”
  &&  “ (interval_sum <= 8000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 1000000) ”
  &&  “ (StoneSplitProgress stones_l dp_l_2 n len left (split + 1 ) best ) ”
  &&  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l_2 )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_l_2 )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
) \/
(
forall (stones_l: (@list Z)) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z) (left: Z) (right: Z) (split: Z) (interval_sum: Z) (best: Z) (left_value: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (right) ((Znth (split + 1 ) dp_l inhabitant)) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) (right) ((Znth (split + 1 ) dp_l inhabitant)) (0)) >= INT_MIN)) (PreH3 : (((left_value + ((@Znth Z) (right) ((Znth (split + 1 ) dp_l inhabitant)) (0)) ) + interval_sum ) >= best)) (PreH4 : (1 <= n)) (PreH5 : (n <= 8)) (PreH6 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH7 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH8 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH9 : (StonePrefixDone stones_l prefix_l n )) (PreH10 : (2 <= len)) (PreH11 : (len <= n)) (PreH12 : (0 <= left)) (PreH13 : ((left + len ) <= n)) (PreH14 : (right = ((left + len ) - 1 ))) (PreH15 : (left <= split)) (PreH16 : (split <= right)) (PreH17 : (interval_sum = (sum (((@sublist Z) (left) ((right + 1 )) (stones_l)))))) (PreH18 : (2 <= interval_sum)) (PreH19 : (interval_sum <= 8000)) (PreH20 : (0 <= best)) (PreH21 : (best <= 1000000)) (PreH22 : (StoneSplitProgress stones_l dp_l n len left split best )) (PreH23 : (split < right)) (PreH24 : (left_value = (Znth split (Znth left dp_l inhabitant) 0))),
  (((( &( "dp" ) ) + ((((split + 1 ) * n ) + right ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (right) ((Znth (split + 1 ) dp_l inhabitant)) (0)))
  **  (IntArray.missing_i (( &( "dp" ) ) + (((split + 1 ) * n ) * sizeof(INT))) right 0 n (Znth (split + 1 ) dp_l inhabitant) )
  **  (IntArray2.missing_i ( &( "dp" ) ) (split + 1 ) 0 n n dp_l )
|--
  EX (dp_l_2: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ ((@Forall Z) (Z.le (1)) stones_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) stones_l ) ”
  &&  “ ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l_2)) ) ”
  &&  “ (StonePrefixDone stones_l prefix_l n ) ”
  &&  “ (2 <= len) ”
  &&  “ (len <= n) ”
  &&  “ (0 <= left) ”
  &&  “ ((left + len ) <= n) ”
  &&  “ (right = ((left + len ) - 1 )) ”
  &&  “ (left <= (split + 1 )) ”
  &&  “ ((split + 1 ) <= right) ”
  &&  “ (interval_sum = (sum (((@sublist Z) (left) ((right + 1 )) (stones_l))))) ”
  &&  “ (2 <= interval_sum) ”
  &&  “ (interval_sum <= 8000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 1000000) ”
  &&  “ (StoneSplitProgress stones_l dp_l_2 n len left (split + 1 ) best ) ”
  &&  (IntArray2.full ( &( "dp" ) ) n n dp_l_2 )
).

Definition mergingStones_entail_wit_14 :=
(
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z) (left: Z) (right: Z) (split: Z) (interval_sum: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (split >= right)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 <= left)) (PreH11 : ((left + len ) <= n)) (PreH12 : (right = ((left + len ) - 1 ))) (PreH13 : (left <= split)) (PreH14 : (split <= right)) (PreH15 : (interval_sum = (sum (((@sublist Z) (left) ((right + 1 )) (stones_l)))))) (PreH16 : (2 <= interval_sum)) (PreH17 : (interval_sum <= 8000)) (PreH18 : (0 <= best)) (PreH19 : (best <= 1000000)) (PreH20 : (StoneSplitProgress stones_l dp_l n len left split best )),
  (((( &( "dp" ) ) + (((left * n ) + right ) * sizeof(INT)))) # Int  |-> best)
  **  (IntArray.missing_i (( &( "dp" ) ) + ((left * n ) * sizeof(INT))) right 0 n (Znth left dp_l inhabitant) )
  **  (IntArray2.missing_i ( &( "dp" ) ) left 0 n n dp_l )
  **  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  EX (prefix_l_2: (@list Z))  (dp_l_2: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ ((@Forall Z) (Z.le (1)) stones_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) stones_l ) ”
  &&  “ ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l_2)) ) ”
  &&  “ (StonePrefixDone stones_l prefix_l_2 n ) ”
  &&  “ (2 <= len) ”
  &&  “ (len <= n) ”
  &&  “ (0 <= (left + 1 )) ”
  &&  “ ((left + 1 ) <= ((n - len ) + 1 )) ”
  &&  “ (StoneLeftProgress stones_l dp_l_2 n len (left + 1 ) ) ”
  &&  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l_2 )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_l_2 )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
) \/
(
forall (stones_l: (@list Z)) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z) (left: Z) (right: Z) (split: Z) (interval_sum: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (best <= INT_MAX)) (PreH2 : (best >= INT_MIN)) (PreH3 : (split >= right)) (PreH4 : (1 <= n)) (PreH5 : (n <= 8)) (PreH6 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH7 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH8 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH9 : (StonePrefixDone stones_l prefix_l n )) (PreH10 : (2 <= len)) (PreH11 : (len <= n)) (PreH12 : (0 <= left)) (PreH13 : ((left + len ) <= n)) (PreH14 : (right = ((left + len ) - 1 ))) (PreH15 : (left <= split)) (PreH16 : (split <= right)) (PreH17 : (interval_sum = (sum (((@sublist Z) (left) ((right + 1 )) (stones_l)))))) (PreH18 : (2 <= interval_sum)) (PreH19 : (interval_sum <= 8000)) (PreH20 : (0 <= best)) (PreH21 : (best <= 1000000)) (PreH22 : (StoneSplitProgress stones_l dp_l n len left split best )),
  (((( &( "dp" ) ) + (((left * n ) + right ) * sizeof(INT)))) # Int  |-> best)
  **  (IntArray.missing_i (( &( "dp" ) ) + ((left * n ) * sizeof(INT))) right 0 n (Znth left dp_l inhabitant) )
  **  (IntArray2.missing_i ( &( "dp" ) ) left 0 n n dp_l )
|--
  EX (dp_l_2: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ ((@Forall Z) (Z.le (1)) stones_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) stones_l ) ”
  &&  “ ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l_2)) ) ”
  &&  “ (StonePrefixDone stones_l prefix_l n ) ”
  &&  “ (2 <= len) ”
  &&  “ (len <= n) ”
  &&  “ (0 <= (left + 1 )) ”
  &&  “ ((left + 1 ) <= ((n - len ) + 1 )) ”
  &&  “ (StoneLeftProgress stones_l dp_l_2 n len (left + 1 ) ) ”
  &&  (IntArray2.full ( &( "dp" ) ) n n dp_l_2 )
).

Definition mergingStones_entail_wit_15 :=
(
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z) (left: Z)  (PreH1 : ((left + len ) > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 <= left)) (PreH11 : (left <= ((n - len ) + 1 ))) (PreH12 : (StoneLeftProgress stones_l dp_l n len left )),
  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  EX (prefix_l_2: (@list Z))  (dp_l_2: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ ((@Forall Z) (Z.le (1)) stones_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) stones_l ) ”
  &&  “ ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l_2)) ) ”
  &&  “ (StonePrefixDone stones_l prefix_l_2 n ) ”
  &&  “ (2 <= (len + 1 )) ”
  &&  “ ((len + 1 ) <= (n + 1 )) ”
  &&  “ (StoneLenDone stones_l dp_l_2 n (len + 1 ) ) ”
  &&  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l_2 )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_l_2 )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
) \/
(
forall (stones_l: (@list Z)) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z) (left: Z)  (PreH1 : ((left + len ) > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 <= left)) (PreH11 : (left <= ((n - len ) + 1 ))) (PreH12 : (StoneLeftProgress stones_l dp_l n len left )),
  TT && emp 
|--
  “ (StoneLenDone stones_l dp_l n (len + 1 ) ) ”
  &&  emp
).

Definition mergingStones_entail_wit_15_split_goal_1 :=
forall (stones_l: (@list Z)) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z) (left: Z)  (PreH1 : ((left + len ) > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 <= left)) (PreH11 : (left <= ((n - len ) + 1 ))) (PreH12 : (StoneLeftProgress stones_l dp_l n len left )),
  (StoneLenDone stones_l dp_l n (len + 1 ) )
.

Definition mergingStones_entail_wit_16 :=
(
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z)  `(Inhabited (@list Z)) (PreH1 : (len > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (2 <= len)) (PreH9 : (len <= (n + 1 ))) (PreH10 : (StoneLenDone stones_l dp_l n len )),
  (((( &( "dp" ) ) + (((0 * n ) + (n - 1 ) ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((n - 1 )) ((Znth 0 dp_l inhabitant)) (0)))
  **  (IntArray.missing_i (( &( "dp" ) ) + ((0 * n ) * sizeof(INT))) (n - 1 ) 0 n (Znth 0 dp_l inhabitant) )
  **  (IntArray2.missing_i ( &( "dp" ) ) 0 0 n n dp_l )
  **  ((( &( "width" ) )) # Int  |-> n)
  **  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ (StoneMinimumCost stones_l ((@Znth Z) ((n - 1 )) ((Znth 0 dp_l inhabitant)) (0)) ) ”
  &&  (IntArray.full stones n stones_l )
  **  (IntArray.undef_full ( &( "prefix" ) ) 9 )
  **  (IntArray.undef_full ( &( "dp" ) ) 64 )
  **  ((( &( "width" ) )) # Int  |->_)
) \/
(
forall (stones_l: (@list Z)) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) ((n - 1 )) ((Znth 0 dp_l inhabitant)) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) ((n - 1 )) ((Znth 0 dp_l inhabitant)) (0)) >= INT_MIN)) (PreH3 : (len > n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 8)) (PreH6 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH7 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH8 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH9 : (StonePrefixDone stones_l prefix_l n )) (PreH10 : (2 <= len)) (PreH11 : (len <= (n + 1 ))) (PreH12 : (StoneLenDone stones_l dp_l n len )),
  (((( &( "dp" ) ) + (((0 * n ) + (n - 1 ) ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((n - 1 )) ((Znth 0 dp_l inhabitant)) (0)))
  **  (IntArray.missing_i (( &( "dp" ) ) + ((0 * n ) * sizeof(INT))) (n - 1 ) 0 n (Znth 0 dp_l inhabitant) )
  **  (IntArray2.missing_i ( &( "dp" ) ) 0 0 n n dp_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ (StoneMinimumCost stones_l ((@Znth Z) ((n - 1 )) ((Znth 0 dp_l inhabitant)) (0)) ) ”
  &&  (IntArray.undef_full ( &( "prefix" ) ) 9 )
  **  (IntArray.undef_full ( &( "dp" ) ) 64 )
).

Definition mergingStones_entail_wit_16_split_goal_1 :=
forall (stones_l: (@list Z)) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) ((n - 1 )) ((Znth 0 dp_l inhabitant)) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) ((n - 1 )) ((Znth 0 dp_l inhabitant)) (0)) >= INT_MIN)) (PreH3 : (len > n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 8)) (PreH6 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH7 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH8 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH9 : (StonePrefixDone stones_l prefix_l n )) (PreH10 : (2 <= len)) (PreH11 : (len <= (n + 1 ))) (PreH12 : (StoneLenDone stones_l dp_l n len )),
  (((( &( "dp" ) ) + (((0 * n ) + (n - 1 ) ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((n - 1 )) ((Znth 0 dp_l inhabitant)) (0)))
  **  (IntArray.missing_i (( &( "dp" ) ) + ((0 * n ) * sizeof(INT))) (n - 1 ) 0 n (Znth 0 dp_l inhabitant) )
  **  (IntArray2.missing_i ( &( "dp" ) ) 0 0 n n dp_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ (StoneMinimumCost stones_l ((@Znth Z) ((n - 1 )) ((Znth 0 dp_l inhabitant)) (0)) ) ”
.

Definition mergingStones_entail_wit_16_split_goal_spatial :=
forall (stones_l: (@list Z)) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) ((n - 1 )) ((Znth 0 dp_l inhabitant)) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) ((n - 1 )) ((Znth 0 dp_l inhabitant)) (0)) >= INT_MIN)) (PreH3 : (len > n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 8)) (PreH6 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH7 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH8 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH9 : (StonePrefixDone stones_l prefix_l n )) (PreH10 : (2 <= len)) (PreH11 : (len <= (n + 1 ))) (PreH12 : (StoneLenDone stones_l dp_l n len )),
  (((( &( "dp" ) ) + (((0 * n ) + (n - 1 ) ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((n - 1 )) ((Znth 0 dp_l inhabitant)) (0)))
  **  (IntArray.missing_i (( &( "dp" ) ) + ((0 * n ) * sizeof(INT))) (n - 1 ) 0 n (Znth 0 dp_l inhabitant) )
  **  (IntArray2.missing_i ( &( "dp" ) ) 0 0 n n dp_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  (IntArray.undef_full ( &( "prefix" ) ) 9 )
  **  (IntArray.undef_full ( &( "dp" ) ) 64 )
.

Definition mergingStones_return_wit_1 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (result: Z)  (PreH1 : (StoneMinimumCost stones_l result )),
  (IntArray.full stones n stones_l )
|--
  “ (StoneMinimumCost stones_l result ) ”
  &&  (IntArray.full stones n stones_l )
.

Definition mergingStones_partial_solve_wit_1 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (dp_flat: (@list Z)) (k: Z)  (PreH1 : (k < (n * n ))) (PreH2 : (0 <= k)) (PreH3 : (k <= (n * n ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 8)) (PreH6 : (((@Zlength Z) (stones_l)) = n)) (PreH7 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH8 : ((@Forall Z) (Z.ge (1000)) stones_l )),
  (IntArray.full stones n stones_l )
  **  (IntArray.undef_full ( &( "prefix" ) ) 9 )
  **  (IntArray.seg ( &( "dp" ) ) 0 k dp_flat )
  **  (IntArray.undef_seg ( &( "dp" ) ) k 64 )
|--
  “ (k < (n * n )) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= (n * n )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ (((@Zlength Z) (stones_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) stones_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) stones_l ) ”
  &&  (((( &( "dp" ) ) + (k * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 64 )
  **  (IntArray.full stones n stones_l )
  **  (IntArray.undef_full ( &( "prefix" ) ) 9 )
  **  (IntArray.seg ( &( "dp" ) ) 0 k dp_flat )
.

Definition mergingStones_partial_solve_wit_2 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (dp_flat: (@list Z)) (k: Z)  (PreH1 : (k >= (n * n ))) (PreH2 : (0 <= k)) (PreH3 : (k <= (n * n ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 8)) (PreH6 : (((@Zlength Z) (stones_l)) = n)) (PreH7 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH8 : ((@Forall Z) (Z.ge (1000)) stones_l )),
  (IntArray.full stones n stones_l )
  **  (IntArray.undef_full ( &( "prefix" ) ) 9 )
  **  (IntArray.seg ( &( "dp" ) ) 0 k dp_flat )
  **  (IntArray.undef_seg ( &( "dp" ) ) k 64 )
|--
  “ (k >= (n * n )) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= (n * n )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ (((@Zlength Z) (stones_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) stones_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) stones_l ) ”
  &&  (((( &( "prefix" ) ) + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ( &( "prefix" ) ) 1 9 )
  **  (IntArray.full stones n stones_l )
  **  (IntArray.seg ( &( "dp" ) ) 0 k dp_flat )
  **  (IntArray.undef_seg ( &( "dp" ) ) k 64 )
.

Definition mergingStones_partial_solve_wit_3 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_init: (@list (@list Z))) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_init)) )) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (StonePrefixProgress stones_l prefix_l i )),
  (IntArray.full stones n stones_l )
  **  (IntArray.seg ( &( "prefix" ) ) 0 (i + 1 ) prefix_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (i + 1 ) (n + 1 ) )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_init )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ ((@Forall Z) (Z.le (1)) stones_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) stones_l ) ”
  &&  “ ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_init)) ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (StonePrefixProgress stones_l prefix_l i ) ”
  &&  (((( &( "prefix" ) ) + (i * sizeof(INT)))) # Int  |-> (Znth (i - 0 ) prefix_l 0))
  **  (IntArray.missing_i ( &( "prefix" ) ) i 0 (i + 1 ) prefix_l )
  **  (IntArray.full stones n stones_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (i + 1 ) (n + 1 ) )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_init )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
.

Definition mergingStones_partial_solve_wit_4 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_init: (@list (@list Z))) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_init)) )) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (StonePrefixProgress stones_l prefix_l i )),
  (IntArray.seg ( &( "prefix" ) ) 0 (i + 1 ) prefix_l )
  **  (IntArray.full stones n stones_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (i + 1 ) (n + 1 ) )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_init )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ ((@Forall Z) (Z.le (1)) stones_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) stones_l ) ”
  &&  “ ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_init)) ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (StonePrefixProgress stones_l prefix_l i ) ”
  &&  (((stones + (i * sizeof(INT)))) # Int  |-> (Znth i stones_l 0))
  **  (IntArray.missing_i stones i 0 n stones_l )
  **  (IntArray.seg ( &( "prefix" ) ) 0 (i + 1 ) prefix_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (i + 1 ) (n + 1 ) )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_init )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
.

Definition mergingStones_partial_solve_wit_5 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_init: (@list (@list Z))) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_init)) )) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (StonePrefixProgress stones_l prefix_l i )),
  (IntArray.full stones n stones_l )
  **  (IntArray.seg ( &( "prefix" ) ) 0 (i + 1 ) prefix_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (i + 1 ) (n + 1 ) )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_init )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ ((@Forall Z) (Z.le (1)) stones_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) stones_l ) ”
  &&  “ ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_init)) ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (StonePrefixProgress stones_l prefix_l i ) ”
  &&  (((( &( "prefix" ) ) + ((i + 1 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ( &( "prefix" ) ) ((i + 1 ) + 1 ) (n + 1 ) )
  **  (IntArray.full stones n stones_l )
  **  (IntArray.seg ( &( "prefix" ) ) 0 (i + 1 ) prefix_l )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_init )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
.

Definition mergingStones_partial_solve_wit_6 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (row: Z) (col: Z)  `(Inhabited (@list Z)) (PreH1 : (col < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (0 <= row)) (PreH9 : (row < n)) (PreH10 : (0 <= col)) (PreH11 : (col <= n)) (PreH12 : (StoneZeroProgress dp_l row col )),
  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ (col < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ ((@Forall Z) (Z.le (1)) stones_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) stones_l ) ”
  &&  “ ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) ) ”
  &&  “ (StonePrefixDone stones_l prefix_l n ) ”
  &&  “ (0 <= row) ”
  &&  “ (row < n) ”
  &&  “ (0 <= col) ”
  &&  “ (col <= n) ”
  &&  “ (StoneZeroProgress dp_l row col ) ”
  &&  (((( &( "dp" ) ) + (((row * n ) + col ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i (( &( "dp" ) ) + ((row * n ) * sizeof(INT))) col 0 n (Znth row dp_l inhabitant) )
  **  (IntArray2.missing_i ( &( "dp" ) ) row 0 n n dp_l )
  **  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
.

Definition mergingStones_partial_solve_wit_7 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z) (left: Z)  (PreH1 : ((left + len ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 <= left)) (PreH11 : (left <= ((n - len ) + 1 ))) (PreH12 : (StoneLeftProgress stones_l dp_l n len left )),
  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ ((left + len ) <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ ((@Forall Z) (Z.le (1)) stones_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) stones_l ) ”
  &&  “ ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) ) ”
  &&  “ (StonePrefixDone stones_l prefix_l n ) ”
  &&  “ (2 <= len) ”
  &&  “ (len <= n) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= ((n - len ) + 1 )) ”
  &&  “ (StoneLeftProgress stones_l dp_l n len left ) ”
  &&  (((( &( "prefix" ) ) + ((((left + len ) - 1 ) + 1 ) * sizeof(INT)))) # Int  |-> (Znth (((left + len ) - 1 ) + 1 ) prefix_l 0))
  **  (IntArray.missing_i ( &( "prefix" ) ) (((left + len ) - 1 ) + 1 ) 0 (n + 1 ) prefix_l )
  **  (IntArray.full stones n stones_l )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
.

Definition mergingStones_partial_solve_wit_8 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z) (left: Z)  (PreH1 : ((left + len ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 <= left)) (PreH11 : (left <= ((n - len ) + 1 ))) (PreH12 : (StoneLeftProgress stones_l dp_l n len left )),
  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray.full stones n stones_l )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ ((left + len ) <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ ((@Forall Z) (Z.le (1)) stones_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) stones_l ) ”
  &&  “ ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) ) ”
  &&  “ (StonePrefixDone stones_l prefix_l n ) ”
  &&  “ (2 <= len) ”
  &&  “ (len <= n) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= ((n - len ) + 1 )) ”
  &&  “ (StoneLeftProgress stones_l dp_l n len left ) ”
  &&  (((( &( "prefix" ) ) + (left * sizeof(INT)))) # Int  |-> (Znth left prefix_l 0))
  **  (IntArray.missing_i ( &( "prefix" ) ) left 0 (n + 1 ) prefix_l )
  **  (IntArray.full stones n stones_l )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
.

Definition mergingStones_partial_solve_wit_9 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z) (left: Z) (right: Z) (split: Z) (interval_sum: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (split < right)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 <= left)) (PreH11 : ((left + len ) <= n)) (PreH12 : (right = ((left + len ) - 1 ))) (PreH13 : (left <= split)) (PreH14 : (split <= right)) (PreH15 : (interval_sum = (sum (((@sublist Z) (left) ((right + 1 )) (stones_l)))))) (PreH16 : (2 <= interval_sum)) (PreH17 : (interval_sum <= 8000)) (PreH18 : (0 <= best)) (PreH19 : (best <= 1000000)) (PreH20 : (StoneSplitProgress stones_l dp_l n len left split best )),
  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ (split < right) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ ((@Forall Z) (Z.le (1)) stones_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) stones_l ) ”
  &&  “ ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) ) ”
  &&  “ (StonePrefixDone stones_l prefix_l n ) ”
  &&  “ (2 <= len) ”
  &&  “ (len <= n) ”
  &&  “ (0 <= left) ”
  &&  “ ((left + len ) <= n) ”
  &&  “ (right = ((left + len ) - 1 )) ”
  &&  “ (left <= split) ”
  &&  “ (split <= right) ”
  &&  “ (interval_sum = (sum (((@sublist Z) (left) ((right + 1 )) (stones_l))))) ”
  &&  “ (2 <= interval_sum) ”
  &&  “ (interval_sum <= 8000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 1000000) ”
  &&  “ (StoneSplitProgress stones_l dp_l n len left split best ) ”
  &&  (((( &( "dp" ) ) + (((left * n ) + split ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (split) ((Znth left dp_l inhabitant)) (0)))
  **  (IntArray.missing_i (( &( "dp" ) ) + ((left * n ) * sizeof(INT))) split 0 n (Znth left dp_l inhabitant) )
  **  (IntArray2.missing_i ( &( "dp" ) ) left 0 n n dp_l )
  **  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
.

Definition mergingStones_partial_solve_wit_10 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z) (left: Z) (right: Z) (split: Z) (interval_sum: Z) (best: Z) (left_value: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 8)) (PreH3 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH4 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH5 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH6 : (StonePrefixDone stones_l prefix_l n )) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= left)) (PreH10 : ((left + len ) <= n)) (PreH11 : (right = ((left + len ) - 1 ))) (PreH12 : (left <= split)) (PreH13 : (split <= right)) (PreH14 : (interval_sum = (sum (((@sublist Z) (left) ((right + 1 )) (stones_l)))))) (PreH15 : (2 <= interval_sum)) (PreH16 : (interval_sum <= 8000)) (PreH17 : (0 <= best)) (PreH18 : (best <= 1000000)) (PreH19 : (StoneSplitProgress stones_l dp_l n len left split best )) (PreH20 : (split < right)) (PreH21 : (left_value = (Znth split (Znth left dp_l inhabitant) 0))),
  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ ((@Forall Z) (Z.le (1)) stones_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) stones_l ) ”
  &&  “ ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) ) ”
  &&  “ (StonePrefixDone stones_l prefix_l n ) ”
  &&  “ (2 <= len) ”
  &&  “ (len <= n) ”
  &&  “ (0 <= left) ”
  &&  “ ((left + len ) <= n) ”
  &&  “ (right = ((left + len ) - 1 )) ”
  &&  “ (left <= split) ”
  &&  “ (split <= right) ”
  &&  “ (interval_sum = (sum (((@sublist Z) (left) ((right + 1 )) (stones_l))))) ”
  &&  “ (2 <= interval_sum) ”
  &&  “ (interval_sum <= 8000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 1000000) ”
  &&  “ (StoneSplitProgress stones_l dp_l n len left split best ) ”
  &&  “ (split < right) ”
  &&  “ (left_value = (Znth split (Znth left dp_l inhabitant) 0)) ”
  &&  (((( &( "dp" ) ) + ((((split + 1 ) * n ) + right ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (right) ((Znth (split + 1 ) dp_l inhabitant)) (0)))
  **  (IntArray.missing_i (( &( "dp" ) ) + (((split + 1 ) * n ) * sizeof(INT))) right 0 n (Znth (split + 1 ) dp_l inhabitant) )
  **  (IntArray2.missing_i ( &( "dp" ) ) (split + 1 ) 0 n n dp_l )
  **  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
.

Definition mergingStones_partial_solve_wit_11 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z) (left: Z) (right: Z) (split: Z) (interval_sum: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (split >= right)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 <= left)) (PreH11 : ((left + len ) <= n)) (PreH12 : (right = ((left + len ) - 1 ))) (PreH13 : (left <= split)) (PreH14 : (split <= right)) (PreH15 : (interval_sum = (sum (((@sublist Z) (left) ((right + 1 )) (stones_l)))))) (PreH16 : (2 <= interval_sum)) (PreH17 : (interval_sum <= 8000)) (PreH18 : (0 <= best)) (PreH19 : (best <= 1000000)) (PreH20 : (StoneSplitProgress stones_l dp_l n len left split best )),
  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ (split >= right) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ ((@Forall Z) (Z.le (1)) stones_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) stones_l ) ”
  &&  “ ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) ) ”
  &&  “ (StonePrefixDone stones_l prefix_l n ) ”
  &&  “ (2 <= len) ”
  &&  “ (len <= n) ”
  &&  “ (0 <= left) ”
  &&  “ ((left + len ) <= n) ”
  &&  “ (right = ((left + len ) - 1 )) ”
  &&  “ (left <= split) ”
  &&  “ (split <= right) ”
  &&  “ (interval_sum = (sum (((@sublist Z) (left) ((right + 1 )) (stones_l))))) ”
  &&  “ (2 <= interval_sum) ”
  &&  “ (interval_sum <= 8000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 1000000) ”
  &&  “ (StoneSplitProgress stones_l dp_l n len left split best ) ”
  &&  (((( &( "dp" ) ) + (((left * n ) + right ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i (( &( "dp" ) ) + ((left * n ) * sizeof(INT))) right 0 n (Znth left dp_l inhabitant) )
  **  (IntArray2.missing_i ( &( "dp" ) ) left 0 n n dp_l )
  **  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
.

Definition mergingStones_partial_solve_wit_12 :=
forall (stones_l: (@list Z)) (stones: Z) (n: Z) (prefix_l: (@list Z)) (dp_l: (@list (@list Z))) (len: Z)  `(Inhabited (@list Z)) (PreH1 : (len > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Z) (Z.le (1)) stones_l )) (PreH5 : ((@Forall Z) (Z.ge (1000)) stones_l )) (PreH6 : ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) )) (PreH7 : (StonePrefixDone stones_l prefix_l n )) (PreH8 : (2 <= len)) (PreH9 : (len <= (n + 1 ))) (PreH10 : (StoneLenDone stones_l dp_l n len )),
  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray2.full ( &( "dp" ) ) n n dp_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
|--
  “ (len > n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ ((@Forall Z) (Z.le (1)) stones_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) stones_l ) ”
  &&  “ ((@Forall Z) ((@eq Z) (n)) ((@map (@list Z) Z) ((@Zlength Z)) (dp_l)) ) ”
  &&  “ (StonePrefixDone stones_l prefix_l n ) ”
  &&  “ (2 <= len) ”
  &&  “ (len <= (n + 1 )) ”
  &&  “ (StoneLenDone stones_l dp_l n len ) ”
  &&  (((( &( "dp" ) ) + (((0 * n ) + (n - 1 ) ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((n - 1 )) ((Znth 0 dp_l inhabitant)) (0)))
  **  (IntArray.missing_i (( &( "dp" ) ) + ((0 * n ) * sizeof(INT))) (n - 1 ) 0 n (Znth 0 dp_l inhabitant) )
  **  (IntArray2.missing_i ( &( "dp" ) ) 0 0 n n dp_l )
  **  (IntArray.full stones n stones_l )
  **  (IntArray.full ( &( "prefix" ) ) (n + 1 ) prefix_l )
  **  (IntArray.undef_seg ( &( "prefix" ) ) (n + 1 ) 9 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (n * n ) 64 )
.

Module Type VC_Correct.

Include array2_Strategy_Correct.

Axiom proof_of_mergingStones_safety_wit_1 : mergingStones_safety_wit_1.
Axiom proof_of_mergingStones_safety_wit_2 : mergingStones_safety_wit_2.
Axiom proof_of_mergingStones_safety_wit_3 : mergingStones_safety_wit_3.
Axiom proof_of_mergingStones_safety_wit_4 : mergingStones_safety_wit_4.
Axiom proof_of_mergingStones_safety_wit_5 : mergingStones_safety_wit_5.
Axiom proof_of_mergingStones_safety_wit_6 : mergingStones_safety_wit_6.
Axiom proof_of_mergingStones_safety_wit_7 : mergingStones_safety_wit_7.
Axiom proof_of_mergingStones_safety_wit_8 : mergingStones_safety_wit_8.
Axiom proof_of_mergingStones_safety_wit_9 : mergingStones_safety_wit_9.
Axiom proof_of_mergingStones_safety_wit_10 : mergingStones_safety_wit_10.
Axiom proof_of_mergingStones_safety_wit_11 : mergingStones_safety_wit_11.
Axiom proof_of_mergingStones_safety_wit_12 : mergingStones_safety_wit_12.
Axiom proof_of_mergingStones_safety_wit_13 : mergingStones_safety_wit_13.
Axiom proof_of_mergingStones_safety_wit_14 : mergingStones_safety_wit_14.
Axiom proof_of_mergingStones_safety_wit_15 : mergingStones_safety_wit_15.
Axiom proof_of_mergingStones_safety_wit_16 : mergingStones_safety_wit_16.
Axiom proof_of_mergingStones_safety_wit_17 : mergingStones_safety_wit_17.
Axiom proof_of_mergingStones_safety_wit_18 : mergingStones_safety_wit_18.
Axiom proof_of_mergingStones_safety_wit_19 : mergingStones_safety_wit_19.
Axiom proof_of_mergingStones_safety_wit_20 : mergingStones_safety_wit_20.
Axiom proof_of_mergingStones_safety_wit_21 : mergingStones_safety_wit_21.
Axiom proof_of_mergingStones_safety_wit_22 : mergingStones_safety_wit_22.
Axiom proof_of_mergingStones_safety_wit_23 : mergingStones_safety_wit_23.
Axiom proof_of_mergingStones_safety_wit_24 : mergingStones_safety_wit_24.
Axiom proof_of_mergingStones_safety_wit_25 : mergingStones_safety_wit_25.
Axiom proof_of_mergingStones_safety_wit_26 : mergingStones_safety_wit_26.
Axiom proof_of_mergingStones_safety_wit_27 : mergingStones_safety_wit_27.
Axiom proof_of_mergingStones_safety_wit_28 : mergingStones_safety_wit_28.
Axiom proof_of_mergingStones_safety_wit_29 : mergingStones_safety_wit_29.
Axiom proof_of_mergingStones_safety_wit_30 : mergingStones_safety_wit_30.
Axiom proof_of_mergingStones_safety_wit_31 : mergingStones_safety_wit_31.
Axiom proof_of_mergingStones_safety_wit_32 : mergingStones_safety_wit_32.
Axiom proof_of_mergingStones_safety_wit_33 : mergingStones_safety_wit_33.
Axiom proof_of_mergingStones_safety_wit_34 : mergingStones_safety_wit_34.
Axiom proof_of_mergingStones_safety_wit_35 : mergingStones_safety_wit_35.
Axiom proof_of_mergingStones_safety_wit_36 : mergingStones_safety_wit_36.
Axiom proof_of_mergingStones_safety_wit_37 : mergingStones_safety_wit_37.
Axiom proof_of_mergingStones_safety_wit_38 : mergingStones_safety_wit_38.
Axiom proof_of_mergingStones_safety_wit_39 : mergingStones_safety_wit_39.
Axiom proof_of_mergingStones_safety_wit_40 : mergingStones_safety_wit_40.
Axiom proof_of_mergingStones_safety_wit_41 : mergingStones_safety_wit_41.
Axiom proof_of_mergingStones_safety_wit_42 : mergingStones_safety_wit_42.
Axiom proof_of_mergingStones_safety_wit_43 : mergingStones_safety_wit_43.
Axiom proof_of_mergingStones_safety_wit_44 : mergingStones_safety_wit_44.
Axiom proof_of_mergingStones_safety_wit_45 : mergingStones_safety_wit_45.
Axiom proof_of_mergingStones_safety_wit_46 : mergingStones_safety_wit_46.
Axiom proof_of_mergingStones_safety_wit_47 : mergingStones_safety_wit_47.
Axiom proof_of_mergingStones_safety_wit_48 : mergingStones_safety_wit_48.
Axiom proof_of_mergingStones_safety_wit_49 : mergingStones_safety_wit_49.
Axiom proof_of_mergingStones_safety_wit_50 : mergingStones_safety_wit_50.
Axiom proof_of_mergingStones_safety_wit_51 : mergingStones_safety_wit_51.
Axiom proof_of_mergingStones_safety_wit_52 : mergingStones_safety_wit_52.
Axiom proof_of_mergingStones_safety_wit_53 : mergingStones_safety_wit_53.
Axiom proof_of_mergingStones_safety_wit_54 : mergingStones_safety_wit_54.
Axiom proof_of_mergingStones_safety_wit_55 : mergingStones_safety_wit_55.
Axiom proof_of_mergingStones_entail_wit_1 : mergingStones_entail_wit_1.
Axiom proof_of_mergingStones_entail_wit_2 : mergingStones_entail_wit_2.
Axiom proof_of_mergingStones_entail_wit_3 : mergingStones_entail_wit_3.
Axiom proof_of_mergingStones_entail_wit_4 : mergingStones_entail_wit_4.
Axiom proof_of_mergingStones_entail_wit_5 : mergingStones_entail_wit_5.
Axiom proof_of_mergingStones_entail_wit_6 : mergingStones_entail_wit_6.
Axiom proof_of_mergingStones_entail_wit_7 : mergingStones_entail_wit_7.
Axiom proof_of_mergingStones_entail_wit_8 : mergingStones_entail_wit_8.
Axiom proof_of_mergingStones_entail_wit_9 : mergingStones_entail_wit_9.
Axiom proof_of_mergingStones_entail_wit_10 : mergingStones_entail_wit_10.
Axiom proof_of_mergingStones_entail_wit_11 : mergingStones_entail_wit_11.
Axiom proof_of_mergingStones_entail_wit_12 : mergingStones_entail_wit_12.
Axiom proof_of_mergingStones_entail_wit_13_1 : mergingStones_entail_wit_13_1.
Axiom proof_of_mergingStones_entail_wit_13_2 : mergingStones_entail_wit_13_2.
Axiom proof_of_mergingStones_entail_wit_14 : mergingStones_entail_wit_14.
Axiom proof_of_mergingStones_entail_wit_15 : mergingStones_entail_wit_15.
Axiom proof_of_mergingStones_entail_wit_16 : mergingStones_entail_wit_16.
Axiom proof_of_mergingStones_return_wit_1 : mergingStones_return_wit_1.
Axiom proof_of_mergingStones_partial_solve_wit_1 : mergingStones_partial_solve_wit_1.
Axiom proof_of_mergingStones_partial_solve_wit_2 : mergingStones_partial_solve_wit_2.
Axiom proof_of_mergingStones_partial_solve_wit_3 : mergingStones_partial_solve_wit_3.
Axiom proof_of_mergingStones_partial_solve_wit_4 : mergingStones_partial_solve_wit_4.
Axiom proof_of_mergingStones_partial_solve_wit_5 : mergingStones_partial_solve_wit_5.
Axiom proof_of_mergingStones_partial_solve_wit_6 : mergingStones_partial_solve_wit_6.
Axiom proof_of_mergingStones_partial_solve_wit_7 : mergingStones_partial_solve_wit_7.
Axiom proof_of_mergingStones_partial_solve_wit_8 : mergingStones_partial_solve_wit_8.
Axiom proof_of_mergingStones_partial_solve_wit_9 : mergingStones_partial_solve_wit_9.
Axiom proof_of_mergingStones_partial_solve_wit_10 : mergingStones_partial_solve_wit_10.
Axiom proof_of_mergingStones_partial_solve_wit_11 : mergingStones_partial_solve_wit_11.
Axiom proof_of_mergingStones_partial_solve_wit_12 : mergingStones_partial_solve_wit_12.

End VC_Correct.
