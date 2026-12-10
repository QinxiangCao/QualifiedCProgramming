From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_lib.
Local Open Scope sac.

Module Specs.
Module coinChange.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (coins_l: (@list Z)),
HoareFun ([ * i32; i32; i32], i32)%ctype
  (fun '((_ as coins), ((_ as coinsSize), (_ as amount))) =>
  (“ (0 <= coinsSize) ”
  &&  “ (coinsSize <= 100000) ”
  &&  “ (0 <= amount) ”
  &&  “ (amount <= 100000) ”
  &&  “ ((@Forall Z) (Z.le (1)) coins_l ) ”
  &&  “ ((@Forall Z) (Z.ge (INT_MAX)) coins_l ) ”
  &&  (IntArray.full coins coinsSize coins_l )))
  (fun '((_ as coins), ((_ as coinsSize), (_ as amount))) retval =>
  (“ (MaxReachableAmount coins_l amount retval ) ”
  &&  (IntArray.full coins coinsSize coins_l )))
  F.
End coinChange.
End Specs.

Module FnPtrSpec.
Module coinChange.
Definition default : Assertion :=
  func_ptr_spec ( &( "coinChange" ) ) Specs.coinChange.default.
End coinChange.
End FnPtrSpec.

(*----- Function coinChange -----*)

Definition coinChange_safety_wit_1 :=
forall (coins_l: (@list Z)) (coins: Z) (coinsSize: Z) (amount: Z)  (PreH1 : (0 <= coinsSize)) (PreH2 : (coinsSize <= 100000)) (PreH3 : (0 <= amount)) (PreH4 : (amount <= 100000)) (PreH5 : ((@Forall Z) (Z.le (1)) coins_l )) (PreH6 : ((@Forall Z) (Z.ge (INT_MAX)) coins_l )),
  (IntArray.undef_full ( &( "dp" ) ) 100001 )
  **  ((( &( "coins" ) )) # Ptr  |-> coins)
  **  ((( &( "coinsSize" ) )) # Int  |-> coinsSize)
  **  ((( &( "amount" ) )) # Int  |-> amount)
  **  (IntArray.full coins coinsSize coins_l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition coinChange_safety_wit_2 :=
forall (coins_l: (@list Z)) (coins: Z) (coinsSize: Z) (amount: Z)  (PreH1 : (0 <= coinsSize)) (PreH2 : (coinsSize <= 100000)) (PreH3 : (0 <= amount)) (PreH4 : (amount <= 100000)) (PreH5 : ((@Forall Z) (Z.le (1)) coins_l )) (PreH6 : ((@Forall Z) (Z.ge (INT_MAX)) coins_l )),
  (IntArray.undef_full ( &( "dp" ) ) 100001 )
  **  ((( &( "coins" ) )) # Ptr  |-> coins)
  **  ((( &( "coinsSize" ) )) # Int  |-> coinsSize)
  **  ((( &( "amount" ) )) # Int  |-> amount)
  **  (IntArray.full coins coinsSize coins_l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition coinChange_safety_wit_3 :=
forall (coins_l: (@list Z)) (coins: Z) (coinsSize: Z) (amount: Z)  (PreH1 : (0 <= coinsSize)) (PreH2 : (coinsSize <= 100000)) (PreH3 : (0 <= amount)) (PreH4 : (amount <= 100000)) (PreH5 : ((@Forall Z) (Z.le (1)) coins_l )) (PreH6 : ((@Forall Z) (Z.ge (INT_MAX)) coins_l )),
  ((( &( "j" ) )) # Int  |->_)
  **  (((( &( "dp" ) ) + (0 * sizeof(INT)))) # Int  |-> 1)
  **  (IntArray.undef_seg ( &( "dp" ) ) 1 100001 )
  **  ((( &( "coins" ) )) # Ptr  |-> coins)
  **  ((( &( "coinsSize" ) )) # Int  |-> coinsSize)
  **  ((( &( "amount" ) )) # Int  |-> amount)
  **  (IntArray.full coins coinsSize coins_l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition coinChange_safety_wit_4 :=
forall (coins_l: (@list Z)) (coins: Z) (coinsSize: Z) (amount: Z) (dp_l: (@list Z)) (j: Z)  (PreH1 : (j <= amount)) (PreH2 : (0 <= coinsSize)) (PreH3 : (coinsSize <= 100000)) (PreH4 : (amount <= 100000)) (PreH5 : (1 <= j)) (PreH6 : (j <= (amount + 1 ))) (PreH7 : ((@Forall Z) (Z.le (1)) coins_l )) (PreH8 : (DpPrefixZeroed dp_l j )),
  ((( &( "coins" ) )) # Ptr  |-> coins)
  **  ((( &( "coinsSize" ) )) # Int  |-> coinsSize)
  **  ((( &( "amount" ) )) # Int  |-> amount)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full coins coinsSize coins_l )
  **  (IntArray.seg ( &( "dp" ) ) 0 j dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) j (amount + 1 ) )
  **  (IntArray.undef_seg ( &( "dp" ) ) (amount + 1 ) 100001 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition coinChange_safety_wit_5 :=
forall (coins_l: (@list Z)) (coins: Z) (coinsSize: Z) (amount: Z) (dp_l: (@list Z)) (j: Z)  (PreH1 : (j <= amount)) (PreH2 : (0 <= coinsSize)) (PreH3 : (coinsSize <= 100000)) (PreH4 : (amount <= 100000)) (PreH5 : (1 <= j)) (PreH6 : (j <= (amount + 1 ))) (PreH7 : ((@Forall Z) (Z.le (1)) coins_l )) (PreH8 : (DpPrefixZeroed dp_l j )),
  (IntArray.seg ( &( "dp" ) ) 0 (j + 1 ) ((@app Z) (dp_l) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "dp" ) ) (j + 1 ) (amount + 1 ) )
  **  ((( &( "coins" ) )) # Ptr  |-> coins)
  **  ((( &( "coinsSize" ) )) # Int  |-> coinsSize)
  **  ((( &( "amount" ) )) # Int  |-> amount)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full coins coinsSize coins_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (amount + 1 ) 100001 )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition coinChange_safety_wit_6 :=
forall (coins_l: (@list Z)) (coins: Z) (coinsSize: Z) (amount: Z) (dp_l: (@list Z)) (j: Z)  (PreH1 : (j <= amount)) (PreH2 : (0 <= coinsSize)) (PreH3 : (coinsSize <= 100000)) (PreH4 : (amount <= 100000)) (PreH5 : (1 <= j)) (PreH6 : (j <= (amount + 1 ))) (PreH7 : ((@Forall Z) (Z.le (1)) coins_l )) (PreH8 : (DpPrefixZeroed dp_l j )),
  (IntArray.seg ( &( "dp" ) ) 0 (j + 1 ) ((@app Z) (dp_l) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "dp" ) ) (j + 1 ) (amount + 1 ) )
  **  ((( &( "coins" ) )) # Ptr  |-> coins)
  **  ((( &( "coinsSize" ) )) # Int  |-> coinsSize)
  **  ((( &( "amount" ) )) # Int  |-> amount)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full coins coinsSize coins_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (amount + 1 ) 100001 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition coinChange_safety_wit_7 :=
forall (coins_l: (@list Z)) (coins: Z) (coinsSize: Z) (amount: Z) (dp_l: (@list Z)) (j: Z)  (PreH1 : (j > amount)) (PreH2 : (0 <= coinsSize)) (PreH3 : (coinsSize <= 100000)) (PreH4 : (amount <= 100000)) (PreH5 : (1 <= j)) (PreH6 : (j <= (amount + 1 ))) (PreH7 : ((@Forall Z) (Z.le (1)) coins_l )) (PreH8 : (DpPrefixZeroed dp_l j )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "coins" ) )) # Ptr  |-> coins)
  **  ((( &( "coinsSize" ) )) # Int  |-> coinsSize)
  **  ((( &( "amount" ) )) # Int  |-> amount)
  **  (IntArray.full coins coinsSize coins_l )
  **  (IntArray.seg ( &( "dp" ) ) 0 j dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) j (amount + 1 ) )
  **  (IntArray.undef_seg ( &( "dp" ) ) (amount + 1 ) 100001 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition coinChange_safety_wit_8 :=
forall (coins_l: (@list Z)) (coins: Z) (coinsSize: Z) (amount: Z) (dp_l: (@list Z)) (i: Z) (coin: Z) (j: Z)  (PreH1 : (j <= amount)) (PreH2 : (coinsSize <= 100000)) (PreH3 : (amount <= 100000)) (PreH4 : (0 <= i)) (PreH5 : (i < coinsSize)) (PreH6 : ((@Forall Z) (Z.le (1)) coins_l )) (PreH7 : (coin = (Znth i coins_l 0))) (PreH8 : (1 <= coin)) (PreH9 : (coin <= amount)) (PreH10 : (coin <= j)) (PreH11 : (j <= (amount + 1 ))) (PreH12 : (DpCoinInnerProgress ((@sublist Z) (0) (i) (coins_l)) coin dp_l j amount )),
  ((( &( "coins" ) )) # Ptr  |-> coins)
  **  ((( &( "coinsSize" ) )) # Int  |-> coinsSize)
  **  ((( &( "amount" ) )) # Int  |-> amount)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "coin" ) )) # Int  |-> coin)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full coins coinsSize coins_l )
  **  (IntArray.full ( &( "dp" ) ) (amount + 1 ) dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (amount + 1 ) 100001 )
|--
  “ ((j - coin ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j - coin )) ”
.

Definition coinChange_safety_wit_9 :=
forall (coins_l: (@list Z)) (coins: Z) (coinsSize: Z) (amount: Z) (dp_l: (@list Z)) (i: Z) (coin: Z) (j: Z)  (PreH1 : (j <= amount)) (PreH2 : (coinsSize <= 100000)) (PreH3 : (amount <= 100000)) (PreH4 : (0 <= i)) (PreH5 : (i < coinsSize)) (PreH6 : ((@Forall Z) (Z.le (1)) coins_l )) (PreH7 : (coin = (Znth i coins_l 0))) (PreH8 : (1 <= coin)) (PreH9 : (coin <= amount)) (PreH10 : (coin <= j)) (PreH11 : (j <= (amount + 1 ))) (PreH12 : (DpCoinInnerProgress ((@sublist Z) (0) (i) (coins_l)) coin dp_l j amount )),
  (IntArray.full ( &( "dp" ) ) (amount + 1 ) dp_l )
  **  ((( &( "coins" ) )) # Ptr  |-> coins)
  **  ((( &( "coinsSize" ) )) # Int  |-> coinsSize)
  **  ((( &( "amount" ) )) # Int  |-> amount)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "coin" ) )) # Int  |-> coin)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full coins coinsSize coins_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (amount + 1 ) 100001 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition coinChange_safety_wit_10 :=
forall (coins_l: (@list Z)) (coins: Z) (coinsSize: Z) (amount: Z) (dp_l: (@list Z)) (i: Z) (coin: Z) (j: Z)  (PreH1 : ((Znth (j - coin ) dp_l 0) <> 0)) (PreH2 : (j <= amount)) (PreH3 : (coinsSize <= 100000)) (PreH4 : (amount <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < coinsSize)) (PreH7 : ((@Forall Z) (Z.le (1)) coins_l )) (PreH8 : (coin = (Znth i coins_l 0))) (PreH9 : (1 <= coin)) (PreH10 : (coin <= amount)) (PreH11 : (coin <= j)) (PreH12 : (j <= (amount + 1 ))) (PreH13 : (DpCoinInnerProgress ((@sublist Z) (0) (i) (coins_l)) coin dp_l j amount )),
  (IntArray.full ( &( "dp" ) ) (amount + 1 ) dp_l )
  **  ((( &( "coins" ) )) # Ptr  |-> coins)
  **  ((( &( "coinsSize" ) )) # Int  |-> coinsSize)
  **  ((( &( "amount" ) )) # Int  |-> amount)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "coin" ) )) # Int  |-> coin)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full coins coinsSize coins_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (amount + 1 ) 100001 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition coinChange_safety_wit_11 :=
forall (coins_l: (@list Z)) (coins: Z) (coinsSize: Z) (amount: Z) (dp_l: (@list Z)) (i: Z) (coin: Z) (j: Z)  (PreH1 : ((Znth (j - coin ) dp_l 0) <> 0)) (PreH2 : (j <= amount)) (PreH3 : (coinsSize <= 100000)) (PreH4 : (amount <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < coinsSize)) (PreH7 : ((@Forall Z) (Z.le (1)) coins_l )) (PreH8 : (coin = (Znth i coins_l 0))) (PreH9 : (1 <= coin)) (PreH10 : (coin <= amount)) (PreH11 : (coin <= j)) (PreH12 : (j <= (amount + 1 ))) (PreH13 : (DpCoinInnerProgress ((@sublist Z) (0) (i) (coins_l)) coin dp_l j amount )),
  (IntArray.full ( &( "dp" ) ) (amount + 1 ) ((@replace_Znth Z) (j) (1) (dp_l)) )
  **  ((( &( "coins" ) )) # Ptr  |-> coins)
  **  ((( &( "coinsSize" ) )) # Int  |-> coinsSize)
  **  ((( &( "amount" ) )) # Int  |-> amount)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "coin" ) )) # Int  |-> coin)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full coins coinsSize coins_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (amount + 1 ) 100001 )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition coinChange_safety_wit_12 :=
forall (coins_l: (@list Z)) (coins: Z) (coinsSize: Z) (amount: Z) (dp_l: (@list Z)) (i: Z) (coin: Z) (j: Z)  (PreH1 : ((Znth (j - coin ) dp_l 0) <> 0)) (PreH2 : (j <= amount)) (PreH3 : (coinsSize <= 100000)) (PreH4 : (amount <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < coinsSize)) (PreH7 : ((@Forall Z) (Z.le (1)) coins_l )) (PreH8 : (coin = (Znth i coins_l 0))) (PreH9 : (1 <= coin)) (PreH10 : (coin <= amount)) (PreH11 : (coin <= j)) (PreH12 : (j <= (amount + 1 ))) (PreH13 : (DpCoinInnerProgress ((@sublist Z) (0) (i) (coins_l)) coin dp_l j amount )),
  (IntArray.full ( &( "dp" ) ) (amount + 1 ) ((@replace_Znth Z) (j) (1) (dp_l)) )
  **  ((( &( "coins" ) )) # Ptr  |-> coins)
  **  ((( &( "coinsSize" ) )) # Int  |-> coinsSize)
  **  ((( &( "amount" ) )) # Int  |-> amount)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "coin" ) )) # Int  |-> coin)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full coins coinsSize coins_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (amount + 1 ) 100001 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition coinChange_safety_wit_13 :=
forall (coins_l: (@list Z)) (coins: Z) (coinsSize: Z) (amount: Z) (dp_l: (@list Z)) (i: Z) (coin: Z) (j: Z)  (PreH1 : ((Znth (j - coin ) dp_l 0) = 0)) (PreH2 : (j <= amount)) (PreH3 : (coinsSize <= 100000)) (PreH4 : (amount <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < coinsSize)) (PreH7 : ((@Forall Z) (Z.le (1)) coins_l )) (PreH8 : (coin = (Znth i coins_l 0))) (PreH9 : (1 <= coin)) (PreH10 : (coin <= amount)) (PreH11 : (coin <= j)) (PreH12 : (j <= (amount + 1 ))) (PreH13 : (DpCoinInnerProgress ((@sublist Z) (0) (i) (coins_l)) coin dp_l j amount )),
  (IntArray.full ( &( "dp" ) ) (amount + 1 ) dp_l )
  **  ((( &( "coins" ) )) # Ptr  |-> coins)
  **  ((( &( "coinsSize" ) )) # Int  |-> coinsSize)
  **  ((( &( "amount" ) )) # Int  |-> amount)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "coin" ) )) # Int  |-> coin)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full coins coinsSize coins_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (amount + 1 ) 100001 )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition coinChange_safety_wit_14 :=
forall (coins_l: (@list Z)) (coins: Z) (coinsSize: Z) (amount: Z) (dp_l: (@list Z)) (i: Z) (coin: Z) (j: Z)  (PreH1 : ((Znth (j - coin ) dp_l 0) = 0)) (PreH2 : (j <= amount)) (PreH3 : (coinsSize <= 100000)) (PreH4 : (amount <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < coinsSize)) (PreH7 : ((@Forall Z) (Z.le (1)) coins_l )) (PreH8 : (coin = (Znth i coins_l 0))) (PreH9 : (1 <= coin)) (PreH10 : (coin <= amount)) (PreH11 : (coin <= j)) (PreH12 : (j <= (amount + 1 ))) (PreH13 : (DpCoinInnerProgress ((@sublist Z) (0) (i) (coins_l)) coin dp_l j amount )),
  (IntArray.full ( &( "dp" ) ) (amount + 1 ) dp_l )
  **  ((( &( "coins" ) )) # Ptr  |-> coins)
  **  ((( &( "coinsSize" ) )) # Int  |-> coinsSize)
  **  ((( &( "amount" ) )) # Int  |-> amount)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "coin" ) )) # Int  |-> coin)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full coins coinsSize coins_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (amount + 1 ) 100001 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition coinChange_safety_wit_15 :=
forall (coins_l: (@list Z)) (coins: Z) (coinsSize: Z) (amount: Z) (dp_l: (@list Z)) (i: Z) (coin: Z) (j: Z)  (PreH1 : (j > amount)) (PreH2 : (coinsSize <= 100000)) (PreH3 : (amount <= 100000)) (PreH4 : (0 <= i)) (PreH5 : (i < coinsSize)) (PreH6 : ((@Forall Z) (Z.le (1)) coins_l )) (PreH7 : (coin = (Znth i coins_l 0))) (PreH8 : (1 <= coin)) (PreH9 : (coin <= amount)) (PreH10 : (coin <= j)) (PreH11 : (j <= (amount + 1 ))) (PreH12 : (DpCoinInnerProgress ((@sublist Z) (0) (i) (coins_l)) coin dp_l j amount )),
  ((( &( "coins" ) )) # Ptr  |-> coins)
  **  ((( &( "coinsSize" ) )) # Int  |-> coinsSize)
  **  ((( &( "amount" ) )) # Int  |-> amount)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full coins coinsSize coins_l )
  **  (IntArray.full ( &( "dp" ) ) (amount + 1 ) dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (amount + 1 ) 100001 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition coinChange_safety_wit_16 :=
forall (coins_l: (@list Z)) (coins: Z) (coinsSize: Z) (amount: Z) (dp_l: (@list Z)) (i: Z) (coin: Z) (j: Z)  (PreH1 : (j > amount)) (PreH2 : (coinsSize <= 100000)) (PreH3 : (amount <= 100000)) (PreH4 : (0 <= i)) (PreH5 : (i < coinsSize)) (PreH6 : ((@Forall Z) (Z.le (1)) coins_l )) (PreH7 : (coin = (Znth i coins_l 0))) (PreH8 : (1 <= coin)) (PreH9 : (coin <= amount)) (PreH10 : (coin <= j)) (PreH11 : (j <= (amount + 1 ))) (PreH12 : (DpCoinInnerProgress ((@sublist Z) (0) (i) (coins_l)) coin dp_l j amount )),
  ((( &( "coins" ) )) # Ptr  |-> coins)
  **  ((( &( "coinsSize" ) )) # Int  |-> coinsSize)
  **  ((( &( "amount" ) )) # Int  |-> amount)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full coins coinsSize coins_l )
  **  (IntArray.full ( &( "dp" ) ) (amount + 1 ) dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (amount + 1 ) 100001 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition coinChange_safety_wit_17 :=
forall (coins_l: (@list Z)) (coins: Z) (coinsSize: Z) (amount: Z) (dp_l: (@list Z)) (i: Z)  (PreH1 : ((Znth i coins_l 0) > amount)) (PreH2 : (i < coinsSize)) (PreH3 : (coinsSize <= 100000)) (PreH4 : (0 <= amount)) (PreH5 : (amount <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i <= coinsSize)) (PreH8 : ((@Forall Z) (Z.le (1)) coins_l )) (PreH9 : (DpReachableTable ((@sublist Z) (0) (i) (coins_l)) dp_l (amount + 1 ) )),
  (IntArray.full coins coinsSize coins_l )
  **  ((( &( "coins" ) )) # Ptr  |-> coins)
  **  ((( &( "coinsSize" ) )) # Int  |-> coinsSize)
  **  ((( &( "amount" ) )) # Int  |-> amount)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full ( &( "dp" ) ) (amount + 1 ) dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (amount + 1 ) 100001 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition coinChange_safety_wit_18 :=
forall (coins_l: (@list Z)) (coins: Z) (coinsSize: Z) (amount: Z) (dp_l: (@list Z)) (i: Z)  (PreH1 : ((Znth i coins_l 0) > amount)) (PreH2 : (i < coinsSize)) (PreH3 : (coinsSize <= 100000)) (PreH4 : (0 <= amount)) (PreH5 : (amount <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i <= coinsSize)) (PreH8 : ((@Forall Z) (Z.le (1)) coins_l )) (PreH9 : (DpReachableTable ((@sublist Z) (0) (i) (coins_l)) dp_l (amount + 1 ) )),
  (IntArray.full coins coinsSize coins_l )
  **  ((( &( "coins" ) )) # Ptr  |-> coins)
  **  ((( &( "coinsSize" ) )) # Int  |-> coinsSize)
  **  ((( &( "amount" ) )) # Int  |-> amount)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full ( &( "dp" ) ) (amount + 1 ) dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (amount + 1 ) 100001 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition coinChange_safety_wit_19 :=
forall (coins_l: (@list Z)) (coins: Z) (coinsSize: Z) (amount: Z) (dp_l: (@list Z)) (res: Z)  (PreH1 : (0 <= res)) (PreH2 : (res <= amount)) (PreH3 : (DpReachableTable coins_l dp_l (amount + 1 ) )) (PreH4 : (NoReachableAbove coins_l amount res )),
  ((( &( "coins" ) )) # Ptr  |-> coins)
  **  ((( &( "coinsSize" ) )) # Int  |-> coinsSize)
  **  ((( &( "amount" ) )) # Int  |-> amount)
  **  ((( &( "res" ) )) # Int  |-> res)
  **  (IntArray.full coins coinsSize coins_l )
  **  (IntArray.full ( &( "dp" ) ) (amount + 1 ) dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (amount + 1 ) 100001 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition coinChange_safety_wit_20 :=
forall (coins_l: (@list Z)) (coins: Z) (coinsSize: Z) (amount: Z) (dp_l: (@list Z)) (res: Z)  (PreH1 : (res > 0)) (PreH2 : (0 <= res)) (PreH3 : (res <= amount)) (PreH4 : (DpReachableTable coins_l dp_l (amount + 1 ) )) (PreH5 : (NoReachableAbove coins_l amount res )),
  (IntArray.full ( &( "dp" ) ) (amount + 1 ) dp_l )
  **  ((( &( "coins" ) )) # Ptr  |-> coins)
  **  ((( &( "coinsSize" ) )) # Int  |-> coinsSize)
  **  ((( &( "amount" ) )) # Int  |-> amount)
  **  ((( &( "res" ) )) # Int  |-> res)
  **  (IntArray.full coins coinsSize coins_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (amount + 1 ) 100001 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition coinChange_safety_wit_21 :=
forall (coins_l: (@list Z)) (coins: Z) (coinsSize: Z) (amount: Z) (dp_l: (@list Z)) (res: Z)  (PreH1 : ((Znth res dp_l 0) = 0)) (PreH2 : (res > 0)) (PreH3 : (0 <= res)) (PreH4 : (res <= amount)) (PreH5 : (DpReachableTable coins_l dp_l (amount + 1 ) )) (PreH6 : (NoReachableAbove coins_l amount res )),
  (IntArray.full ( &( "dp" ) ) (amount + 1 ) dp_l )
  **  ((( &( "coins" ) )) # Ptr  |-> coins)
  **  ((( &( "coinsSize" ) )) # Int  |-> coinsSize)
  **  ((( &( "amount" ) )) # Int  |-> amount)
  **  ((( &( "res" ) )) # Int  |-> res)
  **  (IntArray.full coins coinsSize coins_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (amount + 1 ) 100001 )
|--
  “ ((res - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (res - 1 )) ”
.

Definition coinChange_safety_wit_22 :=
forall (coins_l: (@list Z)) (coins: Z) (coinsSize: Z) (amount: Z) (dp_l: (@list Z)) (res: Z)  (PreH1 : ((Znth res dp_l 0) = 0)) (PreH2 : (res > 0)) (PreH3 : (0 <= res)) (PreH4 : (res <= amount)) (PreH5 : (DpReachableTable coins_l dp_l (amount + 1 ) )) (PreH6 : (NoReachableAbove coins_l amount res )),
  (IntArray.full ( &( "dp" ) ) (amount + 1 ) dp_l )
  **  ((( &( "coins" ) )) # Ptr  |-> coins)
  **  ((( &( "coinsSize" ) )) # Int  |-> coinsSize)
  **  ((( &( "amount" ) )) # Int  |-> amount)
  **  ((( &( "res" ) )) # Int  |-> res)
  **  (IntArray.full coins coinsSize coins_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (amount + 1 ) 100001 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition coinChange_entail_wit_1 :=
(
forall (coins_l: (@list Z)) (coins: Z) (coinsSize: Z) (amount: Z)  (PreH1 : (0 <= coinsSize)) (PreH2 : (coinsSize <= 100000)) (PreH3 : (0 <= amount)) (PreH4 : (amount <= 100000)) (PreH5 : ((@Forall Z) (Z.le (1)) coins_l )) (PreH6 : ((@Forall Z) (Z.ge (INT_MAX)) coins_l )),
  (((( &( "dp" ) ) + (0 * sizeof(INT)))) # Int  |-> 1)
  **  (IntArray.undef_seg ( &( "dp" ) ) 1 100001 )
  **  (IntArray.full coins coinsSize coins_l )
|--
  EX (dp_l: (@list Z)) ,
  “ (0 <= coinsSize) ”
  &&  “ (coinsSize <= 100000) ”
  &&  “ (amount <= 100000) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (amount + 1 )) ”
  &&  “ ((@Forall Z) (Z.le (1)) coins_l ) ”
  &&  “ (DpPrefixZeroed dp_l 1 ) ”
  &&  (IntArray.full coins coinsSize coins_l )
  **  (IntArray.seg ( &( "dp" ) ) 0 1 dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) 1 (amount + 1 ) )
  **  (IntArray.undef_seg ( &( "dp" ) ) (amount + 1 ) 100001 )
) \/
(
forall (coins_l: (@list Z)) (coinsSize: Z) (amount: Z)  (PreH1 : (1 <= INT_MAX)) (PreH2 : (1 >= INT_MIN)) (PreH3 : (0 <= coinsSize)) (PreH4 : (coinsSize <= 100000)) (PreH5 : (0 <= amount)) (PreH6 : (amount <= 100000)) (PreH7 : ((@Forall Z) (Z.le (1)) coins_l )) (PreH8 : ((@Forall Z) (Z.ge (INT_MAX)) coins_l )),
  (((( &( "dp" ) ) + (0 * sizeof(INT)))) # Int  |-> 1)
|--
  EX (dp_l: (@list Z)) ,
  “ (0 <= coinsSize) ”
  &&  “ (coinsSize <= 100000) ”
  &&  “ (amount <= 100000) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (amount + 1 )) ”
  &&  “ ((@Forall Z) (Z.le (1)) coins_l ) ”
  &&  “ (DpPrefixZeroed dp_l 1 ) ”
  &&  (IntArray.seg ( &( "dp" ) ) 0 1 dp_l )
).

Definition coinChange_entail_wit_2 :=
(
forall (coins_l: (@list Z)) (coins: Z) (coinsSize: Z) (amount: Z) (dp_l: (@list Z)) (j: Z)  (PreH1 : (j <= amount)) (PreH2 : (0 <= coinsSize)) (PreH3 : (coinsSize <= 100000)) (PreH4 : (amount <= 100000)) (PreH5 : (1 <= j)) (PreH6 : (j <= (amount + 1 ))) (PreH7 : ((@Forall Z) (Z.le (1)) coins_l )) (PreH8 : (DpPrefixZeroed dp_l j )),
  (IntArray.seg ( &( "dp" ) ) 0 (j + 1 ) ((@app Z) (dp_l) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "dp" ) ) (j + 1 ) (amount + 1 ) )
  **  (IntArray.full coins coinsSize coins_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (amount + 1 ) 100001 )
|--
  EX (dp_l_2: (@list Z)) ,
  “ (0 <= coinsSize) ”
  &&  “ (coinsSize <= 100000) ”
  &&  “ (amount <= 100000) ”
  &&  “ (1 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= (amount + 1 )) ”
  &&  “ ((@Forall Z) (Z.le (1)) coins_l ) ”
  &&  “ (DpPrefixZeroed dp_l_2 (j + 1 ) ) ”
  &&  (IntArray.full coins coinsSize coins_l )
  **  (IntArray.seg ( &( "dp" ) ) 0 (j + 1 ) dp_l_2 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (j + 1 ) (amount + 1 ) )
  **  (IntArray.undef_seg ( &( "dp" ) ) (amount + 1 ) 100001 )
) \/
(
forall (coins_l: (@list Z)) (coinsSize: Z) (amount: Z) (dp_l: (@list Z)) (j: Z)  (PreH1 : (j <= amount)) (PreH2 : (0 <= coinsSize)) (PreH3 : (coinsSize <= 100000)) (PreH4 : (amount <= 100000)) (PreH5 : (1 <= j)) (PreH6 : (j <= (amount + 1 ))) (PreH7 : ((@Forall Z) (Z.le (1)) coins_l )) (PreH8 : (DpPrefixZeroed dp_l j )),
  TT && emp 
|--
  “ (DpPrefixZeroed ((@app Z) (dp_l) (((@cons Z) (0) ((@nil Z))))) (j + 1 ) ) ”
  &&  emp
).

Definition coinChange_entail_wit_2_split_goal_1 :=
forall (coins_l: (@list Z)) (coinsSize: Z) (amount: Z) (dp_l: (@list Z)) (j: Z)  (PreH1 : (j <= amount)) (PreH2 : (0 <= coinsSize)) (PreH3 : (coinsSize <= 100000)) (PreH4 : (amount <= 100000)) (PreH5 : (1 <= j)) (PreH6 : (j <= (amount + 1 ))) (PreH7 : ((@Forall Z) (Z.le (1)) coins_l )) (PreH8 : (DpPrefixZeroed dp_l j )),
  (DpPrefixZeroed ((@app Z) (dp_l) (((@cons Z) (0) ((@nil Z))))) (j + 1 ) )
.

Definition coinChange_entail_wit_3 :=
(
forall (coins_l: (@list Z)) (coins: Z) (coinsSize: Z) (amount: Z) (dp_l: (@list Z)) (j: Z)  (PreH1 : (j > amount)) (PreH2 : (0 <= coinsSize)) (PreH3 : (coinsSize <= 100000)) (PreH4 : (amount <= 100000)) (PreH5 : (1 <= j)) (PreH6 : (j <= (amount + 1 ))) (PreH7 : ((@Forall Z) (Z.le (1)) coins_l )) (PreH8 : (DpPrefixZeroed dp_l j )),
  (IntArray.full coins coinsSize coins_l )
  **  (IntArray.seg ( &( "dp" ) ) 0 j dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) j (amount + 1 ) )
  **  (IntArray.undef_seg ( &( "dp" ) ) (amount + 1 ) 100001 )
|--
  EX (dp_l_2: (@list Z)) ,
  “ (coinsSize <= 100000) ”
  &&  “ (0 <= amount) ”
  &&  “ (amount <= 100000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= coinsSize) ”
  &&  “ ((@Forall Z) (Z.le (1)) coins_l ) ”
  &&  “ (DpReachableTable ((@sublist Z) (0) (0) (coins_l)) dp_l_2 (amount + 1 ) ) ”
  &&  (IntArray.full coins coinsSize coins_l )
  **  (IntArray.full ( &( "dp" ) ) (amount + 1 ) dp_l_2 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (amount + 1 ) 100001 )
) \/
(
forall (coins_l: (@list Z)) (coinsSize: Z) (amount: Z) (dp_l: (@list Z)) (j: Z)  (PreH1 : (j > amount)) (PreH2 : (0 <= coinsSize)) (PreH3 : (coinsSize <= 100000)) (PreH4 : (amount <= 100000)) (PreH5 : (1 <= j)) (PreH6 : (j <= (amount + 1 ))) (PreH7 : ((@Forall Z) (Z.le (1)) coins_l )) (PreH8 : (DpPrefixZeroed dp_l j )),
  TT && emp 
|--
  “ (DpReachableTable ((@sublist Z) (0) (0) (coins_l)) dp_l (amount + 1 ) ) ”
  &&  emp
).

Definition coinChange_entail_wit_3_split_goal_1 :=
forall (coins_l: (@list Z)) (coinsSize: Z) (amount: Z) (dp_l: (@list Z)) (j: Z)  (PreH1 : (j > amount)) (PreH2 : (0 <= coinsSize)) (PreH3 : (coinsSize <= 100000)) (PreH4 : (amount <= 100000)) (PreH5 : (1 <= j)) (PreH6 : (j <= (amount + 1 ))) (PreH7 : ((@Forall Z) (Z.le (1)) coins_l )) (PreH8 : (DpPrefixZeroed dp_l j )),
  (DpReachableTable ((@sublist Z) (0) (0) (coins_l)) dp_l (amount + 1 ) )
.

Definition coinChange_entail_wit_4 :=
(
forall (coins_l: (@list Z)) (coins: Z) (coinsSize: Z) (amount: Z) (dp_l: (@list Z)) (i: Z)  (PreH1 : ((Znth i coins_l 0) <= amount)) (PreH2 : (i < coinsSize)) (PreH3 : (coinsSize <= 100000)) (PreH4 : (0 <= amount)) (PreH5 : (amount <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i <= coinsSize)) (PreH8 : ((@Forall Z) (Z.le (1)) coins_l )) (PreH9 : (DpReachableTable ((@sublist Z) (0) (i) (coins_l)) dp_l (amount + 1 ) )),
  (IntArray.full coins coinsSize coins_l )
  **  (IntArray.full ( &( "dp" ) ) (amount + 1 ) dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (amount + 1 ) 100001 )
|--
  EX (dp_l_2: (@list Z)) ,
  “ (coinsSize <= 100000) ”
  &&  “ (amount <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < coinsSize) ”
  &&  “ ((@Forall Z) (Z.le (1)) coins_l ) ”
  &&  “ ((Znth i coins_l 0) = (Znth i coins_l 0)) ”
  &&  “ (1 <= (Znth i coins_l 0)) ”
  &&  “ ((Znth i coins_l 0) <= amount) ”
  &&  “ ((Znth i coins_l 0) <= (Znth i coins_l 0)) ”
  &&  “ ((Znth i coins_l 0) <= (amount + 1 )) ”
  &&  “ (DpCoinInnerProgress ((@sublist Z) (0) (i) (coins_l)) (Znth i coins_l 0) dp_l_2 (Znth i coins_l 0) amount ) ”
  &&  (IntArray.full coins coinsSize coins_l )
  **  (IntArray.full ( &( "dp" ) ) (amount + 1 ) dp_l_2 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (amount + 1 ) 100001 )
) \/
(
forall (coins_l: (@list Z)) (coinsSize: Z) (amount: Z) (dp_l: (@list Z)) (i: Z)  (PreH1 : ((Znth i coins_l 0) <= amount)) (PreH2 : (i < coinsSize)) (PreH3 : (coinsSize <= 100000)) (PreH4 : (0 <= amount)) (PreH5 : (amount <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i <= coinsSize)) (PreH8 : ((@Forall Z) (Z.le (1)) coins_l )) (PreH9 : (DpReachableTable ((@sublist Z) (0) (i) (coins_l)) dp_l (amount + 1 ) )),
  TT && emp 
|--
  “ (DpCoinInnerProgress ((@sublist Z) (0) (i) (coins_l)) (Znth i coins_l 0) dp_l (Znth i coins_l 0) amount ) ”
  &&  “ (1 <= (Znth i coins_l 0)) ”
  &&  emp
).

Definition coinChange_entail_wit_4_split_goal_1 :=
forall (coins_l: (@list Z)) (coinsSize: Z) (amount: Z) (dp_l: (@list Z)) (i: Z)  (PreH1 : ((Znth i coins_l 0) <= amount)) (PreH2 : (i < coinsSize)) (PreH3 : (coinsSize <= 100000)) (PreH4 : (0 <= amount)) (PreH5 : (amount <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i <= coinsSize)) (PreH8 : ((@Forall Z) (Z.le (1)) coins_l )) (PreH9 : (DpReachableTable ((@sublist Z) (0) (i) (coins_l)) dp_l (amount + 1 ) )),
  (DpCoinInnerProgress ((@sublist Z) (0) (i) (coins_l)) (Znth i coins_l 0) dp_l (Znth i coins_l 0) amount )
.

Definition coinChange_entail_wit_4_split_goal_2 :=
forall (coins_l: (@list Z)) (coinsSize: Z) (amount: Z) (dp_l: (@list Z)) (i: Z)  (PreH1 : ((Znth i coins_l 0) <= amount)) (PreH2 : (i < coinsSize)) (PreH3 : (coinsSize <= 100000)) (PreH4 : (0 <= amount)) (PreH5 : (amount <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i <= coinsSize)) (PreH8 : ((@Forall Z) (Z.le (1)) coins_l )) (PreH9 : (DpReachableTable ((@sublist Z) (0) (i) (coins_l)) dp_l (amount + 1 ) )),
  (1 <= (Znth i coins_l 0))
.

Definition coinChange_entail_wit_5_1 :=
(
forall (coins_l: (@list Z)) (coins: Z) (coinsSize: Z) (amount: Z) (dp_l: (@list Z)) (i: Z) (coin: Z) (j: Z)  (PreH1 : ((Znth (j - coin ) dp_l 0) <> 0)) (PreH2 : (j <= amount)) (PreH3 : (coinsSize <= 100000)) (PreH4 : (amount <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < coinsSize)) (PreH7 : ((@Forall Z) (Z.le (1)) coins_l )) (PreH8 : (coin = (Znth i coins_l 0))) (PreH9 : (1 <= coin)) (PreH10 : (coin <= amount)) (PreH11 : (coin <= j)) (PreH12 : (j <= (amount + 1 ))) (PreH13 : (DpCoinInnerProgress ((@sublist Z) (0) (i) (coins_l)) coin dp_l j amount )),
  (IntArray.full ( &( "dp" ) ) (amount + 1 ) ((@replace_Znth Z) (j) (1) (dp_l)) )
  **  (IntArray.full coins coinsSize coins_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (amount + 1 ) 100001 )
|--
  EX (dp_l_2: (@list Z)) ,
  “ (coinsSize <= 100000) ”
  &&  “ (amount <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < coinsSize) ”
  &&  “ ((@Forall Z) (Z.le (1)) coins_l ) ”
  &&  “ (coin = (Znth i coins_l 0)) ”
  &&  “ (1 <= coin) ”
  &&  “ (coin <= amount) ”
  &&  “ (coin <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= (amount + 1 )) ”
  &&  “ (DpCoinInnerProgress ((@sublist Z) (0) (i) (coins_l)) coin dp_l_2 (j + 1 ) amount ) ”
  &&  (IntArray.full coins coinsSize coins_l )
  **  (IntArray.full ( &( "dp" ) ) (amount + 1 ) dp_l_2 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (amount + 1 ) 100001 )
) \/
(
forall (coins_l: (@list Z)) (coinsSize: Z) (amount: Z) (dp_l: (@list Z)) (i: Z) (coin: Z) (j: Z)  (PreH1 : ((Znth (j - coin ) dp_l 0) <> 0)) (PreH2 : (j <= amount)) (PreH3 : (coinsSize <= 100000)) (PreH4 : (amount <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < coinsSize)) (PreH7 : ((@Forall Z) (Z.le (1)) coins_l )) (PreH8 : (coin = (Znth i coins_l 0))) (PreH9 : (1 <= coin)) (PreH10 : (coin <= amount)) (PreH11 : (coin <= j)) (PreH12 : (j <= (amount + 1 ))) (PreH13 : (DpCoinInnerProgress ((@sublist Z) (0) (i) (coins_l)) coin dp_l j amount )),
  TT && emp 
|--
  “ (DpCoinInnerProgress ((@sublist Z) (0) (i) (coins_l)) coin ((@replace_Znth Z) (j) (1) (dp_l)) (j + 1 ) amount ) ”
  &&  emp
).

Definition coinChange_entail_wit_5_1_split_goal_1 :=
forall (coins_l: (@list Z)) (coinsSize: Z) (amount: Z) (dp_l: (@list Z)) (i: Z) (coin: Z) (j: Z)  (PreH1 : ((Znth (j - coin ) dp_l 0) <> 0)) (PreH2 : (j <= amount)) (PreH3 : (coinsSize <= 100000)) (PreH4 : (amount <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < coinsSize)) (PreH7 : ((@Forall Z) (Z.le (1)) coins_l )) (PreH8 : (coin = (Znth i coins_l 0))) (PreH9 : (1 <= coin)) (PreH10 : (coin <= amount)) (PreH11 : (coin <= j)) (PreH12 : (j <= (amount + 1 ))) (PreH13 : (DpCoinInnerProgress ((@sublist Z) (0) (i) (coins_l)) coin dp_l j amount )),
  (DpCoinInnerProgress ((@sublist Z) (0) (i) (coins_l)) coin ((@replace_Znth Z) (j) (1) (dp_l)) (j + 1 ) amount )
.

Definition coinChange_entail_wit_5_2 :=
(
forall (coins_l: (@list Z)) (coins: Z) (coinsSize: Z) (amount: Z) (dp_l: (@list Z)) (i: Z) (coin: Z) (j: Z)  (PreH1 : ((Znth (j - coin ) dp_l 0) = 0)) (PreH2 : (j <= amount)) (PreH3 : (coinsSize <= 100000)) (PreH4 : (amount <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < coinsSize)) (PreH7 : ((@Forall Z) (Z.le (1)) coins_l )) (PreH8 : (coin = (Znth i coins_l 0))) (PreH9 : (1 <= coin)) (PreH10 : (coin <= amount)) (PreH11 : (coin <= j)) (PreH12 : (j <= (amount + 1 ))) (PreH13 : (DpCoinInnerProgress ((@sublist Z) (0) (i) (coins_l)) coin dp_l j amount )),
  (IntArray.full ( &( "dp" ) ) (amount + 1 ) dp_l )
  **  (IntArray.full coins coinsSize coins_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (amount + 1 ) 100001 )
|--
  EX (dp_l_2: (@list Z)) ,
  “ (coinsSize <= 100000) ”
  &&  “ (amount <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < coinsSize) ”
  &&  “ ((@Forall Z) (Z.le (1)) coins_l ) ”
  &&  “ (coin = (Znth i coins_l 0)) ”
  &&  “ (1 <= coin) ”
  &&  “ (coin <= amount) ”
  &&  “ (coin <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= (amount + 1 )) ”
  &&  “ (DpCoinInnerProgress ((@sublist Z) (0) (i) (coins_l)) coin dp_l_2 (j + 1 ) amount ) ”
  &&  (IntArray.full coins coinsSize coins_l )
  **  (IntArray.full ( &( "dp" ) ) (amount + 1 ) dp_l_2 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (amount + 1 ) 100001 )
) \/
(
forall (coins_l: (@list Z)) (coinsSize: Z) (amount: Z) (dp_l: (@list Z)) (i: Z) (coin: Z) (j: Z)  (PreH1 : ((Znth (j - coin ) dp_l 0) = 0)) (PreH2 : (j <= amount)) (PreH3 : (coinsSize <= 100000)) (PreH4 : (amount <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < coinsSize)) (PreH7 : ((@Forall Z) (Z.le (1)) coins_l )) (PreH8 : (coin = (Znth i coins_l 0))) (PreH9 : (1 <= coin)) (PreH10 : (coin <= amount)) (PreH11 : (coin <= j)) (PreH12 : (j <= (amount + 1 ))) (PreH13 : (DpCoinInnerProgress ((@sublist Z) (0) (i) (coins_l)) coin dp_l j amount )),
  TT && emp 
|--
  “ (DpCoinInnerProgress ((@sublist Z) (0) (i) (coins_l)) coin dp_l (j + 1 ) amount ) ”
  &&  emp
).

Definition coinChange_entail_wit_5_2_split_goal_1 :=
forall (coins_l: (@list Z)) (coinsSize: Z) (amount: Z) (dp_l: (@list Z)) (i: Z) (coin: Z) (j: Z)  (PreH1 : ((Znth (j - coin ) dp_l 0) = 0)) (PreH2 : (j <= amount)) (PreH3 : (coinsSize <= 100000)) (PreH4 : (amount <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < coinsSize)) (PreH7 : ((@Forall Z) (Z.le (1)) coins_l )) (PreH8 : (coin = (Znth i coins_l 0))) (PreH9 : (1 <= coin)) (PreH10 : (coin <= amount)) (PreH11 : (coin <= j)) (PreH12 : (j <= (amount + 1 ))) (PreH13 : (DpCoinInnerProgress ((@sublist Z) (0) (i) (coins_l)) coin dp_l j amount )),
  (DpCoinInnerProgress ((@sublist Z) (0) (i) (coins_l)) coin dp_l (j + 1 ) amount )
.

Definition coinChange_entail_wit_6_1 :=
(
forall (coins_l: (@list Z)) (coins: Z) (coinsSize: Z) (amount: Z) (dp_l: (@list Z)) (i: Z) (coin: Z) (j: Z)  (PreH1 : (j > amount)) (PreH2 : (coinsSize <= 100000)) (PreH3 : (amount <= 100000)) (PreH4 : (0 <= i)) (PreH5 : (i < coinsSize)) (PreH6 : ((@Forall Z) (Z.le (1)) coins_l )) (PreH7 : (coin = (Znth i coins_l 0))) (PreH8 : (1 <= coin)) (PreH9 : (coin <= amount)) (PreH10 : (coin <= j)) (PreH11 : (j <= (amount + 1 ))) (PreH12 : (DpCoinInnerProgress ((@sublist Z) (0) (i) (coins_l)) coin dp_l j amount )),
  (IntArray.full coins coinsSize coins_l )
  **  (IntArray.full ( &( "dp" ) ) (amount + 1 ) dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (amount + 1 ) 100001 )
|--
  EX (dp_l_2: (@list Z)) ,
  “ (coinsSize <= 100000) ”
  &&  “ (0 <= amount) ”
  &&  “ (amount <= 100000) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= coinsSize) ”
  &&  “ ((@Forall Z) (Z.le (1)) coins_l ) ”
  &&  “ (DpReachableTable ((@sublist Z) (0) ((i + 1 )) (coins_l)) dp_l_2 (amount + 1 ) ) ”
  &&  (IntArray.full coins coinsSize coins_l )
  **  (IntArray.full ( &( "dp" ) ) (amount + 1 ) dp_l_2 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (amount + 1 ) 100001 )
) \/
(
forall (coins_l: (@list Z)) (coinsSize: Z) (amount: Z) (dp_l: (@list Z)) (i: Z) (coin: Z) (j: Z)  (PreH1 : (j > amount)) (PreH2 : (coinsSize <= 100000)) (PreH3 : (amount <= 100000)) (PreH4 : (0 <= i)) (PreH5 : (i < coinsSize)) (PreH6 : ((@Forall Z) (Z.le (1)) coins_l )) (PreH7 : (coin = (Znth i coins_l 0))) (PreH8 : (1 <= coin)) (PreH9 : (coin <= amount)) (PreH10 : (coin <= j)) (PreH11 : (j <= (amount + 1 ))) (PreH12 : (DpCoinInnerProgress ((@sublist Z) (0) (i) (coins_l)) coin dp_l j amount )),
  TT && emp 
|--
  “ (DpReachableTable ((@sublist Z) (0) ((i + 1 )) (coins_l)) dp_l (amount + 1 ) ) ”
  &&  emp
).

Definition coinChange_entail_wit_6_1_split_goal_1 :=
forall (coins_l: (@list Z)) (coinsSize: Z) (amount: Z) (dp_l: (@list Z)) (i: Z) (coin: Z) (j: Z)  (PreH1 : (j > amount)) (PreH2 : (coinsSize <= 100000)) (PreH3 : (amount <= 100000)) (PreH4 : (0 <= i)) (PreH5 : (i < coinsSize)) (PreH6 : ((@Forall Z) (Z.le (1)) coins_l )) (PreH7 : (coin = (Znth i coins_l 0))) (PreH8 : (1 <= coin)) (PreH9 : (coin <= amount)) (PreH10 : (coin <= j)) (PreH11 : (j <= (amount + 1 ))) (PreH12 : (DpCoinInnerProgress ((@sublist Z) (0) (i) (coins_l)) coin dp_l j amount )),
  (DpReachableTable ((@sublist Z) (0) ((i + 1 )) (coins_l)) dp_l (amount + 1 ) )
.

Definition coinChange_entail_wit_6_2 :=
(
forall (coins_l: (@list Z)) (coins: Z) (coinsSize: Z) (amount: Z) (dp_l: (@list Z)) (i: Z)  (PreH1 : ((Znth i coins_l 0) > amount)) (PreH2 : (i < coinsSize)) (PreH3 : (coinsSize <= 100000)) (PreH4 : (0 <= amount)) (PreH5 : (amount <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i <= coinsSize)) (PreH8 : ((@Forall Z) (Z.le (1)) coins_l )) (PreH9 : (DpReachableTable ((@sublist Z) (0) (i) (coins_l)) dp_l (amount + 1 ) )),
  (IntArray.full coins coinsSize coins_l )
  **  (IntArray.full ( &( "dp" ) ) (amount + 1 ) dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (amount + 1 ) 100001 )
|--
  EX (dp_l_2: (@list Z)) ,
  “ (coinsSize <= 100000) ”
  &&  “ (0 <= amount) ”
  &&  “ (amount <= 100000) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= coinsSize) ”
  &&  “ ((@Forall Z) (Z.le (1)) coins_l ) ”
  &&  “ (DpReachableTable ((@sublist Z) (0) ((i + 1 )) (coins_l)) dp_l_2 (amount + 1 ) ) ”
  &&  (IntArray.full coins coinsSize coins_l )
  **  (IntArray.full ( &( "dp" ) ) (amount + 1 ) dp_l_2 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (amount + 1 ) 100001 )
) \/
(
forall (coins_l: (@list Z)) (coinsSize: Z) (amount: Z) (dp_l: (@list Z)) (i: Z)  (PreH1 : ((Znth i coins_l 0) > amount)) (PreH2 : (i < coinsSize)) (PreH3 : (coinsSize <= 100000)) (PreH4 : (0 <= amount)) (PreH5 : (amount <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i <= coinsSize)) (PreH8 : ((@Forall Z) (Z.le (1)) coins_l )) (PreH9 : (DpReachableTable ((@sublist Z) (0) (i) (coins_l)) dp_l (amount + 1 ) )),
  TT && emp 
|--
  “ (DpReachableTable ((@sublist Z) (0) ((i + 1 )) (coins_l)) dp_l (amount + 1 ) ) ”
  &&  emp
).

Definition coinChange_entail_wit_6_2_split_goal_1 :=
forall (coins_l: (@list Z)) (coinsSize: Z) (amount: Z) (dp_l: (@list Z)) (i: Z)  (PreH1 : ((Znth i coins_l 0) > amount)) (PreH2 : (i < coinsSize)) (PreH3 : (coinsSize <= 100000)) (PreH4 : (0 <= amount)) (PreH5 : (amount <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i <= coinsSize)) (PreH8 : ((@Forall Z) (Z.le (1)) coins_l )) (PreH9 : (DpReachableTable ((@sublist Z) (0) (i) (coins_l)) dp_l (amount + 1 ) )),
  (DpReachableTable ((@sublist Z) (0) ((i + 1 )) (coins_l)) dp_l (amount + 1 ) )
.

Definition coinChange_entail_wit_7 :=
(
forall (coins_l: (@list Z)) (coins: Z) (coinsSize: Z) (amount: Z) (dp_l: (@list Z)) (i: Z)  (PreH1 : (i >= coinsSize)) (PreH2 : (coinsSize <= 100000)) (PreH3 : (0 <= amount)) (PreH4 : (amount <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i <= coinsSize)) (PreH7 : ((@Forall Z) (Z.le (1)) coins_l )) (PreH8 : (DpReachableTable ((@sublist Z) (0) (i) (coins_l)) dp_l (amount + 1 ) )),
  (IntArray.full coins coinsSize coins_l )
  **  (IntArray.full ( &( "dp" ) ) (amount + 1 ) dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (amount + 1 ) 100001 )
|--
  EX (dp_l_2: (@list Z)) ,
  “ (0 <= amount) ”
  &&  “ (amount <= amount) ”
  &&  “ (DpReachableTable coins_l dp_l_2 (amount + 1 ) ) ”
  &&  “ (NoReachableAbove coins_l amount amount ) ”
  &&  (IntArray.full coins coinsSize coins_l )
  **  (IntArray.full ( &( "dp" ) ) (amount + 1 ) dp_l_2 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (amount + 1 ) 100001 )
) \/
(
forall (coins_l: (@list Z)) (coinsSize: Z) (amount: Z) (dp_l: (@list Z)) (i: Z)  (PreH1 : (i >= coinsSize)) (PreH2 : (coinsSize <= 100000)) (PreH3 : (0 <= amount)) (PreH4 : (amount <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i <= coinsSize)) (PreH7 : ((@Forall Z) (Z.le (1)) coins_l )) (PreH8 : (DpReachableTable ((@sublist Z) (0) (i) (coins_l)) dp_l (amount + 1 ) )),
  TT && emp 
|--
  “ (NoReachableAbove coins_l amount amount ) ”
  &&  “ (DpReachableTable coins_l dp_l (amount + 1 ) ) ”
  &&  emp
).

Definition coinChange_entail_wit_7_split_goal_1 :=
forall (coins_l: (@list Z)) (coinsSize: Z) (amount: Z) (dp_l: (@list Z)) (i: Z)  (PreH1 : (i >= coinsSize)) (PreH2 : (coinsSize <= 100000)) (PreH3 : (0 <= amount)) (PreH4 : (amount <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i <= coinsSize)) (PreH7 : ((@Forall Z) (Z.le (1)) coins_l )) (PreH8 : (DpReachableTable ((@sublist Z) (0) (i) (coins_l)) dp_l (amount + 1 ) )),
  (NoReachableAbove coins_l amount amount )
.

Definition coinChange_entail_wit_7_split_goal_2 :=
forall (coins_l: (@list Z)) (coinsSize: Z) (amount: Z) (dp_l: (@list Z)) (i: Z)  (PreH1 : (i >= coinsSize)) (PreH2 : (coinsSize <= 100000)) (PreH3 : (0 <= amount)) (PreH4 : (amount <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i <= coinsSize)) (PreH7 : ((@Forall Z) (Z.le (1)) coins_l )) (PreH8 : (DpReachableTable ((@sublist Z) (0) (i) (coins_l)) dp_l (amount + 1 ) )),
  (DpReachableTable coins_l dp_l (amount + 1 ) )
.

Definition coinChange_entail_wit_8 :=
(
forall (coins_l: (@list Z)) (coins: Z) (coinsSize: Z) (amount: Z) (dp_l: (@list Z)) (res: Z)  (PreH1 : ((Znth res dp_l 0) = 0)) (PreH2 : (res > 0)) (PreH3 : (0 <= res)) (PreH4 : (res <= amount)) (PreH5 : (DpReachableTable coins_l dp_l (amount + 1 ) )) (PreH6 : (NoReachableAbove coins_l amount res )),
  (IntArray.full ( &( "dp" ) ) (amount + 1 ) dp_l )
  **  (IntArray.full coins coinsSize coins_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (amount + 1 ) 100001 )
|--
  EX (dp_l_2: (@list Z)) ,
  “ (0 <= (res - 1 )) ”
  &&  “ ((res - 1 ) <= amount) ”
  &&  “ (DpReachableTable coins_l dp_l_2 (amount + 1 ) ) ”
  &&  “ (NoReachableAbove coins_l amount (res - 1 ) ) ”
  &&  (IntArray.full coins coinsSize coins_l )
  **  (IntArray.full ( &( "dp" ) ) (amount + 1 ) dp_l_2 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (amount + 1 ) 100001 )
) \/
(
forall (coins_l: (@list Z)) (amount: Z) (dp_l: (@list Z)) (res: Z)  (PreH1 : ((Znth res dp_l 0) = 0)) (PreH2 : (res > 0)) (PreH3 : (0 <= res)) (PreH4 : (res <= amount)) (PreH5 : (DpReachableTable coins_l dp_l (amount + 1 ) )) (PreH6 : (NoReachableAbove coins_l amount res )),
  TT && emp 
|--
  “ (NoReachableAbove coins_l amount (res - 1 ) ) ”
  &&  emp
).

Definition coinChange_entail_wit_8_split_goal_1 :=
forall (coins_l: (@list Z)) (amount: Z) (dp_l: (@list Z)) (res: Z)  (PreH1 : ((Znth res dp_l 0) = 0)) (PreH2 : (res > 0)) (PreH3 : (0 <= res)) (PreH4 : (res <= amount)) (PreH5 : (DpReachableTable coins_l dp_l (amount + 1 ) )) (PreH6 : (NoReachableAbove coins_l amount res )),
  (NoReachableAbove coins_l amount (res - 1 ) )
.

Definition coinChange_entail_wit_9_1 :=
(
forall (coins_l: (@list Z)) (coins: Z) (coinsSize: Z) (amount: Z) (dp_l: (@list Z)) (res: Z)  (PreH1 : (res <= 0)) (PreH2 : (0 <= res)) (PreH3 : (res <= amount)) (PreH4 : (DpReachableTable coins_l dp_l (amount + 1 ) )) (PreH5 : (NoReachableAbove coins_l amount res )),
  (IntArray.full coins coinsSize coins_l )
  **  (IntArray.full ( &( "dp" ) ) (amount + 1 ) dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (amount + 1 ) 100001 )
|--
  “ (MaxReachableAmount coins_l amount res ) ”
  &&  (IntArray.full coins coinsSize coins_l )
  **  (IntArray.undef_full ( &( "dp" ) ) 100001 )
) \/
(
forall (coins_l: (@list Z)) (amount: Z) (dp_l: (@list Z)) (res: Z)  (PreH1 : (res <= 0)) (PreH2 : (0 <= res)) (PreH3 : (res <= amount)) (PreH4 : (DpReachableTable coins_l dp_l (amount + 1 ) )) (PreH5 : (NoReachableAbove coins_l amount res )),
  (IntArray.full ( &( "dp" ) ) (amount + 1 ) dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (amount + 1 ) 100001 )
|--
  “ (MaxReachableAmount coins_l amount res ) ”
  &&  (IntArray.undef_full ( &( "dp" ) ) 100001 )
).

Definition coinChange_entail_wit_9_1_split_goal_1 :=
forall (coins_l: (@list Z)) (amount: Z) (dp_l: (@list Z)) (res: Z)  (PreH1 : (res <= 0)) (PreH2 : (0 <= res)) (PreH3 : (res <= amount)) (PreH4 : (DpReachableTable coins_l dp_l (amount + 1 ) )) (PreH5 : (NoReachableAbove coins_l amount res )),
  (IntArray.full ( &( "dp" ) ) (amount + 1 ) dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (amount + 1 ) 100001 )
|--
  “ (MaxReachableAmount coins_l amount res ) ”
.

Definition coinChange_entail_wit_9_1_split_goal_spatial :=
forall (coins_l: (@list Z)) (amount: Z) (dp_l: (@list Z)) (res: Z)  (PreH1 : (res <= 0)) (PreH2 : (0 <= res)) (PreH3 : (res <= amount)) (PreH4 : (DpReachableTable coins_l dp_l (amount + 1 ) )) (PreH5 : (NoReachableAbove coins_l amount res )),
  (IntArray.full ( &( "dp" ) ) (amount + 1 ) dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (amount + 1 ) 100001 )
|--
  (IntArray.undef_full ( &( "dp" ) ) 100001 )
.

Definition coinChange_entail_wit_9_2 :=
(
forall (coins_l: (@list Z)) (coins: Z) (coinsSize: Z) (amount: Z) (dp_l: (@list Z)) (res: Z)  (PreH1 : ((Znth res dp_l 0) <> 0)) (PreH2 : (res > 0)) (PreH3 : (0 <= res)) (PreH4 : (res <= amount)) (PreH5 : (DpReachableTable coins_l dp_l (amount + 1 ) )) (PreH6 : (NoReachableAbove coins_l amount res )),
  (IntArray.full ( &( "dp" ) ) (amount + 1 ) dp_l )
  **  (IntArray.full coins coinsSize coins_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (amount + 1 ) 100001 )
|--
  “ (MaxReachableAmount coins_l amount res ) ”
  &&  (IntArray.full coins coinsSize coins_l )
  **  (IntArray.undef_full ( &( "dp" ) ) 100001 )
) \/
(
forall (coins_l: (@list Z)) (amount: Z) (dp_l: (@list Z)) (res: Z)  (PreH1 : ((Znth res dp_l 0) <> 0)) (PreH2 : (res > 0)) (PreH3 : (0 <= res)) (PreH4 : (res <= amount)) (PreH5 : (DpReachableTable coins_l dp_l (amount + 1 ) )) (PreH6 : (NoReachableAbove coins_l amount res )),
  (IntArray.full ( &( "dp" ) ) (amount + 1 ) dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (amount + 1 ) 100001 )
|--
  “ (MaxReachableAmount coins_l amount res ) ”
  &&  (IntArray.undef_full ( &( "dp" ) ) 100001 )
).

Definition coinChange_entail_wit_9_2_split_goal_1 :=
forall (coins_l: (@list Z)) (amount: Z) (dp_l: (@list Z)) (res: Z)  (PreH1 : ((Znth res dp_l 0) <> 0)) (PreH2 : (res > 0)) (PreH3 : (0 <= res)) (PreH4 : (res <= amount)) (PreH5 : (DpReachableTable coins_l dp_l (amount + 1 ) )) (PreH6 : (NoReachableAbove coins_l amount res )),
  (IntArray.full ( &( "dp" ) ) (amount + 1 ) dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (amount + 1 ) 100001 )
|--
  “ (MaxReachableAmount coins_l amount res ) ”
.

Definition coinChange_entail_wit_9_2_split_goal_spatial :=
forall (coins_l: (@list Z)) (amount: Z) (dp_l: (@list Z)) (res: Z)  (PreH1 : ((Znth res dp_l 0) <> 0)) (PreH2 : (res > 0)) (PreH3 : (0 <= res)) (PreH4 : (res <= amount)) (PreH5 : (DpReachableTable coins_l dp_l (amount + 1 ) )) (PreH6 : (NoReachableAbove coins_l amount res )),
  (IntArray.full ( &( "dp" ) ) (amount + 1 ) dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (amount + 1 ) 100001 )
|--
  (IntArray.undef_full ( &( "dp" ) ) 100001 )
.

Definition coinChange_return_wit_1 :=
forall (coins_l: (@list Z)) (coins: Z) (coinsSize: Z) (amount: Z) (res: Z)  (PreH1 : (MaxReachableAmount coins_l amount res )),
  (IntArray.full coins coinsSize coins_l )
|--
  “ (MaxReachableAmount coins_l amount res ) ”
  &&  (IntArray.full coins coinsSize coins_l )
.

Definition coinChange_partial_solve_wit_1 :=
forall (coins_l: (@list Z)) (coins: Z) (coinsSize: Z) (amount: Z)  (PreH1 : (0 <= coinsSize)) (PreH2 : (coinsSize <= 100000)) (PreH3 : (0 <= amount)) (PreH4 : (amount <= 100000)) (PreH5 : ((@Forall Z) (Z.le (1)) coins_l )) (PreH6 : ((@Forall Z) (Z.ge (INT_MAX)) coins_l )),
  (IntArray.undef_full ( &( "dp" ) ) 100001 )
  **  (IntArray.full coins coinsSize coins_l )
|--
  “ (0 <= coinsSize) ”
  &&  “ (coinsSize <= 100000) ”
  &&  “ (0 <= amount) ”
  &&  “ (amount <= 100000) ”
  &&  “ ((@Forall Z) (Z.le (1)) coins_l ) ”
  &&  “ ((@Forall Z) (Z.ge (INT_MAX)) coins_l ) ”
  &&  (((( &( "dp" ) ) + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ( &( "dp" ) ) 1 100001 )
  **  (IntArray.full coins coinsSize coins_l )
.

Definition coinChange_partial_solve_wit_2 :=
forall (coins_l: (@list Z)) (coins: Z) (coinsSize: Z) (amount: Z) (dp_l: (@list Z)) (j: Z)  (PreH1 : (j <= amount)) (PreH2 : (0 <= coinsSize)) (PreH3 : (coinsSize <= 100000)) (PreH4 : (amount <= 100000)) (PreH5 : (1 <= j)) (PreH6 : (j <= (amount + 1 ))) (PreH7 : ((@Forall Z) (Z.le (1)) coins_l )) (PreH8 : (DpPrefixZeroed dp_l j )),
  (IntArray.full coins coinsSize coins_l )
  **  (IntArray.seg ( &( "dp" ) ) 0 j dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) j (amount + 1 ) )
  **  (IntArray.undef_seg ( &( "dp" ) ) (amount + 1 ) 100001 )
|--
  “ (j <= amount) ”
  &&  “ (0 <= coinsSize) ”
  &&  “ (coinsSize <= 100000) ”
  &&  “ (amount <= 100000) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= (amount + 1 )) ”
  &&  “ ((@Forall Z) (Z.le (1)) coins_l ) ”
  &&  “ (DpPrefixZeroed dp_l j ) ”
  &&  (((( &( "dp" ) ) + (j * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ( &( "dp" ) ) (j + 1 ) (amount + 1 ) )
  **  (IntArray.full coins coinsSize coins_l )
  **  (IntArray.seg ( &( "dp" ) ) 0 j dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (amount + 1 ) 100001 )
.

Definition coinChange_partial_solve_wit_3 :=
forall (coins_l: (@list Z)) (coins: Z) (coinsSize: Z) (amount: Z) (dp_l: (@list Z)) (i: Z)  (PreH1 : (i < coinsSize)) (PreH2 : (coinsSize <= 100000)) (PreH3 : (0 <= amount)) (PreH4 : (amount <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i <= coinsSize)) (PreH7 : ((@Forall Z) (Z.le (1)) coins_l )) (PreH8 : (DpReachableTable ((@sublist Z) (0) (i) (coins_l)) dp_l (amount + 1 ) )),
  (IntArray.full coins coinsSize coins_l )
  **  (IntArray.full ( &( "dp" ) ) (amount + 1 ) dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (amount + 1 ) 100001 )
|--
  “ (i < coinsSize) ”
  &&  “ (coinsSize <= 100000) ”
  &&  “ (0 <= amount) ”
  &&  “ (amount <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= coinsSize) ”
  &&  “ ((@Forall Z) (Z.le (1)) coins_l ) ”
  &&  “ (DpReachableTable ((@sublist Z) (0) (i) (coins_l)) dp_l (amount + 1 ) ) ”
  &&  (((coins + (i * sizeof(INT)))) # Int  |-> (Znth i coins_l 0))
  **  (IntArray.missing_i coins i 0 coinsSize coins_l )
  **  (IntArray.full ( &( "dp" ) ) (amount + 1 ) dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (amount + 1 ) 100001 )
.

Definition coinChange_partial_solve_wit_4 :=
forall (coins_l: (@list Z)) (coins: Z) (coinsSize: Z) (amount: Z) (dp_l: (@list Z)) (i: Z) (coin: Z) (j: Z)  (PreH1 : (j <= amount)) (PreH2 : (coinsSize <= 100000)) (PreH3 : (amount <= 100000)) (PreH4 : (0 <= i)) (PreH5 : (i < coinsSize)) (PreH6 : ((@Forall Z) (Z.le (1)) coins_l )) (PreH7 : (coin = (Znth i coins_l 0))) (PreH8 : (1 <= coin)) (PreH9 : (coin <= amount)) (PreH10 : (coin <= j)) (PreH11 : (j <= (amount + 1 ))) (PreH12 : (DpCoinInnerProgress ((@sublist Z) (0) (i) (coins_l)) coin dp_l j amount )),
  (IntArray.full coins coinsSize coins_l )
  **  (IntArray.full ( &( "dp" ) ) (amount + 1 ) dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (amount + 1 ) 100001 )
|--
  “ (j <= amount) ”
  &&  “ (coinsSize <= 100000) ”
  &&  “ (amount <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < coinsSize) ”
  &&  “ ((@Forall Z) (Z.le (1)) coins_l ) ”
  &&  “ (coin = (Znth i coins_l 0)) ”
  &&  “ (1 <= coin) ”
  &&  “ (coin <= amount) ”
  &&  “ (coin <= j) ”
  &&  “ (j <= (amount + 1 )) ”
  &&  “ (DpCoinInnerProgress ((@sublist Z) (0) (i) (coins_l)) coin dp_l j amount ) ”
  &&  (((( &( "dp" ) ) + ((j - coin ) * sizeof(INT)))) # Int  |-> (Znth (j - coin ) dp_l 0))
  **  (IntArray.missing_i ( &( "dp" ) ) (j - coin ) 0 (amount + 1 ) dp_l )
  **  (IntArray.full coins coinsSize coins_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (amount + 1 ) 100001 )
.

Definition coinChange_partial_solve_wit_5 :=
forall (coins_l: (@list Z)) (coins: Z) (coinsSize: Z) (amount: Z) (dp_l: (@list Z)) (i: Z) (coin: Z) (j: Z)  (PreH1 : ((Znth (j - coin ) dp_l 0) <> 0)) (PreH2 : (j <= amount)) (PreH3 : (coinsSize <= 100000)) (PreH4 : (amount <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < coinsSize)) (PreH7 : ((@Forall Z) (Z.le (1)) coins_l )) (PreH8 : (coin = (Znth i coins_l 0))) (PreH9 : (1 <= coin)) (PreH10 : (coin <= amount)) (PreH11 : (coin <= j)) (PreH12 : (j <= (amount + 1 ))) (PreH13 : (DpCoinInnerProgress ((@sublist Z) (0) (i) (coins_l)) coin dp_l j amount )),
  (IntArray.full ( &( "dp" ) ) (amount + 1 ) dp_l )
  **  (IntArray.full coins coinsSize coins_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (amount + 1 ) 100001 )
|--
  “ ((Znth (j - coin ) dp_l 0) <> 0) ”
  &&  “ (j <= amount) ”
  &&  “ (coinsSize <= 100000) ”
  &&  “ (amount <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < coinsSize) ”
  &&  “ ((@Forall Z) (Z.le (1)) coins_l ) ”
  &&  “ (coin = (Znth i coins_l 0)) ”
  &&  “ (1 <= coin) ”
  &&  “ (coin <= amount) ”
  &&  “ (coin <= j) ”
  &&  “ (j <= (amount + 1 )) ”
  &&  “ (DpCoinInnerProgress ((@sublist Z) (0) (i) (coins_l)) coin dp_l j amount ) ”
  &&  (((( &( "dp" ) ) + (j * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "dp" ) ) j 0 (amount + 1 ) dp_l )
  **  (IntArray.full coins coinsSize coins_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (amount + 1 ) 100001 )
.

Definition coinChange_partial_solve_wit_6 :=
forall (coins_l: (@list Z)) (coins: Z) (coinsSize: Z) (amount: Z) (dp_l: (@list Z)) (res: Z)  (PreH1 : (res > 0)) (PreH2 : (0 <= res)) (PreH3 : (res <= amount)) (PreH4 : (DpReachableTable coins_l dp_l (amount + 1 ) )) (PreH5 : (NoReachableAbove coins_l amount res )),
  (IntArray.full coins coinsSize coins_l )
  **  (IntArray.full ( &( "dp" ) ) (amount + 1 ) dp_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (amount + 1 ) 100001 )
|--
  “ (res > 0) ”
  &&  “ (0 <= res) ”
  &&  “ (res <= amount) ”
  &&  “ (DpReachableTable coins_l dp_l (amount + 1 ) ) ”
  &&  “ (NoReachableAbove coins_l amount res ) ”
  &&  (((( &( "dp" ) ) + (res * sizeof(INT)))) # Int  |-> (Znth res dp_l 0))
  **  (IntArray.missing_i ( &( "dp" ) ) res 0 (amount + 1 ) dp_l )
  **  (IntArray.full coins coinsSize coins_l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (amount + 1 ) 100001 )
.

Module Type VC_Correct.


Axiom proof_of_coinChange_safety_wit_1 : coinChange_safety_wit_1.
Axiom proof_of_coinChange_safety_wit_2 : coinChange_safety_wit_2.
Axiom proof_of_coinChange_safety_wit_3 : coinChange_safety_wit_3.
Axiom proof_of_coinChange_safety_wit_4 : coinChange_safety_wit_4.
Axiom proof_of_coinChange_safety_wit_5 : coinChange_safety_wit_5.
Axiom proof_of_coinChange_safety_wit_6 : coinChange_safety_wit_6.
Axiom proof_of_coinChange_safety_wit_7 : coinChange_safety_wit_7.
Axiom proof_of_coinChange_safety_wit_8 : coinChange_safety_wit_8.
Axiom proof_of_coinChange_safety_wit_9 : coinChange_safety_wit_9.
Axiom proof_of_coinChange_safety_wit_10 : coinChange_safety_wit_10.
Axiom proof_of_coinChange_safety_wit_11 : coinChange_safety_wit_11.
Axiom proof_of_coinChange_safety_wit_12 : coinChange_safety_wit_12.
Axiom proof_of_coinChange_safety_wit_13 : coinChange_safety_wit_13.
Axiom proof_of_coinChange_safety_wit_14 : coinChange_safety_wit_14.
Axiom proof_of_coinChange_safety_wit_15 : coinChange_safety_wit_15.
Axiom proof_of_coinChange_safety_wit_16 : coinChange_safety_wit_16.
Axiom proof_of_coinChange_safety_wit_17 : coinChange_safety_wit_17.
Axiom proof_of_coinChange_safety_wit_18 : coinChange_safety_wit_18.
Axiom proof_of_coinChange_safety_wit_19 : coinChange_safety_wit_19.
Axiom proof_of_coinChange_safety_wit_20 : coinChange_safety_wit_20.
Axiom proof_of_coinChange_safety_wit_21 : coinChange_safety_wit_21.
Axiom proof_of_coinChange_safety_wit_22 : coinChange_safety_wit_22.
Axiom proof_of_coinChange_entail_wit_1 : coinChange_entail_wit_1.
Axiom proof_of_coinChange_entail_wit_2 : coinChange_entail_wit_2.
Axiom proof_of_coinChange_entail_wit_3 : coinChange_entail_wit_3.
Axiom proof_of_coinChange_entail_wit_4 : coinChange_entail_wit_4.
Axiom proof_of_coinChange_entail_wit_5_1 : coinChange_entail_wit_5_1.
Axiom proof_of_coinChange_entail_wit_5_2 : coinChange_entail_wit_5_2.
Axiom proof_of_coinChange_entail_wit_6_1 : coinChange_entail_wit_6_1.
Axiom proof_of_coinChange_entail_wit_6_2 : coinChange_entail_wit_6_2.
Axiom proof_of_coinChange_entail_wit_7 : coinChange_entail_wit_7.
Axiom proof_of_coinChange_entail_wit_8 : coinChange_entail_wit_8.
Axiom proof_of_coinChange_entail_wit_9_1 : coinChange_entail_wit_9_1.
Axiom proof_of_coinChange_entail_wit_9_2 : coinChange_entail_wit_9_2.
Axiom proof_of_coinChange_return_wit_1 : coinChange_return_wit_1.
Axiom proof_of_coinChange_partial_solve_wit_1 : coinChange_partial_solve_wit_1.
Axiom proof_of_coinChange_partial_solve_wit_2 : coinChange_partial_solve_wit_2.
Axiom proof_of_coinChange_partial_solve_wit_3 : coinChange_partial_solve_wit_3.
Axiom proof_of_coinChange_partial_solve_wit_4 : coinChange_partial_solve_wit_4.
Axiom proof_of_coinChange_partial_solve_wit_5 : coinChange_partial_solve_wit_5.
Axiom proof_of_coinChange_partial_solve_wit_6 : coinChange_partial_solve_wit_6.

End VC_Correct.
