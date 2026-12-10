From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_lib.
Local Open Scope sac.

(*----- Function P2822_prepare -----*)

Definition P2822_prepare_safety_wit_1 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z)  (PreH1 : (0 <= limit)) (PreH2 : (limit <= 2000)) (PreH3 : (2 <= k)) (PreH4 : (k <= 21)),
  ((( &( "width" ) )) # Int  |->_)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  (IntArray.full_shape choose_mod ((limit + 1 ) * (limit + 1 ) ) )
  **  (IntArray.full_shape prefix ((limit + 1 ) * (limit + 1 ) ) )
|--
  “ ((limit + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (limit + 1 )) ”
.

Definition P2822_prepare_safety_wit_2 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z)  (PreH1 : (0 <= limit)) (PreH2 : (limit <= 2000)) (PreH3 : (2 <= k)) (PreH4 : (k <= 21)),
  ((( &( "width" ) )) # Int  |->_)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  (IntArray.full_shape choose_mod ((limit + 1 ) * (limit + 1 ) ) )
  **  (IntArray.full_shape prefix ((limit + 1 ) * (limit + 1 ) ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P2822_prepare_safety_wit_3 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z)  (PreH1 : (0 <= limit)) (PreH2 : (limit <= 2000)) (PreH3 : (2 <= k)) (PreH4 : (k <= 21)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "width" ) )) # Int  |-> (limit + 1 ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  (IntArray.full_shape choose_mod ((limit + 1 ) * (limit + 1 ) ) )
  **  (IntArray.full_shape prefix ((limit + 1 ) * (limit + 1 ) ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition P2822_prepare_safety_wit_4 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z)  (PreH1 : (i <= limit)) (PreH2 : (0 <= limit)) (PreH3 : (limit <= 2000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 21)) (PreH6 : (width = (limit + 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i <= width)) (PreH9 : (0 <= (i * width ))) (PreH10 : ((i * width ) <= (width * width ))) (PreH11 : (PascalPrefixTable limit k (i * width ) coeff counts )),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full choose_mod (width * width ) coeff )
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition P2822_prepare_safety_wit_5 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <= limit)) (PreH2 : (0 <= limit)) (PreH3 : (limit <= 2000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 21)) (PreH6 : (width = (limit + 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i <= limit)) (PreH9 : (0 <= j)) (PreH10 : (j <= width)) (PreH11 : (0 <= ((i * width ) + j ))) (PreH12 : (((i * width ) + j ) <= (width * width ))) (PreH13 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH14 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH15 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH16 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH17 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((( &( "index" ) )) # Int  |->_)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full choose_mod (width * width ) coeff )
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ (((i * width ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i * width ) + j )) ”
.

Definition P2822_prepare_safety_wit_6 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <= limit)) (PreH2 : (0 <= limit)) (PreH3 : (limit <= 2000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 21)) (PreH6 : (width = (limit + 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i <= limit)) (PreH9 : (0 <= j)) (PreH10 : (j <= width)) (PreH11 : (0 <= ((i * width ) + j ))) (PreH12 : (((i * width ) + j ) <= (width * width ))) (PreH13 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH14 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH15 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH16 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH17 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((( &( "index" ) )) # Int  |->_)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full choose_mod (width * width ) coeff )
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ ((i * width ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i * width )) ”
.

Definition P2822_prepare_safety_wit_7 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <= limit)) (PreH2 : (0 <= limit)) (PreH3 : (limit <= 2000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 21)) (PreH6 : (width = (limit + 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i <= limit)) (PreH9 : (0 <= j)) (PreH10 : (j <= width)) (PreH11 : (0 <= ((i * width ) + j ))) (PreH12 : (((i * width ) + j ) <= (width * width ))) (PreH13 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH14 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH15 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH16 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH17 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((( &( "value" ) )) # Int  |->_)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full choose_mod (width * width ) coeff )
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition P2822_prepare_safety_wit_8 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <= i)) (PreH2 : (j <= limit)) (PreH3 : (0 <= limit)) (PreH4 : (limit <= 2000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 21)) (PreH7 : (width = (limit + 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i <= limit)) (PreH10 : (0 <= j)) (PreH11 : (j <= width)) (PreH12 : (0 <= ((i * width ) + j ))) (PreH13 : (((i * width ) + j ) <= (width * width ))) (PreH14 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH15 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH16 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH17 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH18 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full choose_mod (width * width ) coeff )
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition P2822_prepare_safety_wit_9 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j = 0)) (PreH2 : (j <= i)) (PreH3 : (j <= limit)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 2000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 21)) (PreH8 : (width = (limit + 1 ))) (PreH9 : (0 <= i)) (PreH10 : (i <= limit)) (PreH11 : (0 <= j)) (PreH12 : (j <= width)) (PreH13 : (0 <= ((i * width ) + j ))) (PreH14 : (((i * width ) + j ) <= (width * width ))) (PreH15 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH16 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH17 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH18 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH19 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full choose_mod (width * width ) coeff )
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P2822_prepare_safety_wit_10 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j = i)) (PreH2 : (j <> 0)) (PreH3 : (j <= i)) (PreH4 : (j <= limit)) (PreH5 : (0 <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1 ))) (PreH10 : (0 <= i)) (PreH11 : (i <= limit)) (PreH12 : (0 <= j)) (PreH13 : (j <= width)) (PreH14 : (0 <= ((i * width ) + j ))) (PreH15 : (((i * width ) + j ) <= (width * width ))) (PreH16 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH17 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH18 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH19 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full choose_mod (width * width ) coeff )
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P2822_prepare_safety_wit_11 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <> i)) (PreH2 : (j <> 0)) (PreH3 : (j <= i)) (PreH4 : (j <= limit)) (PreH5 : (0 <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1 ))) (PreH10 : (0 <= i)) (PreH11 : (i <= limit)) (PreH12 : (0 <= j)) (PreH13 : (j <= width)) (PreH14 : (0 <= ((i * width ) + j ))) (PreH15 : (((i * width ) + j ) <= (width * width ))) (PreH16 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH17 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH18 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH19 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full choose_mod (width * width ) coeff )
  **  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) <> (INT_MIN)) \/ (k <> (-1))) ”
  &&  “ (k <> 0) ”
.

Definition P2822_prepare_safety_wit_12 :=
(
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <> i)) (PreH2 : (j <> 0)) (PreH3 : (j <= i)) (PreH4 : (j <= limit)) (PreH5 : (0 <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1 ))) (PreH10 : (0 <= i)) (PreH11 : (i <= limit)) (PreH12 : (0 <= j)) (PreH13 : (j <= width)) (PreH14 : (0 <= ((i * width ) + j ))) (PreH15 : (((i * width ) + j ) <= (width * width ))) (PreH16 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH17 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH18 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH19 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full choose_mod (width * width ) coeff )
  **  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) )) ”
) \/
(
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <> i)) (PreH2 : (j <> 0)) (PreH3 : (j <= i)) (PreH4 : (j <= limit)) (PreH5 : (0 <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1 ))) (PreH10 : (0 <= i)) (PreH11 : (i <= limit)) (PreH12 : (0 <= j)) (PreH13 : (j <= width)) (PreH14 : (0 <= ((i * width ) + j ))) (PreH15 : (((i * width ) + j ) <= (width * width ))) (PreH16 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH17 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH18 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH19 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full choose_mod (width * width ) coeff )
  **  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) )) ”
).

Definition P2822_prepare_safety_wit_12_split_goal_1 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <> i)) (PreH2 : (j <> 0)) (PreH3 : (j <= i)) (PreH4 : (j <= limit)) (PreH5 : (0 <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1 ))) (PreH10 : (0 <= i)) (PreH11 : (i <= limit)) (PreH12 : (0 <= j)) (PreH13 : (j <= width)) (PreH14 : (0 <= ((i * width ) + j ))) (PreH15 : (((i * width ) + j ) <= (width * width ))) (PreH16 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH17 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH18 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH19 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full choose_mod (width * width ) coeff )
  **  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) <= INT_MAX) ”
.

Definition P2822_prepare_safety_wit_12_split_goal_2 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <> i)) (PreH2 : (j <> 0)) (PreH3 : (j <= i)) (PreH4 : (j <= limit)) (PreH5 : (0 <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1 ))) (PreH10 : (0 <= i)) (PreH11 : (i <= limit)) (PreH12 : (0 <= j)) (PreH13 : (j <= width)) (PreH14 : (0 <= ((i * width ) + j ))) (PreH15 : (((i * width ) + j ) <= (width * width ))) (PreH16 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH17 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH18 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH19 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full choose_mod (width * width ) coeff )
  **  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ ((INT_MIN) <= ((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) )) ”
.

Definition P2822_prepare_safety_wit_13 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <> i)) (PreH2 : (j <> 0)) (PreH3 : (j <= i)) (PreH4 : (j <= limit)) (PreH5 : (0 <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1 ))) (PreH10 : (0 <= i)) (PreH11 : (i <= limit)) (PreH12 : (0 <= j)) (PreH13 : (j <= width)) (PreH14 : (0 <= ((i * width ) + j ))) (PreH15 : (((i * width ) + j ) <= (width * width ))) (PreH16 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH17 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH18 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH19 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full choose_mod (width * width ) coeff )
  **  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ ((((i - 1 ) * width ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((i - 1 ) * width ) + j )) ”
.

Definition P2822_prepare_safety_wit_14 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <> i)) (PreH2 : (j <> 0)) (PreH3 : (j <= i)) (PreH4 : (j <= limit)) (PreH5 : (0 <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1 ))) (PreH10 : (0 <= i)) (PreH11 : (i <= limit)) (PreH12 : (0 <= j)) (PreH13 : (j <= width)) (PreH14 : (0 <= ((i * width ) + j ))) (PreH15 : (((i * width ) + j ) <= (width * width ))) (PreH16 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH17 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH18 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH19 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full choose_mod (width * width ) coeff )
  **  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ (((i - 1 ) * width ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i - 1 ) * width )) ”
.

Definition P2822_prepare_safety_wit_15 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <> i)) (PreH2 : (j <> 0)) (PreH3 : (j <= i)) (PreH4 : (j <= limit)) (PreH5 : (0 <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1 ))) (PreH10 : (0 <= i)) (PreH11 : (i <= limit)) (PreH12 : (0 <= j)) (PreH13 : (j <= width)) (PreH14 : (0 <= ((i * width ) + j ))) (PreH15 : (((i * width ) + j ) <= (width * width ))) (PreH16 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH17 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH18 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH19 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full choose_mod (width * width ) coeff )
  **  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition P2822_prepare_safety_wit_16 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <> i)) (PreH2 : (j <> 0)) (PreH3 : (j <= i)) (PreH4 : (j <= limit)) (PreH5 : (0 <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1 ))) (PreH10 : (0 <= i)) (PreH11 : (i <= limit)) (PreH12 : (0 <= j)) (PreH13 : (j <= width)) (PreH14 : (0 <= ((i * width ) + j ))) (PreH15 : (((i * width ) + j ) <= (width * width ))) (PreH16 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH17 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH18 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH19 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full choose_mod (width * width ) coeff )
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ (((((i - 1 ) * width ) + j ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((i - 1 ) * width ) + j ) - 1 )) ”
.

Definition P2822_prepare_safety_wit_17 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <> i)) (PreH2 : (j <> 0)) (PreH3 : (j <= i)) (PreH4 : (j <= limit)) (PreH5 : (0 <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1 ))) (PreH10 : (0 <= i)) (PreH11 : (i <= limit)) (PreH12 : (0 <= j)) (PreH13 : (j <= width)) (PreH14 : (0 <= ((i * width ) + j ))) (PreH15 : (((i * width ) + j ) <= (width * width ))) (PreH16 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH17 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH18 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH19 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full choose_mod (width * width ) coeff )
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ ((((i - 1 ) * width ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((i - 1 ) * width ) + j )) ”
.

Definition P2822_prepare_safety_wit_18 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <> i)) (PreH2 : (j <> 0)) (PreH3 : (j <= i)) (PreH4 : (j <= limit)) (PreH5 : (0 <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1 ))) (PreH10 : (0 <= i)) (PreH11 : (i <= limit)) (PreH12 : (0 <= j)) (PreH13 : (j <= width)) (PreH14 : (0 <= ((i * width ) + j ))) (PreH15 : (((i * width ) + j ) <= (width * width ))) (PreH16 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH17 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH18 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH19 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full choose_mod (width * width ) coeff )
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ (((i - 1 ) * width ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i - 1 ) * width )) ”
.

Definition P2822_prepare_safety_wit_19 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <> i)) (PreH2 : (j <> 0)) (PreH3 : (j <= i)) (PreH4 : (j <= limit)) (PreH5 : (0 <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1 ))) (PreH10 : (0 <= i)) (PreH11 : (i <= limit)) (PreH12 : (0 <= j)) (PreH13 : (j <= width)) (PreH14 : (0 <= ((i * width ) + j ))) (PreH15 : (((i * width ) + j ) <= (width * width ))) (PreH16 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH17 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH18 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH19 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full choose_mod (width * width ) coeff )
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition P2822_prepare_safety_wit_20 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <> i)) (PreH2 : (j <> 0)) (PreH3 : (j <= i)) (PreH4 : (j <= limit)) (PreH5 : (0 <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1 ))) (PreH10 : (0 <= i)) (PreH11 : (i <= limit)) (PreH12 : (0 <= j)) (PreH13 : (j <= width)) (PreH14 : (0 <= ((i * width ) + j ))) (PreH15 : (((i * width ) + j ) <= (width * width ))) (PreH16 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH17 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH18 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH19 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full choose_mod (width * width ) coeff )
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P2822_prepare_safety_wit_21 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <> i)) (PreH2 : (j <> 0)) (PreH3 : (j <= i)) (PreH4 : (j <= limit)) (PreH5 : (0 <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1 ))) (PreH10 : (0 <= i)) (PreH11 : (i <= limit)) (PreH12 : (0 <= j)) (PreH13 : (j <= width)) (PreH14 : (0 <= ((i * width ) + j ))) (PreH15 : (((i * width ) + j ) <= (width * width ))) (PreH16 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH17 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH18 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH19 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full choose_mod (width * width ) coeff )
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P2822_prepare_safety_wit_22 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <> i)) (PreH2 : (j <> 0)) (PreH3 : (j <= i)) (PreH4 : (j <= limit)) (PreH5 : (0 <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1 ))) (PreH10 : (0 <= i)) (PreH11 : (i <= limit)) (PreH12 : (0 <= j)) (PreH13 : (j <= width)) (PreH14 : (0 <= ((i * width ) + j ))) (PreH15 : (((i * width ) + j ) <= (width * width ))) (PreH16 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH17 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH18 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH19 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full choose_mod (width * width ) coeff )
  **  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P2822_prepare_safety_wit_23 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j = 0)) (PreH2 : (j <= i)) (PreH3 : (j <= limit)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 2000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 21)) (PreH8 : (width = (limit + 1 ))) (PreH9 : (0 <= i)) (PreH10 : (i <= limit)) (PreH11 : (0 <= j)) (PreH12 : (j <= width)) (PreH13 : (0 <= ((i * width ) + j ))) (PreH14 : (((i * width ) + j ) <= (width * width ))) (PreH15 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH16 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH17 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH18 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH19 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((( &( "count" ) )) # Int  |->_)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 1)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition P2822_prepare_safety_wit_24 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j = i)) (PreH2 : (j <> 0)) (PreH3 : (j <= i)) (PreH4 : (j <= limit)) (PreH5 : (0 <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1 ))) (PreH10 : (0 <= i)) (PreH11 : (i <= limit)) (PreH12 : (0 <= j)) (PreH13 : (j <= width)) (PreH14 : (0 <= ((i * width ) + j ))) (PreH15 : (((i * width ) + j ) <= (width * width ))) (PreH16 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH17 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH18 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH19 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((( &( "count" ) )) # Int  |->_)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 1)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition P2822_prepare_safety_wit_25 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <> i)) (PreH2 : (j <> 0)) (PreH3 : (j <= i)) (PreH4 : (j <= limit)) (PreH5 : (0 <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1 ))) (PreH10 : (0 <= i)) (PreH11 : (i <= limit)) (PreH12 : (0 <= j)) (PreH13 : (j <= width)) (PreH14 : (0 <= ((i * width ) + j ))) (PreH15 : (((i * width ) + j ) <= (width * width ))) (PreH16 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH17 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH18 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH19 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((( &( "count" ) )) # Int  |->_)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition P2822_prepare_safety_wit_26 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > i)) (PreH2 : (j <= limit)) (PreH3 : (0 <= limit)) (PreH4 : (limit <= 2000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 21)) (PreH7 : (width = (limit + 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i <= limit)) (PreH10 : (0 <= j)) (PreH11 : (j <= width)) (PreH12 : (0 <= ((i * width ) + j ))) (PreH13 : (((i * width ) + j ) <= (width * width ))) (PreH14 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH15 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH16 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH17 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH18 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((( &( "count" ) )) # Int  |->_)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition P2822_prepare_safety_wit_27 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > i)) (PreH2 : (j = 0)) (PreH3 : (j <= i)) (PreH4 : (j <= limit)) (PreH5 : (0 <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1 ))) (PreH10 : (0 <= i)) (PreH11 : (i <= limit)) (PreH12 : (0 <= j)) (PreH13 : (j <= width)) (PreH14 : (0 <= ((i * width ) + j ))) (PreH15 : (((i * width ) + j ) <= (width * width ))) (PreH16 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH17 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH18 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH19 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((( &( "count" ) )) # Int  |-> 0)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 1)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ False ”
.

Definition P2822_prepare_safety_wit_28 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > i)) (PreH2 : (j = i)) (PreH3 : (j <> 0)) (PreH4 : (j <= i)) (PreH5 : (j <= limit)) (PreH6 : (0 <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1 ))) (PreH11 : (0 <= i)) (PreH12 : (i <= limit)) (PreH13 : (0 <= j)) (PreH14 : (j <= width)) (PreH15 : (0 <= ((i * width ) + j ))) (PreH16 : (((i * width ) + j ) <= (width * width ))) (PreH17 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH18 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH19 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH21 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((( &( "count" ) )) # Int  |-> 0)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 1)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ False ”
.

Definition P2822_prepare_safety_wit_29 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > i)) (PreH2 : (j <> i)) (PreH3 : (j <> 0)) (PreH4 : (j <= i)) (PreH5 : (j <= limit)) (PreH6 : (0 <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1 ))) (PreH11 : (0 <= i)) (PreH12 : (i <= limit)) (PreH13 : (0 <= j)) (PreH14 : (j <= width)) (PreH15 : (0 <= ((i * width ) + j ))) (PreH16 : (((i * width ) + j ) <= (width * width ))) (PreH17 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH18 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH19 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH21 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((( &( "count" ) )) # Int  |-> 0)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ False ”
.

Definition P2822_prepare_safety_wit_30 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <= i)) (PreH2 : (j > i)) (PreH3 : (j <= limit)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 2000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 21)) (PreH8 : (width = (limit + 1 ))) (PreH9 : (0 <= i)) (PreH10 : (i <= limit)) (PreH11 : (0 <= j)) (PreH12 : (j <= width)) (PreH13 : (0 <= ((i * width ) + j ))) (PreH14 : (((i * width ) + j ) <= (width * width ))) (PreH15 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH16 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH17 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH18 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH19 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((( &( "count" ) )) # Int  |-> 0)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ False ”
.

Definition P2822_prepare_safety_wit_31 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <= i)) (PreH2 : (j <> i)) (PreH3 : (j <> 0)) (PreH4 : (j <= i)) (PreH5 : (j <= limit)) (PreH6 : (0 <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1 ))) (PreH11 : (0 <= i)) (PreH12 : (i <= limit)) (PreH13 : (0 <= j)) (PreH14 : (j <= width)) (PreH15 : (0 <= ((i * width ) + j ))) (PreH16 : (((i * width ) + j ) <= (width * width ))) (PreH17 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH18 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH19 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH21 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((( &( "count" ) )) # Int  |-> 0)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition P2822_prepare_safety_wit_32 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <= i)) (PreH2 : (j = i)) (PreH3 : (j <> 0)) (PreH4 : (j <= i)) (PreH5 : (j <= limit)) (PreH6 : (0 <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1 ))) (PreH11 : (0 <= i)) (PreH12 : (i <= limit)) (PreH13 : (0 <= j)) (PreH14 : (j <= width)) (PreH15 : (0 <= ((i * width ) + j ))) (PreH16 : (((i * width ) + j ) <= (width * width ))) (PreH17 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH18 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH19 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH21 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((( &( "count" ) )) # Int  |-> 0)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 1)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition P2822_prepare_safety_wit_33 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <= i)) (PreH2 : (j = 0)) (PreH3 : (j <= i)) (PreH4 : (j <= limit)) (PreH5 : (0 <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1 ))) (PreH10 : (0 <= i)) (PreH11 : (i <= limit)) (PreH12 : (0 <= j)) (PreH13 : (j <= width)) (PreH14 : (0 <= ((i * width ) + j ))) (PreH15 : (((i * width ) + j ) <= (width * width ))) (PreH16 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH17 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH18 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH19 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((( &( "count" ) )) # Int  |-> 0)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 1)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition P2822_prepare_safety_wit_34 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) = 0)) (PreH2 : (j <= i)) (PreH3 : (j <> i)) (PreH4 : (j <> 0)) (PreH5 : (j <= i)) (PreH6 : (j <= limit)) (PreH7 : (0 <= limit)) (PreH8 : (limit <= 2000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 21)) (PreH11 : (width = (limit + 1 ))) (PreH12 : (0 <= i)) (PreH13 : (i <= limit)) (PreH14 : (0 <= j)) (PreH15 : (j <= width)) (PreH16 : (0 <= ((i * width ) + j ))) (PreH17 : (((i * width ) + j ) <= (width * width ))) (PreH18 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH19 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH20 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH21 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((( &( "count" ) )) # Int  |-> 0)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P2822_prepare_safety_wit_35 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) = 0)) (PreH2 : (j <= i)) (PreH3 : (j <> i)) (PreH4 : (j <> 0)) (PreH5 : (j <= i)) (PreH6 : (j <= limit)) (PreH7 : (0 <= limit)) (PreH8 : (limit <= 2000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 21)) (PreH11 : (width = (limit + 1 ))) (PreH12 : (0 <= i)) (PreH13 : (i <= limit)) (PreH14 : (0 <= j)) (PreH15 : (j <= width)) (PreH16 : (0 <= ((i * width ) + j ))) (PreH17 : (((i * width ) + j ) <= (width * width ))) (PreH18 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH19 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH20 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH21 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((( &( "count" ) )) # Int  |-> 1)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition P2822_prepare_safety_wit_36 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > i)) (PreH2 : (j > i)) (PreH3 : (j <= limit)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 2000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 21)) (PreH8 : (width = (limit + 1 ))) (PreH9 : (0 <= i)) (PreH10 : (i <= limit)) (PreH11 : (0 <= j)) (PreH12 : (j <= width)) (PreH13 : (0 <= ((i * width ) + j ))) (PreH14 : (((i * width ) + j ) <= (width * width ))) (PreH15 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH16 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH17 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH18 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH19 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((( &( "count" ) )) # Int  |-> 0)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition P2822_prepare_safety_wit_37 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <= i)) (PreH2 : (j = 0)) (PreH3 : (j <= i)) (PreH4 : (j <= limit)) (PreH5 : (0 <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1 ))) (PreH10 : (0 <= i)) (PreH11 : (i <= limit)) (PreH12 : (0 <= j)) (PreH13 : (j <= width)) (PreH14 : (0 <= ((i * width ) + j ))) (PreH15 : (((i * width ) + j ) <= (width * width ))) (PreH16 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH17 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH18 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH19 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((( &( "count" ) )) # Int  |-> 0)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 1)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition P2822_prepare_safety_wit_38 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <= i)) (PreH2 : (j = i)) (PreH3 : (j <> 0)) (PreH4 : (j <= i)) (PreH5 : (j <= limit)) (PreH6 : (0 <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1 ))) (PreH11 : (0 <= i)) (PreH12 : (i <= limit)) (PreH13 : (0 <= j)) (PreH14 : (j <= width)) (PreH15 : (0 <= ((i * width ) + j ))) (PreH16 : (((i * width ) + j ) <= (width * width ))) (PreH17 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH18 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH19 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH21 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((( &( "count" ) )) # Int  |-> 0)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 1)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition P2822_prepare_safety_wit_39 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) <> 0)) (PreH2 : (j <= i)) (PreH3 : (j <> i)) (PreH4 : (j <> 0)) (PreH5 : (j <= i)) (PreH6 : (j <= limit)) (PreH7 : (0 <= limit)) (PreH8 : (limit <= 2000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 21)) (PreH11 : (width = (limit + 1 ))) (PreH12 : (0 <= i)) (PreH13 : (i <= limit)) (PreH14 : (0 <= j)) (PreH15 : (j <= width)) (PreH16 : (0 <= ((i * width ) + j ))) (PreH17 : (((i * width ) + j ) <= (width * width ))) (PreH18 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH19 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH20 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH21 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((( &( "count" ) )) # Int  |-> 0)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition P2822_prepare_safety_wit_40 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i <= 0)) (PreH2 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) = 0)) (PreH3 : (j <= i)) (PreH4 : (j <> i)) (PreH5 : (j <> 0)) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : (0 <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i <= limit)) (PreH15 : (0 <= j)) (PreH16 : (j <= width)) (PreH17 : (0 <= ((i * width ) + j ))) (PreH18 : (((i * width ) + j ) <= (width * width ))) (PreH19 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH20 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH21 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((( &( "count" ) )) # Int  |-> 1)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ False ”
.

Definition P2822_prepare_safety_wit_41 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i <= 0)) (PreH2 : (j <= i)) (PreH3 : (j = i)) (PreH4 : (j <> 0)) (PreH5 : (j <= i)) (PreH6 : (j <= limit)) (PreH7 : (0 <= limit)) (PreH8 : (limit <= 2000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 21)) (PreH11 : (width = (limit + 1 ))) (PreH12 : (0 <= i)) (PreH13 : (i <= limit)) (PreH14 : (0 <= j)) (PreH15 : (j <= width)) (PreH16 : (0 <= ((i * width ) + j ))) (PreH17 : (((i * width ) + j ) <= (width * width ))) (PreH18 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH19 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH20 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH21 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((( &( "count" ) )) # Int  |-> 0)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 1)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ False ”
.

Definition P2822_prepare_safety_wit_42 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i <= 0)) (PreH2 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) <> 0)) (PreH3 : (j <= i)) (PreH4 : (j <> i)) (PreH5 : (j <> 0)) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : (0 <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i <= limit)) (PreH15 : (0 <= j)) (PreH16 : (j <= width)) (PreH17 : (0 <= ((i * width ) + j ))) (PreH18 : (((i * width ) + j ) <= (width * width ))) (PreH19 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH20 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH21 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((( &( "count" ) )) # Int  |-> 0)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ False ”
.

Definition P2822_prepare_safety_wit_43 :=
(
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i > 0)) (PreH2 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) = 0)) (PreH3 : (j <= i)) (PreH4 : (j <> i)) (PreH5 : (j <> 0)) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : (0 <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i <= limit)) (PreH15 : (0 <= j)) (PreH16 : (j <= width)) (PreH17 : (0 <= ((i * width ) + j ))) (PreH18 : (((i * width ) + j ) <= (width * width ))) (PreH19 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH20 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH21 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> 1)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((1 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (1 + (Znth (((i - 1 ) * width ) + j ) counts 0) )) ”
) \/
(
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i > 0)) (PreH2 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) = 0)) (PreH3 : (j <= i)) (PreH4 : (j <> i)) (PreH5 : (j <> 0)) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : (0 <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i <= limit)) (PreH15 : (0 <= j)) (PreH16 : (j <= width)) (PreH17 : (0 <= ((i * width ) + j ))) (PreH18 : (((i * width ) + j ) <= (width * width ))) (PreH19 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH20 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH21 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> 1)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((1 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (1 + (Znth (((i - 1 ) * width ) + j ) counts 0) )) ”
).

Definition P2822_prepare_safety_wit_43_split_goal_1 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i > 0)) (PreH2 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) = 0)) (PreH3 : (j <= i)) (PreH4 : (j <> i)) (PreH5 : (j <> 0)) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : (0 <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i <= limit)) (PreH15 : (0 <= j)) (PreH16 : (j <= width)) (PreH17 : (0 <= ((i * width ) + j ))) (PreH18 : (((i * width ) + j ) <= (width * width ))) (PreH19 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH20 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH21 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> 1)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((1 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) <= INT_MAX) ”
.

Definition P2822_prepare_safety_wit_43_split_goal_2 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i > 0)) (PreH2 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) = 0)) (PreH3 : (j <= i)) (PreH4 : (j <> i)) (PreH5 : (j <> 0)) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : (0 <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i <= limit)) (PreH15 : (0 <= j)) (PreH16 : (j <= width)) (PreH17 : (0 <= ((i * width ) + j ))) (PreH18 : (((i * width ) + j ) <= (width * width ))) (PreH19 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH20 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH21 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> 1)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((INT_MIN) <= (1 + (Znth (((i - 1 ) * width ) + j ) counts 0) )) ”
.

Definition P2822_prepare_safety_wit_44 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i > 0)) (PreH2 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) = 0)) (PreH3 : (j <= i)) (PreH4 : (j <> i)) (PreH5 : (j <> 0)) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : (0 <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i <= limit)) (PreH15 : (0 <= j)) (PreH16 : (j <= width)) (PreH17 : (0 <= ((i * width ) + j ))) (PreH18 : (((i * width ) + j ) <= (width * width ))) (PreH19 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH20 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH21 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((( &( "count" ) )) # Int  |-> 1)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ ((((i - 1 ) * width ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((i - 1 ) * width ) + j )) ”
.

Definition P2822_prepare_safety_wit_45 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i > 0)) (PreH2 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) = 0)) (PreH3 : (j <= i)) (PreH4 : (j <> i)) (PreH5 : (j <> 0)) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : (0 <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i <= limit)) (PreH15 : (0 <= j)) (PreH16 : (j <= width)) (PreH17 : (0 <= ((i * width ) + j ))) (PreH18 : (((i * width ) + j ) <= (width * width ))) (PreH19 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH20 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH21 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((( &( "count" ) )) # Int  |-> 1)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ (((i - 1 ) * width ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i - 1 ) * width )) ”
.

Definition P2822_prepare_safety_wit_46 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i > 0)) (PreH2 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) = 0)) (PreH3 : (j <= i)) (PreH4 : (j <> i)) (PreH5 : (j <> 0)) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : (0 <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i <= limit)) (PreH15 : (0 <= j)) (PreH16 : (j <= width)) (PreH17 : (0 <= ((i * width ) + j ))) (PreH18 : (((i * width ) + j ) <= (width * width ))) (PreH19 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH20 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH21 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((( &( "count" ) )) # Int  |-> 1)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition P2822_prepare_safety_wit_47 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i > 0)) (PreH2 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) = 0)) (PreH3 : (j <= i)) (PreH4 : (j <> i)) (PreH5 : (j <> 0)) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : (0 <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i <= limit)) (PreH15 : (0 <= j)) (PreH16 : (j <= width)) (PreH17 : (0 <= ((i * width ) + j ))) (PreH18 : (((i * width ) + j ) <= (width * width ))) (PreH19 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH20 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH21 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((( &( "count" ) )) # Int  |-> 1)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P2822_prepare_safety_wit_48 :=
(
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i > 0)) (PreH2 : (j > i)) (PreH3 : (j > i)) (PreH4 : (j <= limit)) (PreH5 : (0 <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1 ))) (PreH10 : (0 <= i)) (PreH11 : (i <= limit)) (PreH12 : (0 <= j)) (PreH13 : (j <= width)) (PreH14 : (0 <= ((i * width ) + j ))) (PreH15 : (((i * width ) + j ) <= (width * width ))) (PreH16 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH17 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH18 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH19 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> 0)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (0 + (Znth (((i - 1 ) * width ) + j ) counts 0) )) ”
) \/
(
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i > 0)) (PreH2 : (j > i)) (PreH3 : (j > i)) (PreH4 : (j <= limit)) (PreH5 : (0 <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1 ))) (PreH10 : (0 <= i)) (PreH11 : (i <= limit)) (PreH12 : (0 <= j)) (PreH13 : (j <= width)) (PreH14 : (0 <= ((i * width ) + j ))) (PreH15 : (((i * width ) + j ) <= (width * width ))) (PreH16 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH17 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH18 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH19 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> 0)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (0 + (Znth (((i - 1 ) * width ) + j ) counts 0) )) ”
).

Definition P2822_prepare_safety_wit_48_split_goal_1 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i > 0)) (PreH2 : (j > i)) (PreH3 : (j > i)) (PreH4 : (j <= limit)) (PreH5 : (0 <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1 ))) (PreH10 : (0 <= i)) (PreH11 : (i <= limit)) (PreH12 : (0 <= j)) (PreH13 : (j <= width)) (PreH14 : (0 <= ((i * width ) + j ))) (PreH15 : (((i * width ) + j ) <= (width * width ))) (PreH16 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH17 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH18 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH19 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> 0)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) <= INT_MAX) ”
.

Definition P2822_prepare_safety_wit_48_split_goal_2 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i > 0)) (PreH2 : (j > i)) (PreH3 : (j > i)) (PreH4 : (j <= limit)) (PreH5 : (0 <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1 ))) (PreH10 : (0 <= i)) (PreH11 : (i <= limit)) (PreH12 : (0 <= j)) (PreH13 : (j <= width)) (PreH14 : (0 <= ((i * width ) + j ))) (PreH15 : (((i * width ) + j ) <= (width * width ))) (PreH16 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH17 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH18 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH19 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> 0)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((INT_MIN) <= (0 + (Znth (((i - 1 ) * width ) + j ) counts 0) )) ”
.

Definition P2822_prepare_safety_wit_49 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i > 0)) (PreH2 : (j > i)) (PreH3 : (j > i)) (PreH4 : (j <= limit)) (PreH5 : (0 <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1 ))) (PreH10 : (0 <= i)) (PreH11 : (i <= limit)) (PreH12 : (0 <= j)) (PreH13 : (j <= width)) (PreH14 : (0 <= ((i * width ) + j ))) (PreH15 : (((i * width ) + j ) <= (width * width ))) (PreH16 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH17 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH18 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH19 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((( &( "count" ) )) # Int  |-> 0)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ ((((i - 1 ) * width ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((i - 1 ) * width ) + j )) ”
.

Definition P2822_prepare_safety_wit_50 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i > 0)) (PreH2 : (j > i)) (PreH3 : (j > i)) (PreH4 : (j <= limit)) (PreH5 : (0 <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1 ))) (PreH10 : (0 <= i)) (PreH11 : (i <= limit)) (PreH12 : (0 <= j)) (PreH13 : (j <= width)) (PreH14 : (0 <= ((i * width ) + j ))) (PreH15 : (((i * width ) + j ) <= (width * width ))) (PreH16 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH17 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH18 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH19 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((( &( "count" ) )) # Int  |-> 0)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ (((i - 1 ) * width ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i - 1 ) * width )) ”
.

Definition P2822_prepare_safety_wit_51 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i > 0)) (PreH2 : (j > i)) (PreH3 : (j > i)) (PreH4 : (j <= limit)) (PreH5 : (0 <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1 ))) (PreH10 : (0 <= i)) (PreH11 : (i <= limit)) (PreH12 : (0 <= j)) (PreH13 : (j <= width)) (PreH14 : (0 <= ((i * width ) + j ))) (PreH15 : (((i * width ) + j ) <= (width * width ))) (PreH16 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH17 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH18 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH19 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((( &( "count" ) )) # Int  |-> 0)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition P2822_prepare_safety_wit_52 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i > 0)) (PreH2 : (j > i)) (PreH3 : (j > i)) (PreH4 : (j <= limit)) (PreH5 : (0 <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1 ))) (PreH10 : (0 <= i)) (PreH11 : (i <= limit)) (PreH12 : (0 <= j)) (PreH13 : (j <= width)) (PreH14 : (0 <= ((i * width ) + j ))) (PreH15 : (((i * width ) + j ) <= (width * width ))) (PreH16 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH17 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH18 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH19 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((( &( "count" ) )) # Int  |-> 0)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P2822_prepare_safety_wit_53 :=
(
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i > 0)) (PreH2 : (j <= i)) (PreH3 : (j = 0)) (PreH4 : (j <= i)) (PreH5 : (j <= limit)) (PreH6 : (0 <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1 ))) (PreH11 : (0 <= i)) (PreH12 : (i <= limit)) (PreH13 : (0 <= j)) (PreH14 : (j <= width)) (PreH15 : (0 <= ((i * width ) + j ))) (PreH16 : (((i * width ) + j ) <= (width * width ))) (PreH17 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH18 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH19 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH21 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> 0)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 1)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (0 + (Znth (((i - 1 ) * width ) + j ) counts 0) )) ”
) \/
(
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i > 0)) (PreH2 : (j <= i)) (PreH3 : (j = 0)) (PreH4 : (j <= i)) (PreH5 : (j <= limit)) (PreH6 : (0 <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1 ))) (PreH11 : (0 <= i)) (PreH12 : (i <= limit)) (PreH13 : (0 <= j)) (PreH14 : (j <= width)) (PreH15 : (0 <= ((i * width ) + j ))) (PreH16 : (((i * width ) + j ) <= (width * width ))) (PreH17 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH18 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH19 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH21 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> 0)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 1)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (0 + (Znth (((i - 1 ) * width ) + j ) counts 0) )) ”
).

Definition P2822_prepare_safety_wit_53_split_goal_1 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i > 0)) (PreH2 : (j <= i)) (PreH3 : (j = 0)) (PreH4 : (j <= i)) (PreH5 : (j <= limit)) (PreH6 : (0 <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1 ))) (PreH11 : (0 <= i)) (PreH12 : (i <= limit)) (PreH13 : (0 <= j)) (PreH14 : (j <= width)) (PreH15 : (0 <= ((i * width ) + j ))) (PreH16 : (((i * width ) + j ) <= (width * width ))) (PreH17 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH18 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH19 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH21 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> 0)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 1)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) <= INT_MAX) ”
.

Definition P2822_prepare_safety_wit_53_split_goal_2 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i > 0)) (PreH2 : (j <= i)) (PreH3 : (j = 0)) (PreH4 : (j <= i)) (PreH5 : (j <= limit)) (PreH6 : (0 <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1 ))) (PreH11 : (0 <= i)) (PreH12 : (i <= limit)) (PreH13 : (0 <= j)) (PreH14 : (j <= width)) (PreH15 : (0 <= ((i * width ) + j ))) (PreH16 : (((i * width ) + j ) <= (width * width ))) (PreH17 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH18 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH19 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH21 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> 0)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 1)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((INT_MIN) <= (0 + (Znth (((i - 1 ) * width ) + j ) counts 0) )) ”
.

Definition P2822_prepare_safety_wit_54 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i > 0)) (PreH2 : (j <= i)) (PreH3 : (j = 0)) (PreH4 : (j <= i)) (PreH5 : (j <= limit)) (PreH6 : (0 <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1 ))) (PreH11 : (0 <= i)) (PreH12 : (i <= limit)) (PreH13 : (0 <= j)) (PreH14 : (j <= width)) (PreH15 : (0 <= ((i * width ) + j ))) (PreH16 : (((i * width ) + j ) <= (width * width ))) (PreH17 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH18 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH19 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH21 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((( &( "count" ) )) # Int  |-> 0)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 1)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ ((((i - 1 ) * width ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((i - 1 ) * width ) + j )) ”
.

Definition P2822_prepare_safety_wit_55 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i > 0)) (PreH2 : (j <= i)) (PreH3 : (j = 0)) (PreH4 : (j <= i)) (PreH5 : (j <= limit)) (PreH6 : (0 <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1 ))) (PreH11 : (0 <= i)) (PreH12 : (i <= limit)) (PreH13 : (0 <= j)) (PreH14 : (j <= width)) (PreH15 : (0 <= ((i * width ) + j ))) (PreH16 : (((i * width ) + j ) <= (width * width ))) (PreH17 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH18 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH19 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH21 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((( &( "count" ) )) # Int  |-> 0)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 1)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ (((i - 1 ) * width ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i - 1 ) * width )) ”
.

Definition P2822_prepare_safety_wit_56 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i > 0)) (PreH2 : (j <= i)) (PreH3 : (j = 0)) (PreH4 : (j <= i)) (PreH5 : (j <= limit)) (PreH6 : (0 <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1 ))) (PreH11 : (0 <= i)) (PreH12 : (i <= limit)) (PreH13 : (0 <= j)) (PreH14 : (j <= width)) (PreH15 : (0 <= ((i * width ) + j ))) (PreH16 : (((i * width ) + j ) <= (width * width ))) (PreH17 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH18 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH19 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH21 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((( &( "count" ) )) # Int  |-> 0)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 1)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition P2822_prepare_safety_wit_57 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i > 0)) (PreH2 : (j <= i)) (PreH3 : (j = 0)) (PreH4 : (j <= i)) (PreH5 : (j <= limit)) (PreH6 : (0 <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1 ))) (PreH11 : (0 <= i)) (PreH12 : (i <= limit)) (PreH13 : (0 <= j)) (PreH14 : (j <= width)) (PreH15 : (0 <= ((i * width ) + j ))) (PreH16 : (((i * width ) + j ) <= (width * width ))) (PreH17 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH18 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH19 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH21 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((( &( "count" ) )) # Int  |-> 0)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 1)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P2822_prepare_safety_wit_58 :=
(
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i > 0)) (PreH2 : (j <= i)) (PreH3 : (j = i)) (PreH4 : (j <> 0)) (PreH5 : (j <= i)) (PreH6 : (j <= limit)) (PreH7 : (0 <= limit)) (PreH8 : (limit <= 2000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 21)) (PreH11 : (width = (limit + 1 ))) (PreH12 : (0 <= i)) (PreH13 : (i <= limit)) (PreH14 : (0 <= j)) (PreH15 : (j <= width)) (PreH16 : (0 <= ((i * width ) + j ))) (PreH17 : (((i * width ) + j ) <= (width * width ))) (PreH18 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH19 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH20 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH21 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> 0)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 1)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (0 + (Znth (((i - 1 ) * width ) + j ) counts 0) )) ”
) \/
(
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i > 0)) (PreH2 : (j <= i)) (PreH3 : (j = i)) (PreH4 : (j <> 0)) (PreH5 : (j <= i)) (PreH6 : (j <= limit)) (PreH7 : (0 <= limit)) (PreH8 : (limit <= 2000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 21)) (PreH11 : (width = (limit + 1 ))) (PreH12 : (0 <= i)) (PreH13 : (i <= limit)) (PreH14 : (0 <= j)) (PreH15 : (j <= width)) (PreH16 : (0 <= ((i * width ) + j ))) (PreH17 : (((i * width ) + j ) <= (width * width ))) (PreH18 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH19 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH20 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH21 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> 0)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 1)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (0 + (Znth (((i - 1 ) * width ) + j ) counts 0) )) ”
).

Definition P2822_prepare_safety_wit_58_split_goal_1 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i > 0)) (PreH2 : (j <= i)) (PreH3 : (j = i)) (PreH4 : (j <> 0)) (PreH5 : (j <= i)) (PreH6 : (j <= limit)) (PreH7 : (0 <= limit)) (PreH8 : (limit <= 2000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 21)) (PreH11 : (width = (limit + 1 ))) (PreH12 : (0 <= i)) (PreH13 : (i <= limit)) (PreH14 : (0 <= j)) (PreH15 : (j <= width)) (PreH16 : (0 <= ((i * width ) + j ))) (PreH17 : (((i * width ) + j ) <= (width * width ))) (PreH18 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH19 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH20 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH21 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> 0)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 1)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) <= INT_MAX) ”
.

Definition P2822_prepare_safety_wit_58_split_goal_2 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i > 0)) (PreH2 : (j <= i)) (PreH3 : (j = i)) (PreH4 : (j <> 0)) (PreH5 : (j <= i)) (PreH6 : (j <= limit)) (PreH7 : (0 <= limit)) (PreH8 : (limit <= 2000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 21)) (PreH11 : (width = (limit + 1 ))) (PreH12 : (0 <= i)) (PreH13 : (i <= limit)) (PreH14 : (0 <= j)) (PreH15 : (j <= width)) (PreH16 : (0 <= ((i * width ) + j ))) (PreH17 : (((i * width ) + j ) <= (width * width ))) (PreH18 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH19 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH20 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH21 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> 0)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 1)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((INT_MIN) <= (0 + (Znth (((i - 1 ) * width ) + j ) counts 0) )) ”
.

Definition P2822_prepare_safety_wit_59 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i > 0)) (PreH2 : (j <= i)) (PreH3 : (j = i)) (PreH4 : (j <> 0)) (PreH5 : (j <= i)) (PreH6 : (j <= limit)) (PreH7 : (0 <= limit)) (PreH8 : (limit <= 2000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 21)) (PreH11 : (width = (limit + 1 ))) (PreH12 : (0 <= i)) (PreH13 : (i <= limit)) (PreH14 : (0 <= j)) (PreH15 : (j <= width)) (PreH16 : (0 <= ((i * width ) + j ))) (PreH17 : (((i * width ) + j ) <= (width * width ))) (PreH18 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH19 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH20 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH21 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((( &( "count" ) )) # Int  |-> 0)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 1)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ ((((i - 1 ) * width ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((i - 1 ) * width ) + j )) ”
.

Definition P2822_prepare_safety_wit_60 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i > 0)) (PreH2 : (j <= i)) (PreH3 : (j = i)) (PreH4 : (j <> 0)) (PreH5 : (j <= i)) (PreH6 : (j <= limit)) (PreH7 : (0 <= limit)) (PreH8 : (limit <= 2000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 21)) (PreH11 : (width = (limit + 1 ))) (PreH12 : (0 <= i)) (PreH13 : (i <= limit)) (PreH14 : (0 <= j)) (PreH15 : (j <= width)) (PreH16 : (0 <= ((i * width ) + j ))) (PreH17 : (((i * width ) + j ) <= (width * width ))) (PreH18 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH19 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH20 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH21 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((( &( "count" ) )) # Int  |-> 0)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 1)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ (((i - 1 ) * width ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i - 1 ) * width )) ”
.

Definition P2822_prepare_safety_wit_61 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i > 0)) (PreH2 : (j <= i)) (PreH3 : (j = i)) (PreH4 : (j <> 0)) (PreH5 : (j <= i)) (PreH6 : (j <= limit)) (PreH7 : (0 <= limit)) (PreH8 : (limit <= 2000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 21)) (PreH11 : (width = (limit + 1 ))) (PreH12 : (0 <= i)) (PreH13 : (i <= limit)) (PreH14 : (0 <= j)) (PreH15 : (j <= width)) (PreH16 : (0 <= ((i * width ) + j ))) (PreH17 : (((i * width ) + j ) <= (width * width ))) (PreH18 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH19 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH20 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH21 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((( &( "count" ) )) # Int  |-> 0)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 1)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition P2822_prepare_safety_wit_62 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i > 0)) (PreH2 : (j <= i)) (PreH3 : (j = i)) (PreH4 : (j <> 0)) (PreH5 : (j <= i)) (PreH6 : (j <= limit)) (PreH7 : (0 <= limit)) (PreH8 : (limit <= 2000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 21)) (PreH11 : (width = (limit + 1 ))) (PreH12 : (0 <= i)) (PreH13 : (i <= limit)) (PreH14 : (0 <= j)) (PreH15 : (j <= width)) (PreH16 : (0 <= ((i * width ) + j ))) (PreH17 : (((i * width ) + j ) <= (width * width ))) (PreH18 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH19 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH20 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH21 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((( &( "count" ) )) # Int  |-> 0)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 1)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P2822_prepare_safety_wit_63 :=
(
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i > 0)) (PreH2 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) <> 0)) (PreH3 : (j <= i)) (PreH4 : (j <> i)) (PreH5 : (j <> 0)) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : (0 <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i <= limit)) (PreH15 : (0 <= j)) (PreH16 : (j <= width)) (PreH17 : (0 <= ((i * width ) + j ))) (PreH18 : (((i * width ) + j ) <= (width * width ))) (PreH19 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH20 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH21 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> 0)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (0 + (Znth (((i - 1 ) * width ) + j ) counts 0) )) ”
) \/
(
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i > 0)) (PreH2 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) <> 0)) (PreH3 : (j <= i)) (PreH4 : (j <> i)) (PreH5 : (j <> 0)) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : (0 <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i <= limit)) (PreH15 : (0 <= j)) (PreH16 : (j <= width)) (PreH17 : (0 <= ((i * width ) + j ))) (PreH18 : (((i * width ) + j ) <= (width * width ))) (PreH19 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH20 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH21 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> 0)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (0 + (Znth (((i - 1 ) * width ) + j ) counts 0) )) ”
).

Definition P2822_prepare_safety_wit_63_split_goal_1 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i > 0)) (PreH2 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) <> 0)) (PreH3 : (j <= i)) (PreH4 : (j <> i)) (PreH5 : (j <> 0)) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : (0 <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i <= limit)) (PreH15 : (0 <= j)) (PreH16 : (j <= width)) (PreH17 : (0 <= ((i * width ) + j ))) (PreH18 : (((i * width ) + j ) <= (width * width ))) (PreH19 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH20 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH21 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> 0)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) <= INT_MAX) ”
.

Definition P2822_prepare_safety_wit_63_split_goal_2 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i > 0)) (PreH2 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) <> 0)) (PreH3 : (j <= i)) (PreH4 : (j <> i)) (PreH5 : (j <> 0)) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : (0 <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i <= limit)) (PreH15 : (0 <= j)) (PreH16 : (j <= width)) (PreH17 : (0 <= ((i * width ) + j ))) (PreH18 : (((i * width ) + j ) <= (width * width ))) (PreH19 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH20 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH21 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> 0)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((INT_MIN) <= (0 + (Znth (((i - 1 ) * width ) + j ) counts 0) )) ”
.

Definition P2822_prepare_safety_wit_64 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i > 0)) (PreH2 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) <> 0)) (PreH3 : (j <= i)) (PreH4 : (j <> i)) (PreH5 : (j <> 0)) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : (0 <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i <= limit)) (PreH15 : (0 <= j)) (PreH16 : (j <= width)) (PreH17 : (0 <= ((i * width ) + j ))) (PreH18 : (((i * width ) + j ) <= (width * width ))) (PreH19 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH20 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH21 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((( &( "count" ) )) # Int  |-> 0)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ ((((i - 1 ) * width ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((i - 1 ) * width ) + j )) ”
.

Definition P2822_prepare_safety_wit_65 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i > 0)) (PreH2 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) <> 0)) (PreH3 : (j <= i)) (PreH4 : (j <> i)) (PreH5 : (j <> 0)) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : (0 <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i <= limit)) (PreH15 : (0 <= j)) (PreH16 : (j <= width)) (PreH17 : (0 <= ((i * width ) + j ))) (PreH18 : (((i * width ) + j ) <= (width * width ))) (PreH19 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH20 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH21 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((( &( "count" ) )) # Int  |-> 0)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ (((i - 1 ) * width ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i - 1 ) * width )) ”
.

Definition P2822_prepare_safety_wit_66 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i > 0)) (PreH2 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) <> 0)) (PreH3 : (j <= i)) (PreH4 : (j <> i)) (PreH5 : (j <> 0)) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : (0 <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i <= limit)) (PreH15 : (0 <= j)) (PreH16 : (j <= width)) (PreH17 : (0 <= ((i * width ) + j ))) (PreH18 : (((i * width ) + j ) <= (width * width ))) (PreH19 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH20 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH21 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((( &( "count" ) )) # Int  |-> 0)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition P2822_prepare_safety_wit_67 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i > 0)) (PreH2 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) <> 0)) (PreH3 : (j <= i)) (PreH4 : (j <> i)) (PreH5 : (j <> 0)) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : (0 <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i <= limit)) (PreH15 : (0 <= j)) (PreH16 : (j <= width)) (PreH17 : (0 <= ((i * width ) + j ))) (PreH18 : (((i * width ) + j ) <= (width * width ))) (PreH19 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH20 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH21 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((( &( "count" ) )) # Int  |-> 0)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P2822_prepare_safety_wit_68 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i > 0)) (PreH2 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) = 0)) (PreH3 : (j <= i)) (PreH4 : (j <> i)) (PreH5 : (j <> 0)) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : (0 <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i <= limit)) (PreH15 : (0 <= j)) (PreH16 : (j <= width)) (PreH17 : (0 <= ((i * width ) + j ))) (PreH18 : (((i * width ) + j ) <= (width * width ))) (PreH19 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH20 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH21 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> (1 + (Znth (((i - 1 ) * width ) + j ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition P2822_prepare_safety_wit_69 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i > 0)) (PreH2 : (j > i)) (PreH3 : (j > i)) (PreH4 : (j <= limit)) (PreH5 : (0 <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1 ))) (PreH10 : (0 <= i)) (PreH11 : (i <= limit)) (PreH12 : (0 <= j)) (PreH13 : (j <= width)) (PreH14 : (0 <= ((i * width ) + j ))) (PreH15 : (((i * width ) + j ) <= (width * width ))) (PreH16 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH17 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH18 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH19 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> (0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition P2822_prepare_safety_wit_70 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i > 0)) (PreH2 : (j <= i)) (PreH3 : (j = 0)) (PreH4 : (j <= i)) (PreH5 : (j <= limit)) (PreH6 : (0 <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1 ))) (PreH11 : (0 <= i)) (PreH12 : (i <= limit)) (PreH13 : (0 <= j)) (PreH14 : (j <= width)) (PreH15 : (0 <= ((i * width ) + j ))) (PreH16 : (((i * width ) + j ) <= (width * width ))) (PreH17 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH18 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH19 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH21 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> (0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 1)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition P2822_prepare_safety_wit_71 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i > 0)) (PreH2 : (j <= i)) (PreH3 : (j = i)) (PreH4 : (j <> 0)) (PreH5 : (j <= i)) (PreH6 : (j <= limit)) (PreH7 : (0 <= limit)) (PreH8 : (limit <= 2000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 21)) (PreH11 : (width = (limit + 1 ))) (PreH12 : (0 <= i)) (PreH13 : (i <= limit)) (PreH14 : (0 <= j)) (PreH15 : (j <= width)) (PreH16 : (0 <= ((i * width ) + j ))) (PreH17 : (((i * width ) + j ) <= (width * width ))) (PreH18 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH19 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH20 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH21 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> (0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 1)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition P2822_prepare_safety_wit_72 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i > 0)) (PreH2 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) <> 0)) (PreH3 : (j <= i)) (PreH4 : (j <> i)) (PreH5 : (j <> 0)) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : (0 <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i <= limit)) (PreH15 : (0 <= j)) (PreH16 : (j <= width)) (PreH17 : (0 <= ((i * width ) + j ))) (PreH18 : (((i * width ) + j ) <= (width * width ))) (PreH19 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH20 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH21 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> (0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition P2822_prepare_safety_wit_73 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i <= 0)) (PreH2 : (j > i)) (PreH3 : (j > i)) (PreH4 : (j <= limit)) (PreH5 : (0 <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1 ))) (PreH10 : (0 <= i)) (PreH11 : (i <= limit)) (PreH12 : (0 <= j)) (PreH13 : (j <= width)) (PreH14 : (0 <= ((i * width ) + j ))) (PreH15 : (((i * width ) + j ) <= (width * width ))) (PreH16 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH17 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH18 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH19 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((( &( "count" ) )) # Int  |-> 0)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition P2822_prepare_safety_wit_74 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i <= 0)) (PreH2 : (j <= i)) (PreH3 : (j = 0)) (PreH4 : (j <= i)) (PreH5 : (j <= limit)) (PreH6 : (0 <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1 ))) (PreH11 : (0 <= i)) (PreH12 : (i <= limit)) (PreH13 : (0 <= j)) (PreH14 : (j <= width)) (PreH15 : (0 <= ((i * width ) + j ))) (PreH16 : (((i * width ) + j ) <= (width * width ))) (PreH17 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH18 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH19 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH21 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((( &( "count" ) )) # Int  |-> 0)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 1)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition P2822_prepare_safety_wit_75 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <= 0)) (PreH2 : (i > 0)) (PreH3 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) = 0)) (PreH4 : (j <= i)) (PreH5 : (j <> i)) (PreH6 : (j <> 0)) (PreH7 : (j <= i)) (PreH8 : (j <= limit)) (PreH9 : (0 <= limit)) (PreH10 : (limit <= 2000)) (PreH11 : (2 <= k)) (PreH12 : (k <= 21)) (PreH13 : (width = (limit + 1 ))) (PreH14 : (0 <= i)) (PreH15 : (i <= limit)) (PreH16 : (0 <= j)) (PreH17 : (j <= width)) (PreH18 : (0 <= ((i * width ) + j ))) (PreH19 : (((i * width ) + j ) <= (width * width ))) (PreH20 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH21 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH22 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH24 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> (1 + (Znth (((i - 1 ) * width ) + j ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ False ”
.

Definition P2822_prepare_safety_wit_76 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <= 0)) (PreH2 : (i > 0)) (PreH3 : (j > i)) (PreH4 : (j > i)) (PreH5 : (j <= limit)) (PreH6 : (0 <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1 ))) (PreH11 : (0 <= i)) (PreH12 : (i <= limit)) (PreH13 : (0 <= j)) (PreH14 : (j <= width)) (PreH15 : (0 <= ((i * width ) + j ))) (PreH16 : (((i * width ) + j ) <= (width * width ))) (PreH17 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH18 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH19 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH21 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> (0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ False ”
.

Definition P2822_prepare_safety_wit_77 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j <= i)) (PreH4 : (j = 0)) (PreH5 : (j <= i)) (PreH6 : (j <= limit)) (PreH7 : (0 <= limit)) (PreH8 : (limit <= 2000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 21)) (PreH11 : (width = (limit + 1 ))) (PreH12 : (0 <= i)) (PreH13 : (i <= limit)) (PreH14 : (0 <= j)) (PreH15 : (j <= width)) (PreH16 : (0 <= ((i * width ) + j ))) (PreH17 : (((i * width ) + j ) <= (width * width ))) (PreH18 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH19 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH20 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH21 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> (0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 1)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ False ”
.

Definition P2822_prepare_safety_wit_78 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <= 0)) (PreH2 : (i > 0)) (PreH3 : (j <= i)) (PreH4 : (j = i)) (PreH5 : (j <> 0)) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : (0 <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i <= limit)) (PreH15 : (0 <= j)) (PreH16 : (j <= width)) (PreH17 : (0 <= ((i * width ) + j ))) (PreH18 : (((i * width ) + j ) <= (width * width ))) (PreH19 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH20 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH21 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> (0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 1)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ False ”
.

Definition P2822_prepare_safety_wit_79 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <= 0)) (PreH2 : (i > 0)) (PreH3 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) <> 0)) (PreH4 : (j <= i)) (PreH5 : (j <> i)) (PreH6 : (j <> 0)) (PreH7 : (j <= i)) (PreH8 : (j <= limit)) (PreH9 : (0 <= limit)) (PreH10 : (limit <= 2000)) (PreH11 : (2 <= k)) (PreH12 : (k <= 21)) (PreH13 : (width = (limit + 1 ))) (PreH14 : (0 <= i)) (PreH15 : (i <= limit)) (PreH16 : (0 <= j)) (PreH17 : (j <= width)) (PreH18 : (0 <= ((i * width ) + j ))) (PreH19 : (((i * width ) + j ) <= (width * width ))) (PreH20 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH21 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH22 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH24 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> (0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ False ”
.

Definition P2822_prepare_safety_wit_80 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <= 0)) (PreH2 : (i <= 0)) (PreH3 : (j > i)) (PreH4 : (j > i)) (PreH5 : (j <= limit)) (PreH6 : (0 <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1 ))) (PreH11 : (0 <= i)) (PreH12 : (i <= limit)) (PreH13 : (0 <= j)) (PreH14 : (j <= width)) (PreH15 : (0 <= ((i * width ) + j ))) (PreH16 : (((i * width ) + j ) <= (width * width ))) (PreH17 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH18 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH19 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH21 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((( &( "count" ) )) # Int  |-> 0)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ False ”
.

Definition P2822_prepare_safety_wit_81 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i <= 0)) (PreH3 : (j <= i)) (PreH4 : (j = 0)) (PreH5 : (j <= i)) (PreH6 : (j <= limit)) (PreH7 : (0 <= limit)) (PreH8 : (limit <= 2000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 21)) (PreH11 : (width = (limit + 1 ))) (PreH12 : (0 <= i)) (PreH13 : (i <= limit)) (PreH14 : (0 <= j)) (PreH15 : (j <= width)) (PreH16 : (0 <= ((i * width ) + j ))) (PreH17 : (((i * width ) + j ) <= (width * width ))) (PreH18 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH19 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH20 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH21 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((( &( "count" ) )) # Int  |-> 0)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 1)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ False ”
.

Definition P2822_prepare_safety_wit_82 :=
(
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) = 0)) (PreH4 : (j <= i)) (PreH5 : (j <> i)) (PreH6 : (j <> 0)) (PreH7 : (j <= i)) (PreH8 : (j <= limit)) (PreH9 : (0 <= limit)) (PreH10 : (limit <= 2000)) (PreH11 : (2 <= k)) (PreH12 : (k <= 21)) (PreH13 : (width = (limit + 1 ))) (PreH14 : (0 <= i)) (PreH15 : (i <= limit)) (PreH16 : (0 <= j)) (PreH17 : (j <= width)) (PreH18 : (0 <= ((i * width ) + j ))) (PreH19 : (((i * width ) + j ) <= (width * width ))) (PreH20 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH21 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH22 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH24 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> (1 + (Znth (((i - 1 ) * width ) + j ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (((1 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((1 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) )) ”
) \/
(
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) = 0)) (PreH4 : (j <= i)) (PreH5 : (j <> i)) (PreH6 : (j <> 0)) (PreH7 : (j <= i)) (PreH8 : (j <= limit)) (PreH9 : (0 <= limit)) (PreH10 : (limit <= 2000)) (PreH11 : (2 <= k)) (PreH12 : (k <= 21)) (PreH13 : (width = (limit + 1 ))) (PreH14 : (0 <= i)) (PreH15 : (i <= limit)) (PreH16 : (0 <= j)) (PreH17 : (j <= width)) (PreH18 : (0 <= ((i * width ) + j ))) (PreH19 : (((i * width ) + j ) <= (width * width ))) (PreH20 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH21 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH22 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH24 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> (1 + (Znth (((i - 1 ) * width ) + j ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (((1 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((1 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) )) ”
).

Definition P2822_prepare_safety_wit_82_split_goal_1 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) = 0)) (PreH4 : (j <= i)) (PreH5 : (j <> i)) (PreH6 : (j <> 0)) (PreH7 : (j <= i)) (PreH8 : (j <= limit)) (PreH9 : (0 <= limit)) (PreH10 : (limit <= 2000)) (PreH11 : (2 <= k)) (PreH12 : (k <= 21)) (PreH13 : (width = (limit + 1 ))) (PreH14 : (0 <= i)) (PreH15 : (i <= limit)) (PreH16 : (0 <= j)) (PreH17 : (j <= width)) (PreH18 : (0 <= ((i * width ) + j ))) (PreH19 : (((i * width ) + j ) <= (width * width ))) (PreH20 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH21 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH22 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH24 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> (1 + (Znth (((i - 1 ) * width ) + j ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (((1 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ) <= INT_MAX) ”
.

Definition P2822_prepare_safety_wit_82_split_goal_2 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) = 0)) (PreH4 : (j <= i)) (PreH5 : (j <> i)) (PreH6 : (j <> 0)) (PreH7 : (j <= i)) (PreH8 : (j <= limit)) (PreH9 : (0 <= limit)) (PreH10 : (limit <= 2000)) (PreH11 : (2 <= k)) (PreH12 : (k <= 21)) (PreH13 : (width = (limit + 1 ))) (PreH14 : (0 <= i)) (PreH15 : (i <= limit)) (PreH16 : (0 <= j)) (PreH17 : (j <= width)) (PreH18 : (0 <= ((i * width ) + j ))) (PreH19 : (((i * width ) + j ) <= (width * width ))) (PreH20 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH21 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH22 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH24 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> (1 + (Znth (((i - 1 ) * width ) + j ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((INT_MIN) <= ((1 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) )) ”
.

Definition P2822_prepare_safety_wit_83 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) = 0)) (PreH4 : (j <= i)) (PreH5 : (j <> i)) (PreH6 : (j <> 0)) (PreH7 : (j <= i)) (PreH8 : (j <= limit)) (PreH9 : (0 <= limit)) (PreH10 : (limit <= 2000)) (PreH11 : (2 <= k)) (PreH12 : (k <= 21)) (PreH13 : (width = (limit + 1 ))) (PreH14 : (0 <= i)) (PreH15 : (i <= limit)) (PreH16 : (0 <= j)) (PreH17 : (j <= width)) (PreH18 : (0 <= ((i * width ) + j ))) (PreH19 : (((i * width ) + j ) <= (width * width ))) (PreH20 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH21 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH22 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH24 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> (1 + (Znth (((i - 1 ) * width ) + j ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((((i * width ) + j ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((i * width ) + j ) - 1 )) ”
.

Definition P2822_prepare_safety_wit_84 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) = 0)) (PreH4 : (j <= i)) (PreH5 : (j <> i)) (PreH6 : (j <> 0)) (PreH7 : (j <= i)) (PreH8 : (j <= limit)) (PreH9 : (0 <= limit)) (PreH10 : (limit <= 2000)) (PreH11 : (2 <= k)) (PreH12 : (k <= 21)) (PreH13 : (width = (limit + 1 ))) (PreH14 : (0 <= i)) (PreH15 : (i <= limit)) (PreH16 : (0 <= j)) (PreH17 : (j <= width)) (PreH18 : (0 <= ((i * width ) + j ))) (PreH19 : (((i * width ) + j ) <= (width * width ))) (PreH20 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH21 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH22 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH24 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> (1 + (Znth (((i - 1 ) * width ) + j ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (((i * width ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i * width ) + j )) ”
.

Definition P2822_prepare_safety_wit_85 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) = 0)) (PreH4 : (j <= i)) (PreH5 : (j <> i)) (PreH6 : (j <> 0)) (PreH7 : (j <= i)) (PreH8 : (j <= limit)) (PreH9 : (0 <= limit)) (PreH10 : (limit <= 2000)) (PreH11 : (2 <= k)) (PreH12 : (k <= 21)) (PreH13 : (width = (limit + 1 ))) (PreH14 : (0 <= i)) (PreH15 : (i <= limit)) (PreH16 : (0 <= j)) (PreH17 : (j <= width)) (PreH18 : (0 <= ((i * width ) + j ))) (PreH19 : (((i * width ) + j ) <= (width * width ))) (PreH20 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH21 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH22 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH24 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> (1 + (Znth (((i - 1 ) * width ) + j ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((i * width ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i * width )) ”
.

Definition P2822_prepare_safety_wit_86 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) = 0)) (PreH4 : (j <= i)) (PreH5 : (j <> i)) (PreH6 : (j <> 0)) (PreH7 : (j <= i)) (PreH8 : (j <= limit)) (PreH9 : (0 <= limit)) (PreH10 : (limit <= 2000)) (PreH11 : (2 <= k)) (PreH12 : (k <= 21)) (PreH13 : (width = (limit + 1 ))) (PreH14 : (0 <= i)) (PreH15 : (i <= limit)) (PreH16 : (0 <= j)) (PreH17 : (j <= width)) (PreH18 : (0 <= ((i * width ) + j ))) (PreH19 : (((i * width ) + j ) <= (width * width ))) (PreH20 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH21 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH22 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH24 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> (1 + (Znth (((i - 1 ) * width ) + j ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P2822_prepare_safety_wit_87 :=
(
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > i)) (PreH4 : (j > i)) (PreH5 : (j <= limit)) (PreH6 : (0 <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1 ))) (PreH11 : (0 <= i)) (PreH12 : (i <= limit)) (PreH13 : (0 <= j)) (PreH14 : (j <= width)) (PreH15 : (0 <= ((i * width ) + j ))) (PreH16 : (((i * width ) + j ) <= (width * width ))) (PreH17 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH18 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH19 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH21 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> (0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) )) ”
) \/
(
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > i)) (PreH4 : (j > i)) (PreH5 : (j <= limit)) (PreH6 : (0 <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1 ))) (PreH11 : (0 <= i)) (PreH12 : (i <= limit)) (PreH13 : (0 <= j)) (PreH14 : (j <= width)) (PreH15 : (0 <= ((i * width ) + j ))) (PreH16 : (((i * width ) + j ) <= (width * width ))) (PreH17 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH18 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH19 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH21 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> (0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) )) ”
).

Definition P2822_prepare_safety_wit_87_split_goal_1 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > i)) (PreH4 : (j > i)) (PreH5 : (j <= limit)) (PreH6 : (0 <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1 ))) (PreH11 : (0 <= i)) (PreH12 : (i <= limit)) (PreH13 : (0 <= j)) (PreH14 : (j <= width)) (PreH15 : (0 <= ((i * width ) + j ))) (PreH16 : (((i * width ) + j ) <= (width * width ))) (PreH17 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH18 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH19 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH21 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> (0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ) <= INT_MAX) ”
.

Definition P2822_prepare_safety_wit_87_split_goal_2 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > i)) (PreH4 : (j > i)) (PreH5 : (j <= limit)) (PreH6 : (0 <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1 ))) (PreH11 : (0 <= i)) (PreH12 : (i <= limit)) (PreH13 : (0 <= j)) (PreH14 : (j <= width)) (PreH15 : (0 <= ((i * width ) + j ))) (PreH16 : (((i * width ) + j ) <= (width * width ))) (PreH17 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH18 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH19 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH21 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> (0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((INT_MIN) <= ((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) )) ”
.

Definition P2822_prepare_safety_wit_88 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > i)) (PreH4 : (j > i)) (PreH5 : (j <= limit)) (PreH6 : (0 <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1 ))) (PreH11 : (0 <= i)) (PreH12 : (i <= limit)) (PreH13 : (0 <= j)) (PreH14 : (j <= width)) (PreH15 : (0 <= ((i * width ) + j ))) (PreH16 : (((i * width ) + j ) <= (width * width ))) (PreH17 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH18 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH19 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH21 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> (0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((((i * width ) + j ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((i * width ) + j ) - 1 )) ”
.

Definition P2822_prepare_safety_wit_89 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > i)) (PreH4 : (j > i)) (PreH5 : (j <= limit)) (PreH6 : (0 <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1 ))) (PreH11 : (0 <= i)) (PreH12 : (i <= limit)) (PreH13 : (0 <= j)) (PreH14 : (j <= width)) (PreH15 : (0 <= ((i * width ) + j ))) (PreH16 : (((i * width ) + j ) <= (width * width ))) (PreH17 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH18 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH19 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH21 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> (0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (((i * width ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i * width ) + j )) ”
.

Definition P2822_prepare_safety_wit_90 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > i)) (PreH4 : (j > i)) (PreH5 : (j <= limit)) (PreH6 : (0 <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1 ))) (PreH11 : (0 <= i)) (PreH12 : (i <= limit)) (PreH13 : (0 <= j)) (PreH14 : (j <= width)) (PreH15 : (0 <= ((i * width ) + j ))) (PreH16 : (((i * width ) + j ) <= (width * width ))) (PreH17 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH18 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH19 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH21 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> (0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((i * width ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i * width )) ”
.

Definition P2822_prepare_safety_wit_91 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > i)) (PreH4 : (j > i)) (PreH5 : (j <= limit)) (PreH6 : (0 <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1 ))) (PreH11 : (0 <= i)) (PreH12 : (i <= limit)) (PreH13 : (0 <= j)) (PreH14 : (j <= width)) (PreH15 : (0 <= ((i * width ) + j ))) (PreH16 : (((i * width ) + j ) <= (width * width ))) (PreH17 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH18 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH19 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH21 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> (0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P2822_prepare_safety_wit_92 :=
(
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j <= i)) (PreH4 : (j = i)) (PreH5 : (j <> 0)) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : (0 <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i <= limit)) (PreH15 : (0 <= j)) (PreH16 : (j <= width)) (PreH17 : (0 <= ((i * width ) + j ))) (PreH18 : (((i * width ) + j ) <= (width * width ))) (PreH19 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH20 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH21 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> (0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 1)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) )) ”
) \/
(
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j <= i)) (PreH4 : (j = i)) (PreH5 : (j <> 0)) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : (0 <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i <= limit)) (PreH15 : (0 <= j)) (PreH16 : (j <= width)) (PreH17 : (0 <= ((i * width ) + j ))) (PreH18 : (((i * width ) + j ) <= (width * width ))) (PreH19 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH20 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH21 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> (0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 1)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) )) ”
).

Definition P2822_prepare_safety_wit_92_split_goal_1 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j <= i)) (PreH4 : (j = i)) (PreH5 : (j <> 0)) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : (0 <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i <= limit)) (PreH15 : (0 <= j)) (PreH16 : (j <= width)) (PreH17 : (0 <= ((i * width ) + j ))) (PreH18 : (((i * width ) + j ) <= (width * width ))) (PreH19 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH20 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH21 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> (0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 1)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ) <= INT_MAX) ”
.

Definition P2822_prepare_safety_wit_92_split_goal_2 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j <= i)) (PreH4 : (j = i)) (PreH5 : (j <> 0)) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : (0 <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i <= limit)) (PreH15 : (0 <= j)) (PreH16 : (j <= width)) (PreH17 : (0 <= ((i * width ) + j ))) (PreH18 : (((i * width ) + j ) <= (width * width ))) (PreH19 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH20 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH21 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> (0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 1)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((INT_MIN) <= ((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) )) ”
.

Definition P2822_prepare_safety_wit_93 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j <= i)) (PreH4 : (j = i)) (PreH5 : (j <> 0)) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : (0 <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i <= limit)) (PreH15 : (0 <= j)) (PreH16 : (j <= width)) (PreH17 : (0 <= ((i * width ) + j ))) (PreH18 : (((i * width ) + j ) <= (width * width ))) (PreH19 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH20 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH21 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> (0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 1)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((((i * width ) + j ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((i * width ) + j ) - 1 )) ”
.

Definition P2822_prepare_safety_wit_94 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j <= i)) (PreH4 : (j = i)) (PreH5 : (j <> 0)) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : (0 <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i <= limit)) (PreH15 : (0 <= j)) (PreH16 : (j <= width)) (PreH17 : (0 <= ((i * width ) + j ))) (PreH18 : (((i * width ) + j ) <= (width * width ))) (PreH19 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH20 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH21 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> (0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 1)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (((i * width ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i * width ) + j )) ”
.

Definition P2822_prepare_safety_wit_95 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j <= i)) (PreH4 : (j = i)) (PreH5 : (j <> 0)) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : (0 <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i <= limit)) (PreH15 : (0 <= j)) (PreH16 : (j <= width)) (PreH17 : (0 <= ((i * width ) + j ))) (PreH18 : (((i * width ) + j ) <= (width * width ))) (PreH19 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH20 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH21 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> (0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 1)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((i * width ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i * width )) ”
.

Definition P2822_prepare_safety_wit_96 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j <= i)) (PreH4 : (j = i)) (PreH5 : (j <> 0)) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : (0 <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i <= limit)) (PreH15 : (0 <= j)) (PreH16 : (j <= width)) (PreH17 : (0 <= ((i * width ) + j ))) (PreH18 : (((i * width ) + j ) <= (width * width ))) (PreH19 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH20 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH21 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> (0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 1)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P2822_prepare_safety_wit_97 :=
(
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) <> 0)) (PreH4 : (j <= i)) (PreH5 : (j <> i)) (PreH6 : (j <> 0)) (PreH7 : (j <= i)) (PreH8 : (j <= limit)) (PreH9 : (0 <= limit)) (PreH10 : (limit <= 2000)) (PreH11 : (2 <= k)) (PreH12 : (k <= 21)) (PreH13 : (width = (limit + 1 ))) (PreH14 : (0 <= i)) (PreH15 : (i <= limit)) (PreH16 : (0 <= j)) (PreH17 : (j <= width)) (PreH18 : (0 <= ((i * width ) + j ))) (PreH19 : (((i * width ) + j ) <= (width * width ))) (PreH20 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH21 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH22 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH24 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> (0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) )) ”
) \/
(
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) <> 0)) (PreH4 : (j <= i)) (PreH5 : (j <> i)) (PreH6 : (j <> 0)) (PreH7 : (j <= i)) (PreH8 : (j <= limit)) (PreH9 : (0 <= limit)) (PreH10 : (limit <= 2000)) (PreH11 : (2 <= k)) (PreH12 : (k <= 21)) (PreH13 : (width = (limit + 1 ))) (PreH14 : (0 <= i)) (PreH15 : (i <= limit)) (PreH16 : (0 <= j)) (PreH17 : (j <= width)) (PreH18 : (0 <= ((i * width ) + j ))) (PreH19 : (((i * width ) + j ) <= (width * width ))) (PreH20 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH21 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH22 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH24 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> (0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) )) ”
).

Definition P2822_prepare_safety_wit_97_split_goal_1 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) <> 0)) (PreH4 : (j <= i)) (PreH5 : (j <> i)) (PreH6 : (j <> 0)) (PreH7 : (j <= i)) (PreH8 : (j <= limit)) (PreH9 : (0 <= limit)) (PreH10 : (limit <= 2000)) (PreH11 : (2 <= k)) (PreH12 : (k <= 21)) (PreH13 : (width = (limit + 1 ))) (PreH14 : (0 <= i)) (PreH15 : (i <= limit)) (PreH16 : (0 <= j)) (PreH17 : (j <= width)) (PreH18 : (0 <= ((i * width ) + j ))) (PreH19 : (((i * width ) + j ) <= (width * width ))) (PreH20 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH21 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH22 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH24 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> (0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ) <= INT_MAX) ”
.

Definition P2822_prepare_safety_wit_97_split_goal_2 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) <> 0)) (PreH4 : (j <= i)) (PreH5 : (j <> i)) (PreH6 : (j <> 0)) (PreH7 : (j <= i)) (PreH8 : (j <= limit)) (PreH9 : (0 <= limit)) (PreH10 : (limit <= 2000)) (PreH11 : (2 <= k)) (PreH12 : (k <= 21)) (PreH13 : (width = (limit + 1 ))) (PreH14 : (0 <= i)) (PreH15 : (i <= limit)) (PreH16 : (0 <= j)) (PreH17 : (j <= width)) (PreH18 : (0 <= ((i * width ) + j ))) (PreH19 : (((i * width ) + j ) <= (width * width ))) (PreH20 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH21 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH22 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH24 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> (0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((INT_MIN) <= ((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) )) ”
.

Definition P2822_prepare_safety_wit_98 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) <> 0)) (PreH4 : (j <= i)) (PreH5 : (j <> i)) (PreH6 : (j <> 0)) (PreH7 : (j <= i)) (PreH8 : (j <= limit)) (PreH9 : (0 <= limit)) (PreH10 : (limit <= 2000)) (PreH11 : (2 <= k)) (PreH12 : (k <= 21)) (PreH13 : (width = (limit + 1 ))) (PreH14 : (0 <= i)) (PreH15 : (i <= limit)) (PreH16 : (0 <= j)) (PreH17 : (j <= width)) (PreH18 : (0 <= ((i * width ) + j ))) (PreH19 : (((i * width ) + j ) <= (width * width ))) (PreH20 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH21 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH22 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH24 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> (0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((((i * width ) + j ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((i * width ) + j ) - 1 )) ”
.

Definition P2822_prepare_safety_wit_99 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) <> 0)) (PreH4 : (j <= i)) (PreH5 : (j <> i)) (PreH6 : (j <> 0)) (PreH7 : (j <= i)) (PreH8 : (j <= limit)) (PreH9 : (0 <= limit)) (PreH10 : (limit <= 2000)) (PreH11 : (2 <= k)) (PreH12 : (k <= 21)) (PreH13 : (width = (limit + 1 ))) (PreH14 : (0 <= i)) (PreH15 : (i <= limit)) (PreH16 : (0 <= j)) (PreH17 : (j <= width)) (PreH18 : (0 <= ((i * width ) + j ))) (PreH19 : (((i * width ) + j ) <= (width * width ))) (PreH20 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH21 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH22 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH24 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> (0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (((i * width ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i * width ) + j )) ”
.

Definition P2822_prepare_safety_wit_100 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) <> 0)) (PreH4 : (j <= i)) (PreH5 : (j <> i)) (PreH6 : (j <> 0)) (PreH7 : (j <= i)) (PreH8 : (j <= limit)) (PreH9 : (0 <= limit)) (PreH10 : (limit <= 2000)) (PreH11 : (2 <= k)) (PreH12 : (k <= 21)) (PreH13 : (width = (limit + 1 ))) (PreH14 : (0 <= i)) (PreH15 : (i <= limit)) (PreH16 : (0 <= j)) (PreH17 : (j <= width)) (PreH18 : (0 <= ((i * width ) + j ))) (PreH19 : (((i * width ) + j ) <= (width * width ))) (PreH20 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH21 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH22 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH24 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> (0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((i * width ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i * width )) ”
.

Definition P2822_prepare_safety_wit_101 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) <> 0)) (PreH4 : (j <= i)) (PreH5 : (j <> i)) (PreH6 : (j <> 0)) (PreH7 : (j <= i)) (PreH8 : (j <= limit)) (PreH9 : (0 <= limit)) (PreH10 : (limit <= 2000)) (PreH11 : (2 <= k)) (PreH12 : (k <= 21)) (PreH13 : (width = (limit + 1 ))) (PreH14 : (0 <= i)) (PreH15 : (i <= limit)) (PreH16 : (0 <= j)) (PreH17 : (j <= width)) (PreH18 : (0 <= ((i * width ) + j ))) (PreH19 : (((i * width ) + j ) <= (width * width ))) (PreH20 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH21 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH22 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH24 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> (0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P2822_prepare_safety_wit_102 :=
(
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i <= 0)) (PreH3 : (j > i)) (PreH4 : (j > i)) (PreH5 : (j <= limit)) (PreH6 : (0 <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1 ))) (PreH11 : (0 <= i)) (PreH12 : (i <= limit)) (PreH13 : (0 <= j)) (PreH14 : (j <= width)) (PreH15 : (0 <= ((i * width ) + j ))) (PreH16 : (((i * width ) + j ) <= (width * width ))) (PreH17 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH18 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH19 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH21 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> 0)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((0 + (Znth (((i * width ) + j ) - 1 ) counts 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (0 + (Znth (((i * width ) + j ) - 1 ) counts 0) )) ”
) \/
(
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i <= 0)) (PreH3 : (j > i)) (PreH4 : (j > i)) (PreH5 : (j <= limit)) (PreH6 : (0 <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1 ))) (PreH11 : (0 <= i)) (PreH12 : (i <= limit)) (PreH13 : (0 <= j)) (PreH14 : (j <= width)) (PreH15 : (0 <= ((i * width ) + j ))) (PreH16 : (((i * width ) + j ) <= (width * width ))) (PreH17 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH18 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH19 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH21 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> 0)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((0 + (Znth (((i * width ) + j ) - 1 ) counts 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (0 + (Znth (((i * width ) + j ) - 1 ) counts 0) )) ”
).

Definition P2822_prepare_safety_wit_102_split_goal_1 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i <= 0)) (PreH3 : (j > i)) (PreH4 : (j > i)) (PreH5 : (j <= limit)) (PreH6 : (0 <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1 ))) (PreH11 : (0 <= i)) (PreH12 : (i <= limit)) (PreH13 : (0 <= j)) (PreH14 : (j <= width)) (PreH15 : (0 <= ((i * width ) + j ))) (PreH16 : (((i * width ) + j ) <= (width * width ))) (PreH17 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH18 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH19 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH21 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> 0)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((0 + (Znth (((i * width ) + j ) - 1 ) counts 0) ) <= INT_MAX) ”
.

Definition P2822_prepare_safety_wit_102_split_goal_2 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i <= 0)) (PreH3 : (j > i)) (PreH4 : (j > i)) (PreH5 : (j <= limit)) (PreH6 : (0 <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1 ))) (PreH11 : (0 <= i)) (PreH12 : (i <= limit)) (PreH13 : (0 <= j)) (PreH14 : (j <= width)) (PreH15 : (0 <= ((i * width ) + j ))) (PreH16 : (((i * width ) + j ) <= (width * width ))) (PreH17 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH18 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH19 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH21 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> 0)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((INT_MIN) <= (0 + (Znth (((i * width ) + j ) - 1 ) counts 0) )) ”
.

Definition P2822_prepare_safety_wit_103 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i <= 0)) (PreH3 : (j > i)) (PreH4 : (j > i)) (PreH5 : (j <= limit)) (PreH6 : (0 <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1 ))) (PreH11 : (0 <= i)) (PreH12 : (i <= limit)) (PreH13 : (0 <= j)) (PreH14 : (j <= width)) (PreH15 : (0 <= ((i * width ) + j ))) (PreH16 : (((i * width ) + j ) <= (width * width ))) (PreH17 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH18 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH19 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH21 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((( &( "count" ) )) # Int  |-> 0)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ ((((i * width ) + j ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((i * width ) + j ) - 1 )) ”
.

Definition P2822_prepare_safety_wit_104 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i <= 0)) (PreH3 : (j > i)) (PreH4 : (j > i)) (PreH5 : (j <= limit)) (PreH6 : (0 <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1 ))) (PreH11 : (0 <= i)) (PreH12 : (i <= limit)) (PreH13 : (0 <= j)) (PreH14 : (j <= width)) (PreH15 : (0 <= ((i * width ) + j ))) (PreH16 : (((i * width ) + j ) <= (width * width ))) (PreH17 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH18 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH19 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH21 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((( &( "count" ) )) # Int  |-> 0)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ (((i * width ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i * width ) + j )) ”
.

Definition P2822_prepare_safety_wit_105 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i <= 0)) (PreH3 : (j > i)) (PreH4 : (j > i)) (PreH5 : (j <= limit)) (PreH6 : (0 <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1 ))) (PreH11 : (0 <= i)) (PreH12 : (i <= limit)) (PreH13 : (0 <= j)) (PreH14 : (j <= width)) (PreH15 : (0 <= ((i * width ) + j ))) (PreH16 : (((i * width ) + j ) <= (width * width ))) (PreH17 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH18 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH19 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH21 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((( &( "count" ) )) # Int  |-> 0)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ ((i * width ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i * width )) ”
.

Definition P2822_prepare_safety_wit_106 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i <= 0)) (PreH3 : (j > i)) (PreH4 : (j > i)) (PreH5 : (j <= limit)) (PreH6 : (0 <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1 ))) (PreH11 : (0 <= i)) (PreH12 : (i <= limit)) (PreH13 : (0 <= j)) (PreH14 : (j <= width)) (PreH15 : (0 <= ((i * width ) + j ))) (PreH16 : (((i * width ) + j ) <= (width * width ))) (PreH17 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH18 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH19 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH21 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((( &( "count" ) )) # Int  |-> 0)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P2822_prepare_safety_wit_107 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) = 0)) (PreH4 : (j <= i)) (PreH5 : (j <> i)) (PreH6 : (j <> 0)) (PreH7 : (j <= i)) (PreH8 : (j <= limit)) (PreH9 : (0 <= limit)) (PreH10 : (limit <= 2000)) (PreH11 : (2 <= k)) (PreH12 : (k <= 21)) (PreH13 : (width = (limit + 1 ))) (PreH14 : (0 <= i)) (PreH15 : (i <= limit)) (PreH16 : (0 <= j)) (PreH17 : (j <= width)) (PreH18 : (0 <= ((i * width ) + j ))) (PreH19 : (((i * width ) + j ) <= (width * width ))) (PreH20 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH21 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH22 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH24 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> ((1 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition P2822_prepare_safety_wit_108 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > i)) (PreH4 : (j > i)) (PreH5 : (j <= limit)) (PreH6 : (0 <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1 ))) (PreH11 : (0 <= i)) (PreH12 : (i <= limit)) (PreH13 : (0 <= j)) (PreH14 : (j <= width)) (PreH15 : (0 <= ((i * width ) + j ))) (PreH16 : (((i * width ) + j ) <= (width * width ))) (PreH17 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH18 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH19 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH21 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> ((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition P2822_prepare_safety_wit_109 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j <= i)) (PreH4 : (j = i)) (PreH5 : (j <> 0)) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : (0 <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i <= limit)) (PreH15 : (0 <= j)) (PreH16 : (j <= width)) (PreH17 : (0 <= ((i * width ) + j ))) (PreH18 : (((i * width ) + j ) <= (width * width ))) (PreH19 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH20 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH21 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> ((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 1)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition P2822_prepare_safety_wit_110 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) <> 0)) (PreH4 : (j <= i)) (PreH5 : (j <> i)) (PreH6 : (j <> 0)) (PreH7 : (j <= i)) (PreH8 : (j <= limit)) (PreH9 : (0 <= limit)) (PreH10 : (limit <= 2000)) (PreH11 : (2 <= k)) (PreH12 : (k <= 21)) (PreH13 : (width = (limit + 1 ))) (PreH14 : (0 <= i)) (PreH15 : (i <= limit)) (PreH16 : (0 <= j)) (PreH17 : (j <= width)) (PreH18 : (0 <= ((i * width ) + j ))) (PreH19 : (((i * width ) + j ) <= (width * width ))) (PreH20 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH21 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH22 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH24 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> ((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition P2822_prepare_safety_wit_111 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i <= 0)) (PreH3 : (j > i)) (PreH4 : (j > i)) (PreH5 : (j <= limit)) (PreH6 : (0 <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1 ))) (PreH11 : (0 <= i)) (PreH12 : (i <= limit)) (PreH13 : (0 <= j)) (PreH14 : (j <= width)) (PreH15 : (0 <= ((i * width ) + j ))) (PreH16 : (((i * width ) + j ) <= (width * width ))) (PreH17 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH18 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH19 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH21 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> (0 + (Znth (((i * width ) + j ) - 1 ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition P2822_prepare_safety_wit_112 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <= 0)) (PreH2 : (i > 0)) (PreH3 : (j <= i)) (PreH4 : (j = 0)) (PreH5 : (j <= i)) (PreH6 : (j <= limit)) (PreH7 : (0 <= limit)) (PreH8 : (limit <= 2000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 21)) (PreH11 : (width = (limit + 1 ))) (PreH12 : (0 <= i)) (PreH13 : (i <= limit)) (PreH14 : (0 <= j)) (PreH15 : (j <= width)) (PreH16 : (0 <= ((i * width ) + j ))) (PreH17 : (((i * width ) + j ) <= (width * width ))) (PreH18 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH19 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH20 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH21 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> (0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 1)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition P2822_prepare_safety_wit_113 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <= 0)) (PreH2 : (i <= 0)) (PreH3 : (j <= i)) (PreH4 : (j = 0)) (PreH5 : (j <= i)) (PreH6 : (j <= limit)) (PreH7 : (0 <= limit)) (PreH8 : (limit <= 2000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 21)) (PreH11 : (width = (limit + 1 ))) (PreH12 : (0 <= i)) (PreH13 : (i <= limit)) (PreH14 : (0 <= j)) (PreH15 : (j <= width)) (PreH16 : (0 <= ((i * width ) + j ))) (PreH17 : (((i * width ) + j ) <= (width * width ))) (PreH18 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH19 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH20 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH21 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((( &( "count" ) )) # Int  |-> 0)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 1)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition P2822_prepare_safety_wit_114 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i <= 0)) (PreH2 : (j > 0)) (PreH3 : (i > 0)) (PreH4 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) = 0)) (PreH5 : (j <= i)) (PreH6 : (j <> i)) (PreH7 : (j <> 0)) (PreH8 : (j <= i)) (PreH9 : (j <= limit)) (PreH10 : (0 <= limit)) (PreH11 : (limit <= 2000)) (PreH12 : (2 <= k)) (PreH13 : (k <= 21)) (PreH14 : (width = (limit + 1 ))) (PreH15 : (0 <= i)) (PreH16 : (i <= limit)) (PreH17 : (0 <= j)) (PreH18 : (j <= width)) (PreH19 : (0 <= ((i * width ) + j ))) (PreH20 : (((i * width ) + j ) <= (width * width ))) (PreH21 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH22 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH23 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH24 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH25 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> ((1 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ False ”
.

Definition P2822_prepare_safety_wit_115 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i <= 0)) (PreH2 : (j > 0)) (PreH3 : (i > 0)) (PreH4 : (j > i)) (PreH5 : (j > i)) (PreH6 : (j <= limit)) (PreH7 : (0 <= limit)) (PreH8 : (limit <= 2000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 21)) (PreH11 : (width = (limit + 1 ))) (PreH12 : (0 <= i)) (PreH13 : (i <= limit)) (PreH14 : (0 <= j)) (PreH15 : (j <= width)) (PreH16 : (0 <= ((i * width ) + j ))) (PreH17 : (((i * width ) + j ) <= (width * width ))) (PreH18 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH19 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH20 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH21 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> ((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ False ”
.

Definition P2822_prepare_safety_wit_116 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i <= 0)) (PreH2 : (j > 0)) (PreH3 : (i > 0)) (PreH4 : (j <= i)) (PreH5 : (j = i)) (PreH6 : (j <> 0)) (PreH7 : (j <= i)) (PreH8 : (j <= limit)) (PreH9 : (0 <= limit)) (PreH10 : (limit <= 2000)) (PreH11 : (2 <= k)) (PreH12 : (k <= 21)) (PreH13 : (width = (limit + 1 ))) (PreH14 : (0 <= i)) (PreH15 : (i <= limit)) (PreH16 : (0 <= j)) (PreH17 : (j <= width)) (PreH18 : (0 <= ((i * width ) + j ))) (PreH19 : (((i * width ) + j ) <= (width * width ))) (PreH20 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH21 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH22 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH24 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> ((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 1)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ False ”
.

Definition P2822_prepare_safety_wit_117 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i <= 0)) (PreH2 : (j > 0)) (PreH3 : (i > 0)) (PreH4 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) <> 0)) (PreH5 : (j <= i)) (PreH6 : (j <> i)) (PreH7 : (j <> 0)) (PreH8 : (j <= i)) (PreH9 : (j <= limit)) (PreH10 : (0 <= limit)) (PreH11 : (limit <= 2000)) (PreH12 : (2 <= k)) (PreH13 : (k <= 21)) (PreH14 : (width = (limit + 1 ))) (PreH15 : (0 <= i)) (PreH16 : (i <= limit)) (PreH17 : (0 <= j)) (PreH18 : (j <= width)) (PreH19 : (0 <= ((i * width ) + j ))) (PreH20 : (((i * width ) + j ) <= (width * width ))) (PreH21 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH22 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH23 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH24 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH25 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> ((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ False ”
.

Definition P2822_prepare_safety_wit_118 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i > 0)) (PreH2 : (j > 0)) (PreH3 : (i <= 0)) (PreH4 : (j > i)) (PreH5 : (j > i)) (PreH6 : (j <= limit)) (PreH7 : (0 <= limit)) (PreH8 : (limit <= 2000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 21)) (PreH11 : (width = (limit + 1 ))) (PreH12 : (0 <= i)) (PreH13 : (i <= limit)) (PreH14 : (0 <= j)) (PreH15 : (j <= width)) (PreH16 : (0 <= ((i * width ) + j ))) (PreH17 : (((i * width ) + j ) <= (width * width ))) (PreH18 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH19 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH20 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH21 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> (0 + (Znth (((i * width ) + j ) - 1 ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ False ”
.

Definition P2822_prepare_safety_wit_119 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i <= 0)) (PreH2 : (j <= 0)) (PreH3 : (i > 0)) (PreH4 : (j <= i)) (PreH5 : (j = 0)) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : (0 <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i <= limit)) (PreH15 : (0 <= j)) (PreH16 : (j <= width)) (PreH17 : (0 <= ((i * width ) + j ))) (PreH18 : (((i * width ) + j ) <= (width * width ))) (PreH19 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH20 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH21 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> (0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 1)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ False ”
.

Definition P2822_prepare_safety_wit_120 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i > 0)) (PreH2 : (j <= 0)) (PreH3 : (i <= 0)) (PreH4 : (j <= i)) (PreH5 : (j = 0)) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : (0 <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i <= limit)) (PreH15 : (0 <= j)) (PreH16 : (j <= width)) (PreH17 : (0 <= ((i * width ) + j ))) (PreH18 : (((i * width ) + j ) <= (width * width ))) (PreH19 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH20 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH21 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((( &( "count" ) )) # Int  |-> 0)
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 1)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ False ”
.

Definition P2822_prepare_safety_wit_121 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i > 0)) (PreH2 : (j <= 0)) (PreH3 : (i > 0)) (PreH4 : (j <= i)) (PreH5 : (j = 0)) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : (0 <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i <= limit)) (PreH15 : (0 <= j)) (PreH16 : (j <= width)) (PreH17 : (0 <= ((i * width ) + j ))) (PreH18 : (((i * width ) + j ) <= (width * width ))) (PreH19 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH20 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH21 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> (0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 1)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition P2822_prepare_safety_wit_122 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i > 0)) (PreH2 : (j > 0)) (PreH3 : (i > 0)) (PreH4 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) <> 0)) (PreH5 : (j <= i)) (PreH6 : (j <> i)) (PreH7 : (j <> 0)) (PreH8 : (j <= i)) (PreH9 : (j <= limit)) (PreH10 : (0 <= limit)) (PreH11 : (limit <= 2000)) (PreH12 : (2 <= k)) (PreH13 : (k <= 21)) (PreH14 : (width = (limit + 1 ))) (PreH15 : (0 <= i)) (PreH16 : (i <= limit)) (PreH17 : (0 <= j)) (PreH18 : (j <= width)) (PreH19 : (0 <= ((i * width ) + j ))) (PreH20 : (((i * width ) + j ) <= (width * width ))) (PreH21 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH22 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH23 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH24 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH25 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> ((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition P2822_prepare_safety_wit_123 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i > 0)) (PreH2 : (j > 0)) (PreH3 : (i > 0)) (PreH4 : (j <= i)) (PreH5 : (j = i)) (PreH6 : (j <> 0)) (PreH7 : (j <= i)) (PreH8 : (j <= limit)) (PreH9 : (0 <= limit)) (PreH10 : (limit <= 2000)) (PreH11 : (2 <= k)) (PreH12 : (k <= 21)) (PreH13 : (width = (limit + 1 ))) (PreH14 : (0 <= i)) (PreH15 : (i <= limit)) (PreH16 : (0 <= j)) (PreH17 : (j <= width)) (PreH18 : (0 <= ((i * width ) + j ))) (PreH19 : (((i * width ) + j ) <= (width * width ))) (PreH20 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH21 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH22 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH24 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> ((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 1)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition P2822_prepare_safety_wit_124 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i > 0)) (PreH2 : (j > 0)) (PreH3 : (i > 0)) (PreH4 : (j > i)) (PreH5 : (j > i)) (PreH6 : (j <= limit)) (PreH7 : (0 <= limit)) (PreH8 : (limit <= 2000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 21)) (PreH11 : (width = (limit + 1 ))) (PreH12 : (0 <= i)) (PreH13 : (i <= limit)) (PreH14 : (0 <= j)) (PreH15 : (j <= width)) (PreH16 : (0 <= ((i * width ) + j ))) (PreH17 : (((i * width ) + j ) <= (width * width ))) (PreH18 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH19 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH20 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH21 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> ((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition P2822_prepare_safety_wit_125 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i > 0)) (PreH2 : (j > 0)) (PreH3 : (i > 0)) (PreH4 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) = 0)) (PreH5 : (j <= i)) (PreH6 : (j <> i)) (PreH7 : (j <> 0)) (PreH8 : (j <= i)) (PreH9 : (j <= limit)) (PreH10 : (0 <= limit)) (PreH11 : (limit <= 2000)) (PreH12 : (2 <= k)) (PreH13 : (k <= 21)) (PreH14 : (width = (limit + 1 ))) (PreH15 : (0 <= i)) (PreH16 : (i <= limit)) (PreH17 : (0 <= j)) (PreH18 : (j <= width)) (PreH19 : (0 <= ((i * width ) + j ))) (PreH20 : (((i * width ) + j ) <= (width * width ))) (PreH21 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH22 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH23 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH24 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH25 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> ((1 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition P2822_prepare_safety_wit_126 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j <= 0)) (PreH4 : (i > 0)) (PreH5 : (j <= i)) (PreH6 : (j = 0)) (PreH7 : (j <= i)) (PreH8 : (j <= limit)) (PreH9 : (0 <= limit)) (PreH10 : (limit <= 2000)) (PreH11 : (2 <= k)) (PreH12 : (k <= 21)) (PreH13 : (width = (limit + 1 ))) (PreH14 : (0 <= i)) (PreH15 : (i <= limit)) (PreH16 : (0 <= j)) (PreH17 : (j <= width)) (PreH18 : (0 <= ((i * width ) + j ))) (PreH19 : (((i * width ) + j ) <= (width * width ))) (PreH20 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH21 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH22 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH24 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> (0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 1)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ False ”
.

Definition P2822_prepare_safety_wit_127 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <= 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) <> 0)) (PreH6 : (j <= i)) (PreH7 : (j <> i)) (PreH8 : (j <> 0)) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : (0 <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1 ))) (PreH16 : (0 <= i)) (PreH17 : (i <= limit)) (PreH18 : (0 <= j)) (PreH19 : (j <= width)) (PreH20 : (0 <= ((i * width ) + j ))) (PreH21 : (((i * width ) + j ) <= (width * width ))) (PreH22 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH23 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH24 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH25 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH26 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> ((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ False ”
.

Definition P2822_prepare_safety_wit_128 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <= 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : (j <= i)) (PreH6 : (j = i)) (PreH7 : (j <> 0)) (PreH8 : (j <= i)) (PreH9 : (j <= limit)) (PreH10 : (0 <= limit)) (PreH11 : (limit <= 2000)) (PreH12 : (2 <= k)) (PreH13 : (k <= 21)) (PreH14 : (width = (limit + 1 ))) (PreH15 : (0 <= i)) (PreH16 : (i <= limit)) (PreH17 : (0 <= j)) (PreH18 : (j <= width)) (PreH19 : (0 <= ((i * width ) + j ))) (PreH20 : (((i * width ) + j ) <= (width * width ))) (PreH21 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH22 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH23 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH24 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH25 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> ((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 1)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ False ”
.

Definition P2822_prepare_safety_wit_129 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <= 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : (j > i)) (PreH6 : (j > i)) (PreH7 : (j <= limit)) (PreH8 : (0 <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i <= limit)) (PreH15 : (0 <= j)) (PreH16 : (j <= width)) (PreH17 : (0 <= ((i * width ) + j ))) (PreH18 : (((i * width ) + j ) <= (width * width ))) (PreH19 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH20 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH21 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> ((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ False ”
.

Definition P2822_prepare_safety_wit_130 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <= 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) = 0)) (PreH6 : (j <= i)) (PreH7 : (j <> i)) (PreH8 : (j <> 0)) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : (0 <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1 ))) (PreH16 : (0 <= i)) (PreH17 : (i <= limit)) (PreH18 : (0 <= j)) (PreH19 : (j <= width)) (PreH20 : (0 <= ((i * width ) + j ))) (PreH21 : (((i * width ) + j ) <= (width * width ))) (PreH22 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH23 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH24 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH25 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH26 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> ((1 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ False ”
.

Definition P2822_prepare_safety_wit_131 :=
(
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) = 0)) (PreH6 : (j <= i)) (PreH7 : (j <> i)) (PreH8 : (j <> 0)) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : (0 <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1 ))) (PreH16 : (0 <= i)) (PreH17 : (i <= limit)) (PreH18 : (0 <= j)) (PreH19 : (j <= width)) (PreH20 : (0 <= ((i * width ) + j ))) (PreH21 : (((i * width ) + j ) <= (width * width ))) (PreH22 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH23 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH24 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH25 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH26 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> ((1 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((((1 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ) - (Znth ((((i - 1 ) * width ) + j ) - 1 ) counts 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((1 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ) - (Znth ((((i - 1 ) * width ) + j ) - 1 ) counts 0) )) ”
) \/
(
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) = 0)) (PreH6 : (j <= i)) (PreH7 : (j <> i)) (PreH8 : (j <> 0)) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : (0 <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1 ))) (PreH16 : (0 <= i)) (PreH17 : (i <= limit)) (PreH18 : (0 <= j)) (PreH19 : (j <= width)) (PreH20 : (0 <= ((i * width ) + j ))) (PreH21 : (((i * width ) + j ) <= (width * width ))) (PreH22 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH23 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH24 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH25 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH26 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> ((1 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((((1 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ) - (Znth ((((i - 1 ) * width ) + j ) - 1 ) counts 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((1 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ) - (Znth ((((i - 1 ) * width ) + j ) - 1 ) counts 0) )) ”
).

Definition P2822_prepare_safety_wit_131_split_goal_1 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) = 0)) (PreH6 : (j <= i)) (PreH7 : (j <> i)) (PreH8 : (j <> 0)) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : (0 <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1 ))) (PreH16 : (0 <= i)) (PreH17 : (i <= limit)) (PreH18 : (0 <= j)) (PreH19 : (j <= width)) (PreH20 : (0 <= ((i * width ) + j ))) (PreH21 : (((i * width ) + j ) <= (width * width ))) (PreH22 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH23 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH24 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH25 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH26 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> ((1 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((((1 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ) - (Znth ((((i - 1 ) * width ) + j ) - 1 ) counts 0) ) <= INT_MAX) ”
.

Definition P2822_prepare_safety_wit_131_split_goal_2 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) = 0)) (PreH6 : (j <= i)) (PreH7 : (j <> i)) (PreH8 : (j <> 0)) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : (0 <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1 ))) (PreH16 : (0 <= i)) (PreH17 : (i <= limit)) (PreH18 : (0 <= j)) (PreH19 : (j <= width)) (PreH20 : (0 <= ((i * width ) + j ))) (PreH21 : (((i * width ) + j ) <= (width * width ))) (PreH22 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH23 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH24 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH25 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH26 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> ((1 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((INT_MIN) <= (((1 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ) - (Znth ((((i - 1 ) * width ) + j ) - 1 ) counts 0) )) ”
.

Definition P2822_prepare_safety_wit_132 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) = 0)) (PreH6 : (j <= i)) (PreH7 : (j <> i)) (PreH8 : (j <> 0)) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : (0 <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1 ))) (PreH16 : (0 <= i)) (PreH17 : (i <= limit)) (PreH18 : (0 <= j)) (PreH19 : (j <= width)) (PreH20 : (0 <= ((i * width ) + j ))) (PreH21 : (((i * width ) + j ) <= (width * width ))) (PreH22 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH23 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH24 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH25 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH26 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> ((1 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (((((i - 1 ) * width ) + j ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((i - 1 ) * width ) + j ) - 1 )) ”
.

Definition P2822_prepare_safety_wit_133 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) = 0)) (PreH6 : (j <= i)) (PreH7 : (j <> i)) (PreH8 : (j <> 0)) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : (0 <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1 ))) (PreH16 : (0 <= i)) (PreH17 : (i <= limit)) (PreH18 : (0 <= j)) (PreH19 : (j <= width)) (PreH20 : (0 <= ((i * width ) + j ))) (PreH21 : (((i * width ) + j ) <= (width * width ))) (PreH22 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH23 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH24 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH25 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH26 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> ((1 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((((i - 1 ) * width ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((i - 1 ) * width ) + j )) ”
.

Definition P2822_prepare_safety_wit_134 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) = 0)) (PreH6 : (j <= i)) (PreH7 : (j <> i)) (PreH8 : (j <> 0)) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : (0 <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1 ))) (PreH16 : (0 <= i)) (PreH17 : (i <= limit)) (PreH18 : (0 <= j)) (PreH19 : (j <= width)) (PreH20 : (0 <= ((i * width ) + j ))) (PreH21 : (((i * width ) + j ) <= (width * width ))) (PreH22 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH23 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH24 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH25 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH26 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> ((1 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (((i - 1 ) * width ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i - 1 ) * width )) ”
.

Definition P2822_prepare_safety_wit_135 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) = 0)) (PreH6 : (j <= i)) (PreH7 : (j <> i)) (PreH8 : (j <> 0)) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : (0 <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1 ))) (PreH16 : (0 <= i)) (PreH17 : (i <= limit)) (PreH18 : (0 <= j)) (PreH19 : (j <= width)) (PreH20 : (0 <= ((i * width ) + j ))) (PreH21 : (((i * width ) + j ) <= (width * width ))) (PreH22 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH23 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH24 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH25 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH26 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> ((1 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition P2822_prepare_safety_wit_136 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) = 0)) (PreH6 : (j <= i)) (PreH7 : (j <> i)) (PreH8 : (j <> 0)) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : (0 <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1 ))) (PreH16 : (0 <= i)) (PreH17 : (i <= limit)) (PreH18 : (0 <= j)) (PreH19 : (j <= width)) (PreH20 : (0 <= ((i * width ) + j ))) (PreH21 : (((i * width ) + j ) <= (width * width ))) (PreH22 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH23 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH24 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH25 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH26 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> ((1 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P2822_prepare_safety_wit_137 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) = 0)) (PreH6 : (j <= i)) (PreH7 : (j <> i)) (PreH8 : (j <> 0)) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : (0 <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1 ))) (PreH16 : (0 <= i)) (PreH17 : (i <= limit)) (PreH18 : (0 <= j)) (PreH19 : (j <= width)) (PreH20 : (0 <= ((i * width ) + j ))) (PreH21 : (((i * width ) + j ) <= (width * width ))) (PreH22 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH23 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH24 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH25 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH26 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> ((1 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P2822_prepare_safety_wit_138 :=
(
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : (j > i)) (PreH6 : (j > i)) (PreH7 : (j <= limit)) (PreH8 : (0 <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i <= limit)) (PreH15 : (0 <= j)) (PreH16 : (j <= width)) (PreH17 : (0 <= ((i * width ) + j ))) (PreH18 : (((i * width ) + j ) <= (width * width ))) (PreH19 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH20 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH21 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> ((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ) - (Znth ((((i - 1 ) * width ) + j ) - 1 ) counts 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ) - (Znth ((((i - 1 ) * width ) + j ) - 1 ) counts 0) )) ”
) \/
(
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : (j > i)) (PreH6 : (j > i)) (PreH7 : (j <= limit)) (PreH8 : (0 <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i <= limit)) (PreH15 : (0 <= j)) (PreH16 : (j <= width)) (PreH17 : (0 <= ((i * width ) + j ))) (PreH18 : (((i * width ) + j ) <= (width * width ))) (PreH19 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH20 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH21 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> ((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ) - (Znth ((((i - 1 ) * width ) + j ) - 1 ) counts 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ) - (Znth ((((i - 1 ) * width ) + j ) - 1 ) counts 0) )) ”
).

Definition P2822_prepare_safety_wit_138_split_goal_1 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : (j > i)) (PreH6 : (j > i)) (PreH7 : (j <= limit)) (PreH8 : (0 <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i <= limit)) (PreH15 : (0 <= j)) (PreH16 : (j <= width)) (PreH17 : (0 <= ((i * width ) + j ))) (PreH18 : (((i * width ) + j ) <= (width * width ))) (PreH19 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH20 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH21 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> ((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ) - (Znth ((((i - 1 ) * width ) + j ) - 1 ) counts 0) ) <= INT_MAX) ”
.

Definition P2822_prepare_safety_wit_138_split_goal_2 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : (j > i)) (PreH6 : (j > i)) (PreH7 : (j <= limit)) (PreH8 : (0 <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i <= limit)) (PreH15 : (0 <= j)) (PreH16 : (j <= width)) (PreH17 : (0 <= ((i * width ) + j ))) (PreH18 : (((i * width ) + j ) <= (width * width ))) (PreH19 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH20 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH21 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> ((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((INT_MIN) <= (((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ) - (Znth ((((i - 1 ) * width ) + j ) - 1 ) counts 0) )) ”
.

Definition P2822_prepare_safety_wit_139 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : (j > i)) (PreH6 : (j > i)) (PreH7 : (j <= limit)) (PreH8 : (0 <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i <= limit)) (PreH15 : (0 <= j)) (PreH16 : (j <= width)) (PreH17 : (0 <= ((i * width ) + j ))) (PreH18 : (((i * width ) + j ) <= (width * width ))) (PreH19 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH20 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH21 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> ((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (((((i - 1 ) * width ) + j ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((i - 1 ) * width ) + j ) - 1 )) ”
.

Definition P2822_prepare_safety_wit_140 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : (j > i)) (PreH6 : (j > i)) (PreH7 : (j <= limit)) (PreH8 : (0 <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i <= limit)) (PreH15 : (0 <= j)) (PreH16 : (j <= width)) (PreH17 : (0 <= ((i * width ) + j ))) (PreH18 : (((i * width ) + j ) <= (width * width ))) (PreH19 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH20 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH21 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> ((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((((i - 1 ) * width ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((i - 1 ) * width ) + j )) ”
.

Definition P2822_prepare_safety_wit_141 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : (j > i)) (PreH6 : (j > i)) (PreH7 : (j <= limit)) (PreH8 : (0 <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i <= limit)) (PreH15 : (0 <= j)) (PreH16 : (j <= width)) (PreH17 : (0 <= ((i * width ) + j ))) (PreH18 : (((i * width ) + j ) <= (width * width ))) (PreH19 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH20 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH21 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> ((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (((i - 1 ) * width ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i - 1 ) * width )) ”
.

Definition P2822_prepare_safety_wit_142 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : (j > i)) (PreH6 : (j > i)) (PreH7 : (j <= limit)) (PreH8 : (0 <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i <= limit)) (PreH15 : (0 <= j)) (PreH16 : (j <= width)) (PreH17 : (0 <= ((i * width ) + j ))) (PreH18 : (((i * width ) + j ) <= (width * width ))) (PreH19 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH20 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH21 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> ((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition P2822_prepare_safety_wit_143 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : (j > i)) (PreH6 : (j > i)) (PreH7 : (j <= limit)) (PreH8 : (0 <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i <= limit)) (PreH15 : (0 <= j)) (PreH16 : (j <= width)) (PreH17 : (0 <= ((i * width ) + j ))) (PreH18 : (((i * width ) + j ) <= (width * width ))) (PreH19 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH20 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH21 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> ((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P2822_prepare_safety_wit_144 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : (j > i)) (PreH6 : (j > i)) (PreH7 : (j <= limit)) (PreH8 : (0 <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i <= limit)) (PreH15 : (0 <= j)) (PreH16 : (j <= width)) (PreH17 : (0 <= ((i * width ) + j ))) (PreH18 : (((i * width ) + j ) <= (width * width ))) (PreH19 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH20 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH21 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> ((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P2822_prepare_safety_wit_145 :=
(
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : (j <= i)) (PreH6 : (j = i)) (PreH7 : (j <> 0)) (PreH8 : (j <= i)) (PreH9 : (j <= limit)) (PreH10 : (0 <= limit)) (PreH11 : (limit <= 2000)) (PreH12 : (2 <= k)) (PreH13 : (k <= 21)) (PreH14 : (width = (limit + 1 ))) (PreH15 : (0 <= i)) (PreH16 : (i <= limit)) (PreH17 : (0 <= j)) (PreH18 : (j <= width)) (PreH19 : (0 <= ((i * width ) + j ))) (PreH20 : (((i * width ) + j ) <= (width * width ))) (PreH21 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH22 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH23 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH24 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH25 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> ((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 1)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ) - (Znth ((((i - 1 ) * width ) + j ) - 1 ) counts 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ) - (Znth ((((i - 1 ) * width ) + j ) - 1 ) counts 0) )) ”
) \/
(
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : (j <= i)) (PreH6 : (j = i)) (PreH7 : (j <> 0)) (PreH8 : (j <= i)) (PreH9 : (j <= limit)) (PreH10 : (0 <= limit)) (PreH11 : (limit <= 2000)) (PreH12 : (2 <= k)) (PreH13 : (k <= 21)) (PreH14 : (width = (limit + 1 ))) (PreH15 : (0 <= i)) (PreH16 : (i <= limit)) (PreH17 : (0 <= j)) (PreH18 : (j <= width)) (PreH19 : (0 <= ((i * width ) + j ))) (PreH20 : (((i * width ) + j ) <= (width * width ))) (PreH21 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH22 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH23 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH24 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH25 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> ((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 1)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ) - (Znth ((((i - 1 ) * width ) + j ) - 1 ) counts 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ) - (Znth ((((i - 1 ) * width ) + j ) - 1 ) counts 0) )) ”
).

Definition P2822_prepare_safety_wit_145_split_goal_1 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : (j <= i)) (PreH6 : (j = i)) (PreH7 : (j <> 0)) (PreH8 : (j <= i)) (PreH9 : (j <= limit)) (PreH10 : (0 <= limit)) (PreH11 : (limit <= 2000)) (PreH12 : (2 <= k)) (PreH13 : (k <= 21)) (PreH14 : (width = (limit + 1 ))) (PreH15 : (0 <= i)) (PreH16 : (i <= limit)) (PreH17 : (0 <= j)) (PreH18 : (j <= width)) (PreH19 : (0 <= ((i * width ) + j ))) (PreH20 : (((i * width ) + j ) <= (width * width ))) (PreH21 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH22 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH23 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH24 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH25 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> ((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 1)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ) - (Znth ((((i - 1 ) * width ) + j ) - 1 ) counts 0) ) <= INT_MAX) ”
.

Definition P2822_prepare_safety_wit_145_split_goal_2 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : (j <= i)) (PreH6 : (j = i)) (PreH7 : (j <> 0)) (PreH8 : (j <= i)) (PreH9 : (j <= limit)) (PreH10 : (0 <= limit)) (PreH11 : (limit <= 2000)) (PreH12 : (2 <= k)) (PreH13 : (k <= 21)) (PreH14 : (width = (limit + 1 ))) (PreH15 : (0 <= i)) (PreH16 : (i <= limit)) (PreH17 : (0 <= j)) (PreH18 : (j <= width)) (PreH19 : (0 <= ((i * width ) + j ))) (PreH20 : (((i * width ) + j ) <= (width * width ))) (PreH21 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH22 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH23 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH24 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH25 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> ((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 1)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((INT_MIN) <= (((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ) - (Znth ((((i - 1 ) * width ) + j ) - 1 ) counts 0) )) ”
.

Definition P2822_prepare_safety_wit_146 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : (j <= i)) (PreH6 : (j = i)) (PreH7 : (j <> 0)) (PreH8 : (j <= i)) (PreH9 : (j <= limit)) (PreH10 : (0 <= limit)) (PreH11 : (limit <= 2000)) (PreH12 : (2 <= k)) (PreH13 : (k <= 21)) (PreH14 : (width = (limit + 1 ))) (PreH15 : (0 <= i)) (PreH16 : (i <= limit)) (PreH17 : (0 <= j)) (PreH18 : (j <= width)) (PreH19 : (0 <= ((i * width ) + j ))) (PreH20 : (((i * width ) + j ) <= (width * width ))) (PreH21 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH22 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH23 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH24 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH25 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> ((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 1)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (((((i - 1 ) * width ) + j ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((i - 1 ) * width ) + j ) - 1 )) ”
.

Definition P2822_prepare_safety_wit_147 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : (j <= i)) (PreH6 : (j = i)) (PreH7 : (j <> 0)) (PreH8 : (j <= i)) (PreH9 : (j <= limit)) (PreH10 : (0 <= limit)) (PreH11 : (limit <= 2000)) (PreH12 : (2 <= k)) (PreH13 : (k <= 21)) (PreH14 : (width = (limit + 1 ))) (PreH15 : (0 <= i)) (PreH16 : (i <= limit)) (PreH17 : (0 <= j)) (PreH18 : (j <= width)) (PreH19 : (0 <= ((i * width ) + j ))) (PreH20 : (((i * width ) + j ) <= (width * width ))) (PreH21 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH22 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH23 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH24 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH25 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> ((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 1)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((((i - 1 ) * width ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((i - 1 ) * width ) + j )) ”
.

Definition P2822_prepare_safety_wit_148 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : (j <= i)) (PreH6 : (j = i)) (PreH7 : (j <> 0)) (PreH8 : (j <= i)) (PreH9 : (j <= limit)) (PreH10 : (0 <= limit)) (PreH11 : (limit <= 2000)) (PreH12 : (2 <= k)) (PreH13 : (k <= 21)) (PreH14 : (width = (limit + 1 ))) (PreH15 : (0 <= i)) (PreH16 : (i <= limit)) (PreH17 : (0 <= j)) (PreH18 : (j <= width)) (PreH19 : (0 <= ((i * width ) + j ))) (PreH20 : (((i * width ) + j ) <= (width * width ))) (PreH21 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH22 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH23 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH24 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH25 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> ((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 1)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (((i - 1 ) * width ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i - 1 ) * width )) ”
.

Definition P2822_prepare_safety_wit_149 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : (j <= i)) (PreH6 : (j = i)) (PreH7 : (j <> 0)) (PreH8 : (j <= i)) (PreH9 : (j <= limit)) (PreH10 : (0 <= limit)) (PreH11 : (limit <= 2000)) (PreH12 : (2 <= k)) (PreH13 : (k <= 21)) (PreH14 : (width = (limit + 1 ))) (PreH15 : (0 <= i)) (PreH16 : (i <= limit)) (PreH17 : (0 <= j)) (PreH18 : (j <= width)) (PreH19 : (0 <= ((i * width ) + j ))) (PreH20 : (((i * width ) + j ) <= (width * width ))) (PreH21 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH22 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH23 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH24 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH25 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> ((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 1)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition P2822_prepare_safety_wit_150 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : (j <= i)) (PreH6 : (j = i)) (PreH7 : (j <> 0)) (PreH8 : (j <= i)) (PreH9 : (j <= limit)) (PreH10 : (0 <= limit)) (PreH11 : (limit <= 2000)) (PreH12 : (2 <= k)) (PreH13 : (k <= 21)) (PreH14 : (width = (limit + 1 ))) (PreH15 : (0 <= i)) (PreH16 : (i <= limit)) (PreH17 : (0 <= j)) (PreH18 : (j <= width)) (PreH19 : (0 <= ((i * width ) + j ))) (PreH20 : (((i * width ) + j ) <= (width * width ))) (PreH21 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH22 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH23 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH24 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH25 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> ((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 1)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P2822_prepare_safety_wit_151 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : (j <= i)) (PreH6 : (j = i)) (PreH7 : (j <> 0)) (PreH8 : (j <= i)) (PreH9 : (j <= limit)) (PreH10 : (0 <= limit)) (PreH11 : (limit <= 2000)) (PreH12 : (2 <= k)) (PreH13 : (k <= 21)) (PreH14 : (width = (limit + 1 ))) (PreH15 : (0 <= i)) (PreH16 : (i <= limit)) (PreH17 : (0 <= j)) (PreH18 : (j <= width)) (PreH19 : (0 <= ((i * width ) + j ))) (PreH20 : (((i * width ) + j ) <= (width * width ))) (PreH21 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH22 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH23 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH24 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH25 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> ((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> 1)
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P2822_prepare_safety_wit_152 :=
(
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) <> 0)) (PreH6 : (j <= i)) (PreH7 : (j <> i)) (PreH8 : (j <> 0)) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : (0 <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1 ))) (PreH16 : (0 <= i)) (PreH17 : (i <= limit)) (PreH18 : (0 <= j)) (PreH19 : (j <= width)) (PreH20 : (0 <= ((i * width ) + j ))) (PreH21 : (((i * width ) + j ) <= (width * width ))) (PreH22 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH23 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH24 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH25 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH26 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> ((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ) - (Znth ((((i - 1 ) * width ) + j ) - 1 ) counts 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ) - (Znth ((((i - 1 ) * width ) + j ) - 1 ) counts 0) )) ”
) \/
(
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) <> 0)) (PreH6 : (j <= i)) (PreH7 : (j <> i)) (PreH8 : (j <> 0)) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : (0 <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1 ))) (PreH16 : (0 <= i)) (PreH17 : (i <= limit)) (PreH18 : (0 <= j)) (PreH19 : (j <= width)) (PreH20 : (0 <= ((i * width ) + j ))) (PreH21 : (((i * width ) + j ) <= (width * width ))) (PreH22 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH23 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH24 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH25 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH26 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> ((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ) - (Znth ((((i - 1 ) * width ) + j ) - 1 ) counts 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ) - (Znth ((((i - 1 ) * width ) + j ) - 1 ) counts 0) )) ”
).

Definition P2822_prepare_safety_wit_152_split_goal_1 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) <> 0)) (PreH6 : (j <= i)) (PreH7 : (j <> i)) (PreH8 : (j <> 0)) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : (0 <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1 ))) (PreH16 : (0 <= i)) (PreH17 : (i <= limit)) (PreH18 : (0 <= j)) (PreH19 : (j <= width)) (PreH20 : (0 <= ((i * width ) + j ))) (PreH21 : (((i * width ) + j ) <= (width * width ))) (PreH22 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH23 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH24 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH25 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH26 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> ((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ) - (Znth ((((i - 1 ) * width ) + j ) - 1 ) counts 0) ) <= INT_MAX) ”
.

Definition P2822_prepare_safety_wit_152_split_goal_2 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) <> 0)) (PreH6 : (j <= i)) (PreH7 : (j <> i)) (PreH8 : (j <> 0)) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : (0 <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1 ))) (PreH16 : (0 <= i)) (PreH17 : (i <= limit)) (PreH18 : (0 <= j)) (PreH19 : (j <= width)) (PreH20 : (0 <= ((i * width ) + j ))) (PreH21 : (((i * width ) + j ) <= (width * width ))) (PreH22 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH23 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH24 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH25 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH26 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> ((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((INT_MIN) <= (((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ) - (Znth ((((i - 1 ) * width ) + j ) - 1 ) counts 0) )) ”
.

Definition P2822_prepare_safety_wit_153 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) <> 0)) (PreH6 : (j <= i)) (PreH7 : (j <> i)) (PreH8 : (j <> 0)) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : (0 <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1 ))) (PreH16 : (0 <= i)) (PreH17 : (i <= limit)) (PreH18 : (0 <= j)) (PreH19 : (j <= width)) (PreH20 : (0 <= ((i * width ) + j ))) (PreH21 : (((i * width ) + j ) <= (width * width ))) (PreH22 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH23 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH24 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH25 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH26 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> ((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (((((i - 1 ) * width ) + j ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((i - 1 ) * width ) + j ) - 1 )) ”
.

Definition P2822_prepare_safety_wit_154 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) <> 0)) (PreH6 : (j <= i)) (PreH7 : (j <> i)) (PreH8 : (j <> 0)) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : (0 <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1 ))) (PreH16 : (0 <= i)) (PreH17 : (i <= limit)) (PreH18 : (0 <= j)) (PreH19 : (j <= width)) (PreH20 : (0 <= ((i * width ) + j ))) (PreH21 : (((i * width ) + j ) <= (width * width ))) (PreH22 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH23 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH24 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH25 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH26 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> ((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((((i - 1 ) * width ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((i - 1 ) * width ) + j )) ”
.

Definition P2822_prepare_safety_wit_155 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) <> 0)) (PreH6 : (j <= i)) (PreH7 : (j <> i)) (PreH8 : (j <> 0)) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : (0 <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1 ))) (PreH16 : (0 <= i)) (PreH17 : (i <= limit)) (PreH18 : (0 <= j)) (PreH19 : (j <= width)) (PreH20 : (0 <= ((i * width ) + j ))) (PreH21 : (((i * width ) + j ) <= (width * width ))) (PreH22 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH23 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH24 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH25 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH26 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> ((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (((i - 1 ) * width ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i - 1 ) * width )) ”
.

Definition P2822_prepare_safety_wit_156 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) <> 0)) (PreH6 : (j <= i)) (PreH7 : (j <> i)) (PreH8 : (j <> 0)) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : (0 <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1 ))) (PreH16 : (0 <= i)) (PreH17 : (i <= limit)) (PreH18 : (0 <= j)) (PreH19 : (j <= width)) (PreH20 : (0 <= ((i * width ) + j ))) (PreH21 : (((i * width ) + j ) <= (width * width ))) (PreH22 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH23 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH24 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH25 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH26 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> ((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition P2822_prepare_safety_wit_157 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) <> 0)) (PreH6 : (j <= i)) (PreH7 : (j <> i)) (PreH8 : (j <> 0)) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : (0 <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1 ))) (PreH16 : (0 <= i)) (PreH17 : (i <= limit)) (PreH18 : (0 <= j)) (PreH19 : (j <= width)) (PreH20 : (0 <= ((i * width ) + j ))) (PreH21 : (((i * width ) + j ) <= (width * width ))) (PreH22 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH23 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH24 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH25 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH26 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> ((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P2822_prepare_safety_wit_158 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) <> 0)) (PreH6 : (j <= i)) (PreH7 : (j <> i)) (PreH8 : (j <> 0)) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : (0 <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1 ))) (PreH16 : (0 <= i)) (PreH17 : (i <= limit)) (PreH18 : (0 <= j)) (PreH19 : (j <= width)) (PreH20 : (0 <= ((i * width ) + j ))) (PreH21 : (((i * width ) + j ) <= (width * width ))) (PreH22 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH23 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH24 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH25 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH26 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  ((( &( "count" ) )) # Int  |-> ((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ))
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "value" ) )) # Int  |-> (((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ))
  **  ((( &( "index" ) )) # Int  |-> ((i * width ) + j ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P2822_prepare_safety_wit_159 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) = 0)) (PreH6 : (j <= i)) (PreH7 : (j <> i)) (PreH8 : (j <> 0)) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : (0 <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1 ))) (PreH16 : (0 <= i)) (PreH17 : (i <= limit)) (PreH18 : (0 <= j)) (PreH19 : (j <= width)) (PreH20 : (0 <= ((i * width ) + j ))) (PreH21 : (((i * width ) + j ) <= (width * width ))) (PreH22 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH23 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH24 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH25 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH26 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((1 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ) - (Znth ((((i - 1 ) * width ) + j ) - 1 ) counts 0) )) (counts)) )
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition P2822_prepare_safety_wit_160 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) = 0)) (PreH6 : (j <= i)) (PreH7 : (j <> i)) (PreH8 : (j <> 0)) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : (0 <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1 ))) (PreH16 : (0 <= i)) (PreH17 : (i <= limit)) (PreH18 : (0 <= j)) (PreH19 : (j <= width)) (PreH20 : (0 <= ((i * width ) + j ))) (PreH21 : (((i * width ) + j ) <= (width * width ))) (PreH22 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH23 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH24 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH25 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH26 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((1 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ) - (Znth ((((i - 1 ) * width ) + j ) - 1 ) counts 0) )) (counts)) )
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P2822_prepare_safety_wit_161 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : (j > i)) (PreH6 : (j > i)) (PreH7 : (j <= limit)) (PreH8 : (0 <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i <= limit)) (PreH15 : (0 <= j)) (PreH16 : (j <= width)) (PreH17 : (0 <= ((i * width ) + j ))) (PreH18 : (((i * width ) + j ) <= (width * width ))) (PreH19 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH20 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH21 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ) - (Znth ((((i - 1 ) * width ) + j ) - 1 ) counts 0) )) (counts)) )
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (coeff)) )
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition P2822_prepare_safety_wit_162 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : (j > i)) (PreH6 : (j > i)) (PreH7 : (j <= limit)) (PreH8 : (0 <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i <= limit)) (PreH15 : (0 <= j)) (PreH16 : (j <= width)) (PreH17 : (0 <= ((i * width ) + j ))) (PreH18 : (((i * width ) + j ) <= (width * width ))) (PreH19 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH20 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH21 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ) - (Znth ((((i - 1 ) * width ) + j ) - 1 ) counts 0) )) (counts)) )
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (coeff)) )
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P2822_prepare_safety_wit_163 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : (j <= i)) (PreH6 : (j = i)) (PreH7 : (j <> 0)) (PreH8 : (j <= i)) (PreH9 : (j <= limit)) (PreH10 : (0 <= limit)) (PreH11 : (limit <= 2000)) (PreH12 : (2 <= k)) (PreH13 : (k <= 21)) (PreH14 : (width = (limit + 1 ))) (PreH15 : (0 <= i)) (PreH16 : (i <= limit)) (PreH17 : (0 <= j)) (PreH18 : (j <= width)) (PreH19 : (0 <= ((i * width ) + j ))) (PreH20 : (((i * width ) + j ) <= (width * width ))) (PreH21 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH22 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH23 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH24 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH25 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ) - (Znth ((((i - 1 ) * width ) + j ) - 1 ) counts 0) )) (counts)) )
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition P2822_prepare_safety_wit_164 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : (j <= i)) (PreH6 : (j = i)) (PreH7 : (j <> 0)) (PreH8 : (j <= i)) (PreH9 : (j <= limit)) (PreH10 : (0 <= limit)) (PreH11 : (limit <= 2000)) (PreH12 : (2 <= k)) (PreH13 : (k <= 21)) (PreH14 : (width = (limit + 1 ))) (PreH15 : (0 <= i)) (PreH16 : (i <= limit)) (PreH17 : (0 <= j)) (PreH18 : (j <= width)) (PreH19 : (0 <= ((i * width ) + j ))) (PreH20 : (((i * width ) + j ) <= (width * width ))) (PreH21 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH22 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH23 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH24 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH25 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ) - (Znth ((((i - 1 ) * width ) + j ) - 1 ) counts 0) )) (counts)) )
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P2822_prepare_safety_wit_165 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) <> 0)) (PreH6 : (j <= i)) (PreH7 : (j <> i)) (PreH8 : (j <> 0)) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : (0 <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1 ))) (PreH16 : (0 <= i)) (PreH17 : (i <= limit)) (PreH18 : (0 <= j)) (PreH19 : (j <= width)) (PreH20 : (0 <= ((i * width ) + j ))) (PreH21 : (((i * width ) + j ) <= (width * width ))) (PreH22 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH23 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH24 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH25 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH26 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ) - (Znth ((((i - 1 ) * width ) + j ) - 1 ) counts 0) )) (counts)) )
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition P2822_prepare_safety_wit_166 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) <> 0)) (PreH6 : (j <= i)) (PreH7 : (j <> i)) (PreH8 : (j <> 0)) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : (0 <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1 ))) (PreH16 : (0 <= i)) (PreH17 : (i <= limit)) (PreH18 : (0 <= j)) (PreH19 : (j <= width)) (PreH20 : (0 <= ((i * width ) + j ))) (PreH21 : (((i * width ) + j ) <= (width * width ))) (PreH22 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH23 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH24 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH25 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH26 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ) - (Znth ((((i - 1 ) * width ) + j ) - 1 ) counts 0) )) (counts)) )
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P2822_prepare_safety_wit_167 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i <= 0)) (PreH2 : (j <= 0)) (PreH3 : (i <= 0)) (PreH4 : (j <= i)) (PreH5 : (j = 0)) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : (0 <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i <= limit)) (PreH15 : (0 <= j)) (PreH16 : (j <= width)) (PreH17 : (0 <= ((i * width ) + j ))) (PreH18 : (((i * width ) + j ) <= (width * width ))) (PreH19 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH20 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH21 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (counts)) )
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition P2822_prepare_safety_wit_168 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i <= 0)) (PreH2 : (j <= 0)) (PreH3 : (i <= 0)) (PreH4 : (j <= i)) (PreH5 : (j = 0)) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : (0 <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i <= limit)) (PreH15 : (0 <= j)) (PreH16 : (j <= width)) (PreH17 : (0 <= ((i * width ) + j ))) (PreH18 : (((i * width ) + j ) <= (width * width ))) (PreH19 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH20 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH21 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (counts)) )
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P2822_prepare_safety_wit_169 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i <= 0)) (PreH2 : (j > 0)) (PreH3 : (i <= 0)) (PreH4 : (j > i)) (PreH5 : (j > i)) (PreH6 : (j <= limit)) (PreH7 : (0 <= limit)) (PreH8 : (limit <= 2000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 21)) (PreH11 : (width = (limit + 1 ))) (PreH12 : (0 <= i)) (PreH13 : (i <= limit)) (PreH14 : (0 <= j)) (PreH15 : (j <= width)) (PreH16 : (0 <= ((i * width ) + j ))) (PreH17 : (((i * width ) + j ) <= (width * width ))) (PreH18 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH19 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH20 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH21 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((0 + (Znth (((i * width ) + j ) - 1 ) counts 0) )) (counts)) )
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (coeff)) )
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition P2822_prepare_safety_wit_170 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i <= 0)) (PreH2 : (j > 0)) (PreH3 : (i <= 0)) (PreH4 : (j > i)) (PreH5 : (j > i)) (PreH6 : (j <= limit)) (PreH7 : (0 <= limit)) (PreH8 : (limit <= 2000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 21)) (PreH11 : (width = (limit + 1 ))) (PreH12 : (0 <= i)) (PreH13 : (i <= limit)) (PreH14 : (0 <= j)) (PreH15 : (j <= width)) (PreH16 : (0 <= ((i * width ) + j ))) (PreH17 : (((i * width ) + j ) <= (width * width ))) (PreH18 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH19 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH20 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH21 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((0 + (Znth (((i * width ) + j ) - 1 ) counts 0) )) (counts)) )
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (coeff)) )
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P2822_prepare_safety_wit_171 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <= 0)) (PreH2 : (i > 0)) (PreH3 : (j <= 0)) (PreH4 : (i > 0)) (PreH5 : (j <= i)) (PreH6 : (j = 0)) (PreH7 : (j <= i)) (PreH8 : (j <= limit)) (PreH9 : (0 <= limit)) (PreH10 : (limit <= 2000)) (PreH11 : (2 <= k)) (PreH12 : (k <= 21)) (PreH13 : (width = (limit + 1 ))) (PreH14 : (0 <= i)) (PreH15 : (i <= limit)) (PreH16 : (0 <= j)) (PreH17 : (j <= width)) (PreH18 : (0 <= ((i * width ) + j ))) (PreH19 : (((i * width ) + j ) <= (width * width ))) (PreH20 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH21 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH22 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH24 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) )) (counts)) )
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition P2822_prepare_safety_wit_172 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <= 0)) (PreH2 : (i > 0)) (PreH3 : (j <= 0)) (PreH4 : (i > 0)) (PreH5 : (j <= i)) (PreH6 : (j = 0)) (PreH7 : (j <= i)) (PreH8 : (j <= limit)) (PreH9 : (0 <= limit)) (PreH10 : (limit <= 2000)) (PreH11 : (2 <= k)) (PreH12 : (k <= 21)) (PreH13 : (width = (limit + 1 ))) (PreH14 : (0 <= i)) (PreH15 : (i <= limit)) (PreH16 : (0 <= j)) (PreH17 : (j <= width)) (PreH18 : (0 <= ((i * width ) + j ))) (PreH19 : (((i * width ) + j ) <= (width * width ))) (PreH20 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH21 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH22 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH24 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) )) (counts)) )
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P2822_prepare_safety_wit_173 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > limit)) (PreH2 : (0 <= limit)) (PreH3 : (limit <= 2000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 21)) (PreH6 : (width = (limit + 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i <= limit)) (PreH9 : (0 <= j)) (PreH10 : (j <= width)) (PreH11 : (0 <= ((i * width ) + j ))) (PreH12 : (((i * width ) + j ) <= (width * width ))) (PreH13 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH14 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH15 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH16 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH17 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full choose_mod (width * width ) coeff )
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition P2822_prepare_safety_wit_174 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > limit)) (PreH2 : (0 <= limit)) (PreH3 : (limit <= 2000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 21)) (PreH6 : (width = (limit + 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i <= limit)) (PreH9 : (0 <= j)) (PreH10 : (j <= width)) (PreH11 : (0 <= ((i * width ) + j ))) (PreH12 : (((i * width ) + j ) <= (width * width ))) (PreH13 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH14 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH15 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH16 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH17 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full choose_mod (width * width ) coeff )
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P2822_prepare_entail_wit_1 :=
(
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z)  (PreH1 : (0 <= limit)) (PreH2 : (limit <= 2000)) (PreH3 : (2 <= k)) (PreH4 : (k <= 21)),
  (IntArray.full_shape choose_mod ((limit + 1 ) * (limit + 1 ) ) )
  **  (IntArray.full_shape prefix ((limit + 1 ) * (limit + 1 ) ) )
|--
  EX (coeff: (@list Z))  (counts: (@list Z)) ,
  “ (0 <= limit) ”
  &&  “ (limit <= 2000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ ((limit + 1 ) = (limit + 1 )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (limit + 1 )) ”
  &&  “ (0 <= (0 * (limit + 1 ) )) ”
  &&  “ ((0 * (limit + 1 ) ) <= ((limit + 1 ) * (limit + 1 ) )) ”
  &&  “ (PascalPrefixTable limit k (0 * (limit + 1 ) ) coeff counts ) ”
  &&  (IntArray.full choose_mod ((limit + 1 ) * (limit + 1 ) ) coeff )
  **  (IntArray.full prefix ((limit + 1 ) * (limit + 1 ) ) counts )
) \/
(
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z)  (PreH1 : (0 <= limit)) (PreH2 : (limit <= 2000)) (PreH3 : (2 <= k)) (PreH4 : (k <= 21)),
  (IntArray.full_shape choose_mod ((limit + 1 ) * (limit + 1 ) ) )
  **  (IntArray.full_shape prefix ((limit + 1 ) * (limit + 1 ) ) )
|--
  EX (coeff: (@list Z))  (counts: (@list Z)) ,
  “ (0 <= limit) ”
  &&  “ (limit <= 2000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (limit + 1 )) ”
  &&  “ (0 <= (0 * (limit + 1 ) )) ”
  &&  “ ((0 * (limit + 1 ) ) <= ((limit + 1 ) * (limit + 1 ) )) ”
  &&  “ (PascalPrefixTable limit k (0 * (limit + 1 ) ) coeff counts ) ”
  &&  (IntArray.full choose_mod ((limit + 1 ) * (limit + 1 ) ) coeff )
  **  (IntArray.full prefix ((limit + 1 ) * (limit + 1 ) ) counts )
).

Definition P2822_prepare_entail_wit_2 :=
(
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z)  (PreH1 : (i <= limit)) (PreH2 : (0 <= limit)) (PreH3 : (limit <= 2000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 21)) (PreH6 : (width = (limit + 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i <= width)) (PreH9 : (0 <= (i * width ))) (PreH10 : ((i * width ) <= (width * width ))) (PreH11 : (PascalPrefixTable limit k (i * width ) coeff counts )),
  (IntArray.full choose_mod (width * width ) coeff )
  **  (IntArray.full prefix (width * width ) counts )
|--
  EX (coeff_2: (@list Z))  (counts_2: (@list Z)) ,
  “ (0 <= limit) ”
  &&  “ (limit <= 2000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (width = (limit + 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= limit) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= width) ”
  &&  “ (0 <= ((i * width ) + 0 )) ”
  &&  “ (((i * width ) + 0 ) <= (width * width )) ”
  &&  “ ((0 <= limit) -> (((i * width ) + 0 ) < (width * width ))) ”
  &&  “ ((i > 0) -> ((0 <= (((i - 1 ) * width ) + 0 )) /\ ((((i - 1 ) * width ) + 0 ) < (width * width )))) ”
  &&  “ ((0 > 0) -> ((0 <= (((i * width ) + 0 ) - 1 )) /\ ((((i * width ) + 0 ) - 1 ) < (width * width )))) ”
  &&  “ (((i > 0) /\ (0 > 0)) -> ((0 <= ((((i - 1 ) * width ) + 0 ) - 1 )) /\ (((((i - 1 ) * width ) + 0 ) - 1 ) < (width * width )))) ”
  &&  “ (PascalPrefixTable limit k ((i * width ) + 0 ) coeff_2 counts_2 ) ”
  &&  (IntArray.full choose_mod (width * width ) coeff_2 )
  **  (IntArray.full prefix (width * width ) counts_2 )
) \/
(
forall (limit: Z) (k: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z)  (PreH1 : (i <= limit)) (PreH2 : (0 <= limit)) (PreH3 : (limit <= 2000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 21)) (PreH6 : (width = (limit + 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i <= width)) (PreH9 : (0 <= (i * width ))) (PreH10 : ((i * width ) <= (width * width ))) (PreH11 : (PascalPrefixTable limit k (i * width ) coeff counts )),
  TT && emp 
|--
  “ (PascalPrefixTable limit k ((i * (limit + 1 ) ) + 0 ) coeff counts ) ”
  &&  “ ((i > 0) -> ((0 <= (((i - 1 ) * (limit + 1 ) ) + 0 )) /\ ((((i - 1 ) * (limit + 1 ) ) + 0 ) < ((limit + 1 ) * (limit + 1 ) )))) ”
  &&  “ ((0 <= limit) -> (((i * (limit + 1 ) ) + 0 ) < ((limit + 1 ) * (limit + 1 ) ))) ”
  &&  emp
).

Definition P2822_prepare_entail_wit_2_split_goal_1 :=
forall (limit: Z) (k: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z)  (PreH1 : (i <= limit)) (PreH2 : (0 <= limit)) (PreH3 : (limit <= 2000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 21)) (PreH6 : (width = (limit + 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i <= width)) (PreH9 : (0 <= (i * width ))) (PreH10 : ((i * width ) <= (width * width ))) (PreH11 : (PascalPrefixTable limit k (i * width ) coeff counts )),
  (PascalPrefixTable limit k ((i * (limit + 1 ) ) + 0 ) coeff counts )
.

Definition P2822_prepare_entail_wit_2_split_goal_2 :=
forall (limit: Z) (k: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z)  (PreH1 : (i <= limit)) (PreH2 : (0 <= limit)) (PreH3 : (limit <= 2000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 21)) (PreH6 : (width = (limit + 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i <= width)) (PreH9 : (0 <= (i * width ))) (PreH10 : ((i * width ) <= (width * width ))) (PreH11 : (PascalPrefixTable limit k (i * width ) coeff counts )),
  ((i > 0) -> ((0 <= (((i - 1 ) * (limit + 1 ) ) + 0 )) /\ ((((i - 1 ) * (limit + 1 ) ) + 0 ) < ((limit + 1 ) * (limit + 1 ) ))))
.

Definition P2822_prepare_entail_wit_2_split_goal_3 :=
forall (limit: Z) (k: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z)  (PreH1 : (i <= limit)) (PreH2 : (0 <= limit)) (PreH3 : (limit <= 2000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 21)) (PreH6 : (width = (limit + 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i <= width)) (PreH9 : (0 <= (i * width ))) (PreH10 : ((i * width ) <= (width * width ))) (PreH11 : (PascalPrefixTable limit k (i * width ) coeff counts )),
  ((0 <= limit) -> (((i * (limit + 1 ) ) + 0 ) < ((limit + 1 ) * (limit + 1 ) )))
.

Definition P2822_prepare_entail_wit_3_1 :=
(
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) = 0)) (PreH6 : (j <= i)) (PreH7 : (j <> i)) (PreH8 : (j <> 0)) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : (0 <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1 ))) (PreH16 : (0 <= i)) (PreH17 : (i <= limit)) (PreH18 : (0 <= j)) (PreH19 : (j <= width)) (PreH20 : (0 <= ((i * width ) + j ))) (PreH21 : (((i * width ) + j ) <= (width * width ))) (PreH22 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH23 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH24 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH25 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH26 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((1 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ) - (Znth ((((i - 1 ) * width ) + j ) - 1 ) counts 0) )) (counts)) )
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
|--
  EX (coeff_2: (@list Z))  (counts_2: (@list Z)) ,
  “ (0 <= limit) ”
  &&  “ (limit <= 2000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (width = (limit + 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= limit) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= width) ”
  &&  “ (0 <= ((i * width ) + (j + 1 ) )) ”
  &&  “ (((i * width ) + (j + 1 ) ) <= (width * width )) ”
  &&  “ (((j + 1 ) <= limit) -> (((i * width ) + (j + 1 ) ) < (width * width ))) ”
  &&  “ ((i > 0) -> ((0 <= (((i - 1 ) * width ) + (j + 1 ) )) /\ ((((i - 1 ) * width ) + (j + 1 ) ) < (width * width )))) ”
  &&  “ (((j + 1 ) > 0) -> ((0 <= (((i * width ) + (j + 1 ) ) - 1 )) /\ ((((i * width ) + (j + 1 ) ) - 1 ) < (width * width )))) ”
  &&  “ (((i > 0) /\ ((j + 1 ) > 0)) -> ((0 <= ((((i - 1 ) * width ) + (j + 1 ) ) - 1 )) /\ (((((i - 1 ) * width ) + (j + 1 ) ) - 1 ) < (width * width )))) ”
  &&  “ (PascalPrefixTable limit k ((i * width ) + (j + 1 ) ) coeff_2 counts_2 ) ”
  &&  (IntArray.full choose_mod (width * width ) coeff_2 )
  **  (IntArray.full prefix (width * width ) counts_2 )
) \/
(
forall (limit: Z) (k: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) = 0)) (PreH6 : (j <= i)) (PreH7 : (j <> i)) (PreH8 : (j <> 0)) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : (0 <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1 ))) (PreH16 : (0 <= i)) (PreH17 : (i <= limit)) (PreH18 : (0 <= j)) (PreH19 : (j <= width)) (PreH20 : (0 <= ((i * width ) + j ))) (PreH21 : (((i * width ) + j ) <= (width * width ))) (PreH22 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH23 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH24 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH25 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH26 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  TT && emp 
|--
  “ (PascalPrefixTable limit k ((i * (limit + 1 ) ) + (j + 1 ) ) ((@replace_Znth Z) (((i * (limit + 1 ) ) + j )) (0) (coeff)) ((@replace_Znth Z) (((i * (limit + 1 ) ) + j )) ((((1 + (Znth (((i - 1 ) * (limit + 1 ) ) + j ) counts 0) ) + (Znth (((i * (limit + 1 ) ) + j ) - 1 ) counts 0) ) - (Znth ((((i - 1 ) * (limit + 1 ) ) + j ) - 1 ) counts 0) )) (counts)) ) ”
  &&  “ ((i > 0) -> ((0 <= (((i - 1 ) * (limit + 1 ) ) + (j + 1 ) )) /\ ((((i - 1 ) * (limit + 1 ) ) + (j + 1 ) ) < ((limit + 1 ) * (limit + 1 ) )))) ”
  &&  “ (((j + 1 ) <= limit) -> (((i * (limit + 1 ) ) + (j + 1 ) ) < ((limit + 1 ) * (limit + 1 ) ))) ”
  &&  emp
).

Definition P2822_prepare_entail_wit_3_1_split_goal_1 :=
forall (limit: Z) (k: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) = 0)) (PreH6 : (j <= i)) (PreH7 : (j <> i)) (PreH8 : (j <> 0)) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : (0 <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1 ))) (PreH16 : (0 <= i)) (PreH17 : (i <= limit)) (PreH18 : (0 <= j)) (PreH19 : (j <= width)) (PreH20 : (0 <= ((i * width ) + j ))) (PreH21 : (((i * width ) + j ) <= (width * width ))) (PreH22 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH23 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH24 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH25 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH26 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (PascalPrefixTable limit k ((i * (limit + 1 ) ) + (j + 1 ) ) ((@replace_Znth Z) (((i * (limit + 1 ) ) + j )) (0) (coeff)) ((@replace_Znth Z) (((i * (limit + 1 ) ) + j )) ((((1 + (Znth (((i - 1 ) * (limit + 1 ) ) + j ) counts 0) ) + (Znth (((i * (limit + 1 ) ) + j ) - 1 ) counts 0) ) - (Znth ((((i - 1 ) * (limit + 1 ) ) + j ) - 1 ) counts 0) )) (counts)) )
.

Definition P2822_prepare_entail_wit_3_1_split_goal_2 :=
forall (limit: Z) (k: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) = 0)) (PreH6 : (j <= i)) (PreH7 : (j <> i)) (PreH8 : (j <> 0)) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : (0 <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1 ))) (PreH16 : (0 <= i)) (PreH17 : (i <= limit)) (PreH18 : (0 <= j)) (PreH19 : (j <= width)) (PreH20 : (0 <= ((i * width ) + j ))) (PreH21 : (((i * width ) + j ) <= (width * width ))) (PreH22 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH23 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH24 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH25 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH26 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((i > 0) -> ((0 <= (((i - 1 ) * (limit + 1 ) ) + (j + 1 ) )) /\ ((((i - 1 ) * (limit + 1 ) ) + (j + 1 ) ) < ((limit + 1 ) * (limit + 1 ) ))))
.

Definition P2822_prepare_entail_wit_3_1_split_goal_3 :=
forall (limit: Z) (k: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) = 0)) (PreH6 : (j <= i)) (PreH7 : (j <> i)) (PreH8 : (j <> 0)) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : (0 <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1 ))) (PreH16 : (0 <= i)) (PreH17 : (i <= limit)) (PreH18 : (0 <= j)) (PreH19 : (j <= width)) (PreH20 : (0 <= ((i * width ) + j ))) (PreH21 : (((i * width ) + j ) <= (width * width ))) (PreH22 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH23 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH24 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH25 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH26 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (((j + 1 ) <= limit) -> (((i * (limit + 1 ) ) + (j + 1 ) ) < ((limit + 1 ) * (limit + 1 ) )))
.

Definition P2822_prepare_entail_wit_3_2 :=
(
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : (j > i)) (PreH6 : (j > i)) (PreH7 : (j <= limit)) (PreH8 : (0 <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i <= limit)) (PreH15 : (0 <= j)) (PreH16 : (j <= width)) (PreH17 : (0 <= ((i * width ) + j ))) (PreH18 : (((i * width ) + j ) <= (width * width ))) (PreH19 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH20 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH21 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ) - (Znth ((((i - 1 ) * width ) + j ) - 1 ) counts 0) )) (counts)) )
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (coeff)) )
|--
  EX (coeff_2: (@list Z))  (counts_2: (@list Z)) ,
  “ (0 <= limit) ”
  &&  “ (limit <= 2000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (width = (limit + 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= limit) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= width) ”
  &&  “ (0 <= ((i * width ) + (j + 1 ) )) ”
  &&  “ (((i * width ) + (j + 1 ) ) <= (width * width )) ”
  &&  “ (((j + 1 ) <= limit) -> (((i * width ) + (j + 1 ) ) < (width * width ))) ”
  &&  “ ((i > 0) -> ((0 <= (((i - 1 ) * width ) + (j + 1 ) )) /\ ((((i - 1 ) * width ) + (j + 1 ) ) < (width * width )))) ”
  &&  “ (((j + 1 ) > 0) -> ((0 <= (((i * width ) + (j + 1 ) ) - 1 )) /\ ((((i * width ) + (j + 1 ) ) - 1 ) < (width * width )))) ”
  &&  “ (((i > 0) /\ ((j + 1 ) > 0)) -> ((0 <= ((((i - 1 ) * width ) + (j + 1 ) ) - 1 )) /\ (((((i - 1 ) * width ) + (j + 1 ) ) - 1 ) < (width * width )))) ”
  &&  “ (PascalPrefixTable limit k ((i * width ) + (j + 1 ) ) coeff_2 counts_2 ) ”
  &&  (IntArray.full choose_mod (width * width ) coeff_2 )
  **  (IntArray.full prefix (width * width ) counts_2 )
) \/
(
forall (limit: Z) (k: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : (j > i)) (PreH6 : (j > i)) (PreH7 : (j <= limit)) (PreH8 : (0 <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i <= limit)) (PreH15 : (0 <= j)) (PreH16 : (j <= width)) (PreH17 : (0 <= ((i * width ) + j ))) (PreH18 : (((i * width ) + j ) <= (width * width ))) (PreH19 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH20 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH21 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  TT && emp 
|--
  “ (PascalPrefixTable limit k ((i * (limit + 1 ) ) + (j + 1 ) ) ((@replace_Znth Z) (((i * (limit + 1 ) ) + j )) (0) (coeff)) ((@replace_Znth Z) (((i * (limit + 1 ) ) + j )) ((((0 + (Znth (((i - 1 ) * (limit + 1 ) ) + j ) counts 0) ) + (Znth (((i * (limit + 1 ) ) + j ) - 1 ) counts 0) ) - (Znth ((((i - 1 ) * (limit + 1 ) ) + j ) - 1 ) counts 0) )) (counts)) ) ”
  &&  “ ((i > 0) -> ((0 <= (((i - 1 ) * (limit + 1 ) ) + (j + 1 ) )) /\ ((((i - 1 ) * (limit + 1 ) ) + (j + 1 ) ) < ((limit + 1 ) * (limit + 1 ) )))) ”
  &&  “ (((j + 1 ) <= limit) -> (((i * (limit + 1 ) ) + (j + 1 ) ) < ((limit + 1 ) * (limit + 1 ) ))) ”
  &&  emp
).

Definition P2822_prepare_entail_wit_3_2_split_goal_1 :=
forall (limit: Z) (k: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : (j > i)) (PreH6 : (j > i)) (PreH7 : (j <= limit)) (PreH8 : (0 <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i <= limit)) (PreH15 : (0 <= j)) (PreH16 : (j <= width)) (PreH17 : (0 <= ((i * width ) + j ))) (PreH18 : (((i * width ) + j ) <= (width * width ))) (PreH19 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH20 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH21 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (PascalPrefixTable limit k ((i * (limit + 1 ) ) + (j + 1 ) ) ((@replace_Znth Z) (((i * (limit + 1 ) ) + j )) (0) (coeff)) ((@replace_Znth Z) (((i * (limit + 1 ) ) + j )) ((((0 + (Znth (((i - 1 ) * (limit + 1 ) ) + j ) counts 0) ) + (Znth (((i * (limit + 1 ) ) + j ) - 1 ) counts 0) ) - (Znth ((((i - 1 ) * (limit + 1 ) ) + j ) - 1 ) counts 0) )) (counts)) )
.

Definition P2822_prepare_entail_wit_3_2_split_goal_2 :=
forall (limit: Z) (k: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : (j > i)) (PreH6 : (j > i)) (PreH7 : (j <= limit)) (PreH8 : (0 <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i <= limit)) (PreH15 : (0 <= j)) (PreH16 : (j <= width)) (PreH17 : (0 <= ((i * width ) + j ))) (PreH18 : (((i * width ) + j ) <= (width * width ))) (PreH19 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH20 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH21 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((i > 0) -> ((0 <= (((i - 1 ) * (limit + 1 ) ) + (j + 1 ) )) /\ ((((i - 1 ) * (limit + 1 ) ) + (j + 1 ) ) < ((limit + 1 ) * (limit + 1 ) ))))
.

Definition P2822_prepare_entail_wit_3_2_split_goal_3 :=
forall (limit: Z) (k: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : (j > i)) (PreH6 : (j > i)) (PreH7 : (j <= limit)) (PreH8 : (0 <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i <= limit)) (PreH15 : (0 <= j)) (PreH16 : (j <= width)) (PreH17 : (0 <= ((i * width ) + j ))) (PreH18 : (((i * width ) + j ) <= (width * width ))) (PreH19 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH20 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH21 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (((j + 1 ) <= limit) -> (((i * (limit + 1 ) ) + (j + 1 ) ) < ((limit + 1 ) * (limit + 1 ) )))
.

Definition P2822_prepare_entail_wit_3_3 :=
(
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : (j <= i)) (PreH6 : (j = i)) (PreH7 : (j <> 0)) (PreH8 : (j <= i)) (PreH9 : (j <= limit)) (PreH10 : (0 <= limit)) (PreH11 : (limit <= 2000)) (PreH12 : (2 <= k)) (PreH13 : (k <= 21)) (PreH14 : (width = (limit + 1 ))) (PreH15 : (0 <= i)) (PreH16 : (i <= limit)) (PreH17 : (0 <= j)) (PreH18 : (j <= width)) (PreH19 : (0 <= ((i * width ) + j ))) (PreH20 : (((i * width ) + j ) <= (width * width ))) (PreH21 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH22 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH23 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH24 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH25 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ) - (Znth ((((i - 1 ) * width ) + j ) - 1 ) counts 0) )) (counts)) )
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
|--
  EX (coeff_2: (@list Z))  (counts_2: (@list Z)) ,
  “ (0 <= limit) ”
  &&  “ (limit <= 2000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (width = (limit + 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= limit) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= width) ”
  &&  “ (0 <= ((i * width ) + (j + 1 ) )) ”
  &&  “ (((i * width ) + (j + 1 ) ) <= (width * width )) ”
  &&  “ (((j + 1 ) <= limit) -> (((i * width ) + (j + 1 ) ) < (width * width ))) ”
  &&  “ ((i > 0) -> ((0 <= (((i - 1 ) * width ) + (j + 1 ) )) /\ ((((i - 1 ) * width ) + (j + 1 ) ) < (width * width )))) ”
  &&  “ (((j + 1 ) > 0) -> ((0 <= (((i * width ) + (j + 1 ) ) - 1 )) /\ ((((i * width ) + (j + 1 ) ) - 1 ) < (width * width )))) ”
  &&  “ (((i > 0) /\ ((j + 1 ) > 0)) -> ((0 <= ((((i - 1 ) * width ) + (j + 1 ) ) - 1 )) /\ (((((i - 1 ) * width ) + (j + 1 ) ) - 1 ) < (width * width )))) ”
  &&  “ (PascalPrefixTable limit k ((i * width ) + (j + 1 ) ) coeff_2 counts_2 ) ”
  &&  (IntArray.full choose_mod (width * width ) coeff_2 )
  **  (IntArray.full prefix (width * width ) counts_2 )
) \/
(
forall (limit: Z) (k: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : (j <= i)) (PreH6 : (j = i)) (PreH7 : (j <> 0)) (PreH8 : (j <= i)) (PreH9 : (j <= limit)) (PreH10 : (0 <= limit)) (PreH11 : (limit <= 2000)) (PreH12 : (2 <= k)) (PreH13 : (k <= 21)) (PreH14 : (width = (limit + 1 ))) (PreH15 : (0 <= i)) (PreH16 : (i <= limit)) (PreH17 : (0 <= j)) (PreH18 : (j <= width)) (PreH19 : (0 <= ((i * width ) + j ))) (PreH20 : (((i * width ) + j ) <= (width * width ))) (PreH21 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH22 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH23 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH24 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH25 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  TT && emp 
|--
  “ (PascalPrefixTable limit k ((i * (limit + 1 ) ) + (i + 1 ) ) ((@replace_Znth Z) (((i * (limit + 1 ) ) + i )) (1) (coeff)) ((@replace_Znth Z) (((i * (limit + 1 ) ) + i )) ((((0 + (Znth (((i - 1 ) * (limit + 1 ) ) + i ) counts 0) ) + (Znth (((i * (limit + 1 ) ) + i ) - 1 ) counts 0) ) - (Znth ((((i - 1 ) * (limit + 1 ) ) + i ) - 1 ) counts 0) )) (counts)) ) ”
  &&  “ ((i > 0) -> ((0 <= (((i - 1 ) * (limit + 1 ) ) + (i + 1 ) )) /\ ((((i - 1 ) * (limit + 1 ) ) + (i + 1 ) ) < ((limit + 1 ) * (limit + 1 ) )))) ”
  &&  “ (((i + 1 ) <= limit) -> (((i * (limit + 1 ) ) + (i + 1 ) ) < ((limit + 1 ) * (limit + 1 ) ))) ”
  &&  emp
).

Definition P2822_prepare_entail_wit_3_3_split_goal_1 :=
forall (limit: Z) (k: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : (j <= i)) (PreH6 : (j = i)) (PreH7 : (j <> 0)) (PreH8 : (j <= i)) (PreH9 : (j <= limit)) (PreH10 : (0 <= limit)) (PreH11 : (limit <= 2000)) (PreH12 : (2 <= k)) (PreH13 : (k <= 21)) (PreH14 : (width = (limit + 1 ))) (PreH15 : (0 <= i)) (PreH16 : (i <= limit)) (PreH17 : (0 <= j)) (PreH18 : (j <= width)) (PreH19 : (0 <= ((i * width ) + j ))) (PreH20 : (((i * width ) + j ) <= (width * width ))) (PreH21 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH22 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH23 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH24 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH25 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (PascalPrefixTable limit k ((i * (limit + 1 ) ) + (i + 1 ) ) ((@replace_Znth Z) (((i * (limit + 1 ) ) + i )) (1) (coeff)) ((@replace_Znth Z) (((i * (limit + 1 ) ) + i )) ((((0 + (Znth (((i - 1 ) * (limit + 1 ) ) + i ) counts 0) ) + (Znth (((i * (limit + 1 ) ) + i ) - 1 ) counts 0) ) - (Znth ((((i - 1 ) * (limit + 1 ) ) + i ) - 1 ) counts 0) )) (counts)) )
.

Definition P2822_prepare_entail_wit_3_3_split_goal_2 :=
forall (limit: Z) (k: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : (j <= i)) (PreH6 : (j = i)) (PreH7 : (j <> 0)) (PreH8 : (j <= i)) (PreH9 : (j <= limit)) (PreH10 : (0 <= limit)) (PreH11 : (limit <= 2000)) (PreH12 : (2 <= k)) (PreH13 : (k <= 21)) (PreH14 : (width = (limit + 1 ))) (PreH15 : (0 <= i)) (PreH16 : (i <= limit)) (PreH17 : (0 <= j)) (PreH18 : (j <= width)) (PreH19 : (0 <= ((i * width ) + j ))) (PreH20 : (((i * width ) + j ) <= (width * width ))) (PreH21 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH22 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH23 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH24 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH25 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((i > 0) -> ((0 <= (((i - 1 ) * (limit + 1 ) ) + (i + 1 ) )) /\ ((((i - 1 ) * (limit + 1 ) ) + (i + 1 ) ) < ((limit + 1 ) * (limit + 1 ) ))))
.

Definition P2822_prepare_entail_wit_3_3_split_goal_3 :=
forall (limit: Z) (k: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : (j <= i)) (PreH6 : (j = i)) (PreH7 : (j <> 0)) (PreH8 : (j <= i)) (PreH9 : (j <= limit)) (PreH10 : (0 <= limit)) (PreH11 : (limit <= 2000)) (PreH12 : (2 <= k)) (PreH13 : (k <= 21)) (PreH14 : (width = (limit + 1 ))) (PreH15 : (0 <= i)) (PreH16 : (i <= limit)) (PreH17 : (0 <= j)) (PreH18 : (j <= width)) (PreH19 : (0 <= ((i * width ) + j ))) (PreH20 : (((i * width ) + j ) <= (width * width ))) (PreH21 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH22 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH23 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH24 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH25 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (((i + 1 ) <= limit) -> (((i * (limit + 1 ) ) + (i + 1 ) ) < ((limit + 1 ) * (limit + 1 ) )))
.

Definition P2822_prepare_entail_wit_3_4 :=
(
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) <> 0)) (PreH6 : (j <= i)) (PreH7 : (j <> i)) (PreH8 : (j <> 0)) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : (0 <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1 ))) (PreH16 : (0 <= i)) (PreH17 : (i <= limit)) (PreH18 : (0 <= j)) (PreH19 : (j <= width)) (PreH20 : (0 <= ((i * width ) + j ))) (PreH21 : (((i * width ) + j ) <= (width * width ))) (PreH22 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH23 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH24 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH25 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH26 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) ) + (Znth (((i * width ) + j ) - 1 ) counts 0) ) - (Znth ((((i - 1 ) * width ) + j ) - 1 ) counts 0) )) (counts)) )
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
|--
  EX (coeff_2: (@list Z))  (counts_2: (@list Z)) ,
  “ (0 <= limit) ”
  &&  “ (limit <= 2000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (width = (limit + 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= limit) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= width) ”
  &&  “ (0 <= ((i * width ) + (j + 1 ) )) ”
  &&  “ (((i * width ) + (j + 1 ) ) <= (width * width )) ”
  &&  “ (((j + 1 ) <= limit) -> (((i * width ) + (j + 1 ) ) < (width * width ))) ”
  &&  “ ((i > 0) -> ((0 <= (((i - 1 ) * width ) + (j + 1 ) )) /\ ((((i - 1 ) * width ) + (j + 1 ) ) < (width * width )))) ”
  &&  “ (((j + 1 ) > 0) -> ((0 <= (((i * width ) + (j + 1 ) ) - 1 )) /\ ((((i * width ) + (j + 1 ) ) - 1 ) < (width * width )))) ”
  &&  “ (((i > 0) /\ ((j + 1 ) > 0)) -> ((0 <= ((((i - 1 ) * width ) + (j + 1 ) ) - 1 )) /\ (((((i - 1 ) * width ) + (j + 1 ) ) - 1 ) < (width * width )))) ”
  &&  “ (PascalPrefixTable limit k ((i * width ) + (j + 1 ) ) coeff_2 counts_2 ) ”
  &&  (IntArray.full choose_mod (width * width ) coeff_2 )
  **  (IntArray.full prefix (width * width ) counts_2 )
) \/
(
forall (limit: Z) (k: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) <> 0)) (PreH6 : (j <= i)) (PreH7 : (j <> i)) (PreH8 : (j <> 0)) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : (0 <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1 ))) (PreH16 : (0 <= i)) (PreH17 : (i <= limit)) (PreH18 : (0 <= j)) (PreH19 : (j <= width)) (PreH20 : (0 <= ((i * width ) + j ))) (PreH21 : (((i * width ) + j ) <= (width * width ))) (PreH22 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH23 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH24 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH25 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH26 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  TT && emp 
|--
  “ (PascalPrefixTable limit k ((i * (limit + 1 ) ) + (j + 1 ) ) ((@replace_Znth Z) (((i * (limit + 1 ) ) + j )) ((((Znth ((((i - 1 ) * (limit + 1 ) ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * (limit + 1 ) ) + j ) coeff 0) ) % ( k ) )) (coeff)) ((@replace_Znth Z) (((i * (limit + 1 ) ) + j )) ((((0 + (Znth (((i - 1 ) * (limit + 1 ) ) + j ) counts 0) ) + (Znth (((i * (limit + 1 ) ) + j ) - 1 ) counts 0) ) - (Znth ((((i - 1 ) * (limit + 1 ) ) + j ) - 1 ) counts 0) )) (counts)) ) ”
  &&  “ ((i > 0) -> ((0 <= (((i - 1 ) * (limit + 1 ) ) + (j + 1 ) )) /\ ((((i - 1 ) * (limit + 1 ) ) + (j + 1 ) ) < ((limit + 1 ) * (limit + 1 ) )))) ”
  &&  “ (((j + 1 ) <= limit) -> (((i * (limit + 1 ) ) + (j + 1 ) ) < ((limit + 1 ) * (limit + 1 ) ))) ”
  &&  emp
).

Definition P2822_prepare_entail_wit_3_4_split_goal_1 :=
forall (limit: Z) (k: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) <> 0)) (PreH6 : (j <= i)) (PreH7 : (j <> i)) (PreH8 : (j <> 0)) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : (0 <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1 ))) (PreH16 : (0 <= i)) (PreH17 : (i <= limit)) (PreH18 : (0 <= j)) (PreH19 : (j <= width)) (PreH20 : (0 <= ((i * width ) + j ))) (PreH21 : (((i * width ) + j ) <= (width * width ))) (PreH22 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH23 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH24 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH25 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH26 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (PascalPrefixTable limit k ((i * (limit + 1 ) ) + (j + 1 ) ) ((@replace_Znth Z) (((i * (limit + 1 ) ) + j )) ((((Znth ((((i - 1 ) * (limit + 1 ) ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * (limit + 1 ) ) + j ) coeff 0) ) % ( k ) )) (coeff)) ((@replace_Znth Z) (((i * (limit + 1 ) ) + j )) ((((0 + (Znth (((i - 1 ) * (limit + 1 ) ) + j ) counts 0) ) + (Znth (((i * (limit + 1 ) ) + j ) - 1 ) counts 0) ) - (Znth ((((i - 1 ) * (limit + 1 ) ) + j ) - 1 ) counts 0) )) (counts)) )
.

Definition P2822_prepare_entail_wit_3_4_split_goal_2 :=
forall (limit: Z) (k: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) <> 0)) (PreH6 : (j <= i)) (PreH7 : (j <> i)) (PreH8 : (j <> 0)) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : (0 <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1 ))) (PreH16 : (0 <= i)) (PreH17 : (i <= limit)) (PreH18 : (0 <= j)) (PreH19 : (j <= width)) (PreH20 : (0 <= ((i * width ) + j ))) (PreH21 : (((i * width ) + j ) <= (width * width ))) (PreH22 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH23 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH24 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH25 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH26 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((i > 0) -> ((0 <= (((i - 1 ) * (limit + 1 ) ) + (j + 1 ) )) /\ ((((i - 1 ) * (limit + 1 ) ) + (j + 1 ) ) < ((limit + 1 ) * (limit + 1 ) ))))
.

Definition P2822_prepare_entail_wit_3_4_split_goal_3 :=
forall (limit: Z) (k: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) <> 0)) (PreH6 : (j <= i)) (PreH7 : (j <> i)) (PreH8 : (j <> 0)) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : (0 <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1 ))) (PreH16 : (0 <= i)) (PreH17 : (i <= limit)) (PreH18 : (0 <= j)) (PreH19 : (j <= width)) (PreH20 : (0 <= ((i * width ) + j ))) (PreH21 : (((i * width ) + j ) <= (width * width ))) (PreH22 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH23 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH24 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH25 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH26 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (((j + 1 ) <= limit) -> (((i * (limit + 1 ) ) + (j + 1 ) ) < ((limit + 1 ) * (limit + 1 ) )))
.

Definition P2822_prepare_entail_wit_3_5 :=
(
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i <= 0)) (PreH2 : (j <= 0)) (PreH3 : (i <= 0)) (PreH4 : (j <= i)) (PreH5 : (j = 0)) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : (0 <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i <= limit)) (PreH15 : (0 <= j)) (PreH16 : (j <= width)) (PreH17 : (0 <= ((i * width ) + j ))) (PreH18 : (((i * width ) + j ) <= (width * width ))) (PreH19 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH20 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH21 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (counts)) )
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
|--
  EX (coeff_2: (@list Z))  (counts_2: (@list Z)) ,
  “ (0 <= limit) ”
  &&  “ (limit <= 2000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (width = (limit + 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= limit) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= width) ”
  &&  “ (0 <= ((i * width ) + (j + 1 ) )) ”
  &&  “ (((i * width ) + (j + 1 ) ) <= (width * width )) ”
  &&  “ (((j + 1 ) <= limit) -> (((i * width ) + (j + 1 ) ) < (width * width ))) ”
  &&  “ ((i > 0) -> ((0 <= (((i - 1 ) * width ) + (j + 1 ) )) /\ ((((i - 1 ) * width ) + (j + 1 ) ) < (width * width )))) ”
  &&  “ (((j + 1 ) > 0) -> ((0 <= (((i * width ) + (j + 1 ) ) - 1 )) /\ ((((i * width ) + (j + 1 ) ) - 1 ) < (width * width )))) ”
  &&  “ (((i > 0) /\ ((j + 1 ) > 0)) -> ((0 <= ((((i - 1 ) * width ) + (j + 1 ) ) - 1 )) /\ (((((i - 1 ) * width ) + (j + 1 ) ) - 1 ) < (width * width )))) ”
  &&  “ (PascalPrefixTable limit k ((i * width ) + (j + 1 ) ) coeff_2 counts_2 ) ”
  &&  (IntArray.full choose_mod (width * width ) coeff_2 )
  **  (IntArray.full prefix (width * width ) counts_2 )
) \/
(
forall (limit: Z) (k: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i <= 0)) (PreH2 : (j <= 0)) (PreH3 : (i <= 0)) (PreH4 : (j <= i)) (PreH5 : (j = 0)) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : (0 <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i <= limit)) (PreH15 : (0 <= j)) (PreH16 : (j <= width)) (PreH17 : (0 <= ((i * width ) + j ))) (PreH18 : (((i * width ) + j ) <= (width * width ))) (PreH19 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH20 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH21 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  TT && emp 
|--
  “ (PascalPrefixTable limit k ((i * (limit + 1 ) ) + (0 + 1 ) ) ((@replace_Znth Z) (((i * (limit + 1 ) ) + 0 )) (1) (coeff)) ((@replace_Znth Z) (((i * (limit + 1 ) ) + 0 )) (0) (counts)) ) ”
  &&  emp
).

Definition P2822_prepare_entail_wit_3_5_split_goal_1 :=
forall (limit: Z) (k: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i <= 0)) (PreH2 : (j <= 0)) (PreH3 : (i <= 0)) (PreH4 : (j <= i)) (PreH5 : (j = 0)) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : (0 <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i <= limit)) (PreH15 : (0 <= j)) (PreH16 : (j <= width)) (PreH17 : (0 <= ((i * width ) + j ))) (PreH18 : (((i * width ) + j ) <= (width * width ))) (PreH19 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH20 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH21 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (PascalPrefixTable limit k ((i * (limit + 1 ) ) + (0 + 1 ) ) ((@replace_Znth Z) (((i * (limit + 1 ) ) + 0 )) (1) (coeff)) ((@replace_Znth Z) (((i * (limit + 1 ) ) + 0 )) (0) (counts)) )
.

Definition P2822_prepare_entail_wit_3_6 :=
(
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i <= 0)) (PreH2 : (j > 0)) (PreH3 : (i <= 0)) (PreH4 : (j > i)) (PreH5 : (j > i)) (PreH6 : (j <= limit)) (PreH7 : (0 <= limit)) (PreH8 : (limit <= 2000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 21)) (PreH11 : (width = (limit + 1 ))) (PreH12 : (0 <= i)) (PreH13 : (i <= limit)) (PreH14 : (0 <= j)) (PreH15 : (j <= width)) (PreH16 : (0 <= ((i * width ) + j ))) (PreH17 : (((i * width ) + j ) <= (width * width ))) (PreH18 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH19 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH20 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH21 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((0 + (Znth (((i * width ) + j ) - 1 ) counts 0) )) (counts)) )
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (coeff)) )
|--
  EX (coeff_2: (@list Z))  (counts_2: (@list Z)) ,
  “ (0 <= limit) ”
  &&  “ (limit <= 2000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (width = (limit + 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= limit) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= width) ”
  &&  “ (0 <= ((i * width ) + (j + 1 ) )) ”
  &&  “ (((i * width ) + (j + 1 ) ) <= (width * width )) ”
  &&  “ (((j + 1 ) <= limit) -> (((i * width ) + (j + 1 ) ) < (width * width ))) ”
  &&  “ ((i > 0) -> ((0 <= (((i - 1 ) * width ) + (j + 1 ) )) /\ ((((i - 1 ) * width ) + (j + 1 ) ) < (width * width )))) ”
  &&  “ (((j + 1 ) > 0) -> ((0 <= (((i * width ) + (j + 1 ) ) - 1 )) /\ ((((i * width ) + (j + 1 ) ) - 1 ) < (width * width )))) ”
  &&  “ (((i > 0) /\ ((j + 1 ) > 0)) -> ((0 <= ((((i - 1 ) * width ) + (j + 1 ) ) - 1 )) /\ (((((i - 1 ) * width ) + (j + 1 ) ) - 1 ) < (width * width )))) ”
  &&  “ (PascalPrefixTable limit k ((i * width ) + (j + 1 ) ) coeff_2 counts_2 ) ”
  &&  (IntArray.full choose_mod (width * width ) coeff_2 )
  **  (IntArray.full prefix (width * width ) counts_2 )
) \/
(
forall (limit: Z) (k: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i <= 0)) (PreH2 : (j > 0)) (PreH3 : (i <= 0)) (PreH4 : (j > i)) (PreH5 : (j > i)) (PreH6 : (j <= limit)) (PreH7 : (0 <= limit)) (PreH8 : (limit <= 2000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 21)) (PreH11 : (width = (limit + 1 ))) (PreH12 : (0 <= i)) (PreH13 : (i <= limit)) (PreH14 : (0 <= j)) (PreH15 : (j <= width)) (PreH16 : (0 <= ((i * width ) + j ))) (PreH17 : (((i * width ) + j ) <= (width * width ))) (PreH18 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH19 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH20 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH21 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  TT && emp 
|--
  “ (PascalPrefixTable limit k ((i * (limit + 1 ) ) + (j + 1 ) ) ((@replace_Znth Z) (((i * (limit + 1 ) ) + j )) (0) (coeff)) ((@replace_Znth Z) (((i * (limit + 1 ) ) + j )) ((0 + (Znth (((i * (limit + 1 ) ) + j ) - 1 ) counts 0) )) (counts)) ) ”
  &&  emp
).

Definition P2822_prepare_entail_wit_3_6_split_goal_1 :=
forall (limit: Z) (k: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i <= 0)) (PreH2 : (j > 0)) (PreH3 : (i <= 0)) (PreH4 : (j > i)) (PreH5 : (j > i)) (PreH6 : (j <= limit)) (PreH7 : (0 <= limit)) (PreH8 : (limit <= 2000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 21)) (PreH11 : (width = (limit + 1 ))) (PreH12 : (0 <= i)) (PreH13 : (i <= limit)) (PreH14 : (0 <= j)) (PreH15 : (j <= width)) (PreH16 : (0 <= ((i * width ) + j ))) (PreH17 : (((i * width ) + j ) <= (width * width ))) (PreH18 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH19 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH20 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH21 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (PascalPrefixTable limit k ((i * (limit + 1 ) ) + (j + 1 ) ) ((@replace_Znth Z) (((i * (limit + 1 ) ) + j )) (0) (coeff)) ((@replace_Znth Z) (((i * (limit + 1 ) ) + j )) ((0 + (Znth (((i * (limit + 1 ) ) + j ) - 1 ) counts 0) )) (counts)) )
.

Definition P2822_prepare_entail_wit_3_7 :=
(
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <= 0)) (PreH2 : (i > 0)) (PreH3 : (j <= 0)) (PreH4 : (i > 0)) (PreH5 : (j <= i)) (PreH6 : (j = 0)) (PreH7 : (j <= i)) (PreH8 : (j <= limit)) (PreH9 : (0 <= limit)) (PreH10 : (limit <= 2000)) (PreH11 : (2 <= k)) (PreH12 : (k <= 21)) (PreH13 : (width = (limit + 1 ))) (PreH14 : (0 <= i)) (PreH15 : (i <= limit)) (PreH16 : (0 <= j)) (PreH17 : (j <= width)) (PreH18 : (0 <= ((i * width ) + j ))) (PreH19 : (((i * width ) + j ) <= (width * width ))) (PreH20 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH21 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH22 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH24 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((0 + (Znth (((i - 1 ) * width ) + j ) counts 0) )) (counts)) )
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
|--
  EX (coeff_2: (@list Z))  (counts_2: (@list Z)) ,
  “ (0 <= limit) ”
  &&  “ (limit <= 2000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (width = (limit + 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= limit) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= width) ”
  &&  “ (0 <= ((i * width ) + (j + 1 ) )) ”
  &&  “ (((i * width ) + (j + 1 ) ) <= (width * width )) ”
  &&  “ (((j + 1 ) <= limit) -> (((i * width ) + (j + 1 ) ) < (width * width ))) ”
  &&  “ ((i > 0) -> ((0 <= (((i - 1 ) * width ) + (j + 1 ) )) /\ ((((i - 1 ) * width ) + (j + 1 ) ) < (width * width )))) ”
  &&  “ (((j + 1 ) > 0) -> ((0 <= (((i * width ) + (j + 1 ) ) - 1 )) /\ ((((i * width ) + (j + 1 ) ) - 1 ) < (width * width )))) ”
  &&  “ (((i > 0) /\ ((j + 1 ) > 0)) -> ((0 <= ((((i - 1 ) * width ) + (j + 1 ) ) - 1 )) /\ (((((i - 1 ) * width ) + (j + 1 ) ) - 1 ) < (width * width )))) ”
  &&  “ (PascalPrefixTable limit k ((i * width ) + (j + 1 ) ) coeff_2 counts_2 ) ”
  &&  (IntArray.full choose_mod (width * width ) coeff_2 )
  **  (IntArray.full prefix (width * width ) counts_2 )
) \/
(
forall (limit: Z) (k: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <= 0)) (PreH2 : (i > 0)) (PreH3 : (j <= 0)) (PreH4 : (i > 0)) (PreH5 : (j <= i)) (PreH6 : (j = 0)) (PreH7 : (j <= i)) (PreH8 : (j <= limit)) (PreH9 : (0 <= limit)) (PreH10 : (limit <= 2000)) (PreH11 : (2 <= k)) (PreH12 : (k <= 21)) (PreH13 : (width = (limit + 1 ))) (PreH14 : (0 <= i)) (PreH15 : (i <= limit)) (PreH16 : (0 <= j)) (PreH17 : (j <= width)) (PreH18 : (0 <= ((i * width ) + j ))) (PreH19 : (((i * width ) + j ) <= (width * width ))) (PreH20 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH21 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH22 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH24 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  TT && emp 
|--
  “ (PascalPrefixTable limit k ((i * (limit + 1 ) ) + (0 + 1 ) ) ((@replace_Znth Z) (((i * (limit + 1 ) ) + 0 )) (1) (coeff)) ((@replace_Znth Z) (((i * (limit + 1 ) ) + 0 )) ((0 + (Znth (((i - 1 ) * (limit + 1 ) ) + 0 ) counts 0) )) (counts)) ) ”
  &&  “ ((i > 0) -> ((0 <= (((i - 1 ) * (limit + 1 ) ) + (0 + 1 ) )) /\ ((((i - 1 ) * (limit + 1 ) ) + (0 + 1 ) ) < ((limit + 1 ) * (limit + 1 ) )))) ”
  &&  “ (((0 + 1 ) <= limit) -> (((i * (limit + 1 ) ) + (0 + 1 ) ) < ((limit + 1 ) * (limit + 1 ) ))) ”
  &&  emp
).

Definition P2822_prepare_entail_wit_3_7_split_goal_1 :=
forall (limit: Z) (k: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <= 0)) (PreH2 : (i > 0)) (PreH3 : (j <= 0)) (PreH4 : (i > 0)) (PreH5 : (j <= i)) (PreH6 : (j = 0)) (PreH7 : (j <= i)) (PreH8 : (j <= limit)) (PreH9 : (0 <= limit)) (PreH10 : (limit <= 2000)) (PreH11 : (2 <= k)) (PreH12 : (k <= 21)) (PreH13 : (width = (limit + 1 ))) (PreH14 : (0 <= i)) (PreH15 : (i <= limit)) (PreH16 : (0 <= j)) (PreH17 : (j <= width)) (PreH18 : (0 <= ((i * width ) + j ))) (PreH19 : (((i * width ) + j ) <= (width * width ))) (PreH20 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH21 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH22 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH24 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (PascalPrefixTable limit k ((i * (limit + 1 ) ) + (0 + 1 ) ) ((@replace_Znth Z) (((i * (limit + 1 ) ) + 0 )) (1) (coeff)) ((@replace_Znth Z) (((i * (limit + 1 ) ) + 0 )) ((0 + (Znth (((i - 1 ) * (limit + 1 ) ) + 0 ) counts 0) )) (counts)) )
.

Definition P2822_prepare_entail_wit_3_7_split_goal_2 :=
forall (limit: Z) (k: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <= 0)) (PreH2 : (i > 0)) (PreH3 : (j <= 0)) (PreH4 : (i > 0)) (PreH5 : (j <= i)) (PreH6 : (j = 0)) (PreH7 : (j <= i)) (PreH8 : (j <= limit)) (PreH9 : (0 <= limit)) (PreH10 : (limit <= 2000)) (PreH11 : (2 <= k)) (PreH12 : (k <= 21)) (PreH13 : (width = (limit + 1 ))) (PreH14 : (0 <= i)) (PreH15 : (i <= limit)) (PreH16 : (0 <= j)) (PreH17 : (j <= width)) (PreH18 : (0 <= ((i * width ) + j ))) (PreH19 : (((i * width ) + j ) <= (width * width ))) (PreH20 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH21 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH22 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH24 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  ((i > 0) -> ((0 <= (((i - 1 ) * (limit + 1 ) ) + (0 + 1 ) )) /\ ((((i - 1 ) * (limit + 1 ) ) + (0 + 1 ) ) < ((limit + 1 ) * (limit + 1 ) ))))
.

Definition P2822_prepare_entail_wit_3_7_split_goal_3 :=
forall (limit: Z) (k: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <= 0)) (PreH2 : (i > 0)) (PreH3 : (j <= 0)) (PreH4 : (i > 0)) (PreH5 : (j <= i)) (PreH6 : (j = 0)) (PreH7 : (j <= i)) (PreH8 : (j <= limit)) (PreH9 : (0 <= limit)) (PreH10 : (limit <= 2000)) (PreH11 : (2 <= k)) (PreH12 : (k <= 21)) (PreH13 : (width = (limit + 1 ))) (PreH14 : (0 <= i)) (PreH15 : (i <= limit)) (PreH16 : (0 <= j)) (PreH17 : (j <= width)) (PreH18 : (0 <= ((i * width ) + j ))) (PreH19 : (((i * width ) + j ) <= (width * width ))) (PreH20 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH21 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH22 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH24 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (((0 + 1 ) <= limit) -> (((i * (limit + 1 ) ) + (0 + 1 ) ) < ((limit + 1 ) * (limit + 1 ) )))
.

Definition P2822_prepare_entail_wit_4 :=
(
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > limit)) (PreH2 : (0 <= limit)) (PreH3 : (limit <= 2000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 21)) (PreH6 : (width = (limit + 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i <= limit)) (PreH9 : (0 <= j)) (PreH10 : (j <= width)) (PreH11 : (0 <= ((i * width ) + j ))) (PreH12 : (((i * width ) + j ) <= (width * width ))) (PreH13 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH14 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH15 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH16 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH17 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full choose_mod (width * width ) coeff )
  **  (IntArray.full prefix (width * width ) counts )
|--
  EX (coeff_2: (@list Z))  (counts_2: (@list Z)) ,
  “ (0 <= limit) ”
  &&  “ (limit <= 2000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (width = (limit + 1 )) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= width) ”
  &&  “ (0 <= ((i + 1 ) * width )) ”
  &&  “ (((i + 1 ) * width ) <= (width * width )) ”
  &&  “ (PascalPrefixTable limit k ((i + 1 ) * width ) coeff_2 counts_2 ) ”
  &&  (IntArray.full choose_mod (width * width ) coeff_2 )
  **  (IntArray.full prefix (width * width ) counts_2 )
) \/
(
forall (limit: Z) (k: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > limit)) (PreH2 : (0 <= limit)) (PreH3 : (limit <= 2000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 21)) (PreH6 : (width = (limit + 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i <= limit)) (PreH9 : (0 <= j)) (PreH10 : (j <= width)) (PreH11 : (0 <= ((i * width ) + j ))) (PreH12 : (((i * width ) + j ) <= (width * width ))) (PreH13 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH14 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH15 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH16 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH17 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  TT && emp 
|--
  “ (PascalPrefixTable limit k ((i + 1 ) * (limit + 1 ) ) coeff counts ) ”
  &&  “ (((i + 1 ) * (limit + 1 ) ) <= ((limit + 1 ) * (limit + 1 ) )) ”
  &&  emp
).

Definition P2822_prepare_entail_wit_4_split_goal_1 :=
forall (limit: Z) (k: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > limit)) (PreH2 : (0 <= limit)) (PreH3 : (limit <= 2000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 21)) (PreH6 : (width = (limit + 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i <= limit)) (PreH9 : (0 <= j)) (PreH10 : (j <= width)) (PreH11 : (0 <= ((i * width ) + j ))) (PreH12 : (((i * width ) + j ) <= (width * width ))) (PreH13 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH14 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH15 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH16 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH17 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (PascalPrefixTable limit k ((i + 1 ) * (limit + 1 ) ) coeff counts )
.

Definition P2822_prepare_entail_wit_4_split_goal_2 :=
forall (limit: Z) (k: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > limit)) (PreH2 : (0 <= limit)) (PreH3 : (limit <= 2000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 21)) (PreH6 : (width = (limit + 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i <= limit)) (PreH9 : (0 <= j)) (PreH10 : (j <= width)) (PreH11 : (0 <= ((i * width ) + j ))) (PreH12 : (((i * width ) + j ) <= (width * width ))) (PreH13 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH14 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH15 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH16 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH17 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (((i + 1 ) * (limit + 1 ) ) <= ((limit + 1 ) * (limit + 1 ) ))
.

Definition P2822_prepare_return_wit_1 :=
(
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z)  (PreH1 : (i > limit)) (PreH2 : (0 <= limit)) (PreH3 : (limit <= 2000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 21)) (PreH6 : (width = (limit + 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i <= width)) (PreH9 : (0 <= (i * width ))) (PreH10 : ((i * width ) <= (width * width ))) (PreH11 : (PascalPrefixTable limit k (i * width ) coeff counts )),
  (IntArray.full choose_mod (width * width ) coeff )
  **  (IntArray.full prefix (width * width ) counts )
|--
  EX (coeff_2: (@list Z))  (counts_2: (@list Z)) ,
  “ (PascalPrefixTable limit k ((limit + 1 ) * (limit + 1 ) ) coeff_2 counts_2 ) ”
  &&  (IntArray.full choose_mod ((limit + 1 ) * (limit + 1 ) ) coeff_2 )
  **  (IntArray.full prefix ((limit + 1 ) * (limit + 1 ) ) counts_2 )
) \/
(
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z)  (PreH1 : (i > limit)) (PreH2 : (0 <= limit)) (PreH3 : (limit <= 2000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 21)) (PreH6 : (width = (limit + 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i <= width)) (PreH9 : (0 <= (i * width ))) (PreH10 : ((i * width ) <= (width * width ))) (PreH11 : (PascalPrefixTable limit k (i * width ) coeff counts )),
  (IntArray.full choose_mod (width * width ) coeff )
  **  (IntArray.full prefix (width * width ) counts )
|--
  EX (coeff_2: (@list Z))  (counts_2: (@list Z)) ,
  “ (PascalPrefixTable limit k ((limit + 1 ) * (limit + 1 ) ) coeff_2 counts_2 ) ”
  &&  (IntArray.full choose_mod ((limit + 1 ) * (limit + 1 ) ) coeff_2 )
  **  (IntArray.full prefix ((limit + 1 ) * (limit + 1 ) ) counts_2 )
).

Definition P2822_prepare_partial_solve_wit_1 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <> i)) (PreH2 : (j <> 0)) (PreH3 : (j <= i)) (PreH4 : (j <= limit)) (PreH5 : (0 <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1 ))) (PreH10 : (0 <= i)) (PreH11 : (i <= limit)) (PreH12 : (0 <= j)) (PreH13 : (j <= width)) (PreH14 : (0 <= ((i * width ) + j ))) (PreH15 : (((i * width ) + j ) <= (width * width ))) (PreH16 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH17 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH18 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH19 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full choose_mod (width * width ) coeff )
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ (j <> i) ”
  &&  “ (j <> 0) ”
  &&  “ (j <= i) ”
  &&  “ (j <= limit) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= 2000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (width = (limit + 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= limit) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= width) ”
  &&  “ (0 <= ((i * width ) + j )) ”
  &&  “ (((i * width ) + j ) <= (width * width )) ”
  &&  “ ((j <= limit) -> (((i * width ) + j ) < (width * width ))) ”
  &&  “ ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width )))) ”
  &&  “ ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width )))) ”
  &&  “ (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width )))) ”
  &&  “ (PascalPrefixTable limit k ((i * width ) + j ) coeff counts ) ”
  &&  (((choose_mod + (((((i - 1 ) * width ) + j ) - 1 ) * sizeof(INT)))) # Int  |-> (Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0))
  **  (IntArray.missing_i choose_mod ((((i - 1 ) * width ) + j ) - 1 ) 0 (width * width ) coeff )
  **  (IntArray.full prefix (width * width ) counts )
.

Definition P2822_prepare_partial_solve_wit_2 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <> i)) (PreH2 : (j <> 0)) (PreH3 : (j <= i)) (PreH4 : (j <= limit)) (PreH5 : (0 <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1 ))) (PreH10 : (0 <= i)) (PreH11 : (i <= limit)) (PreH12 : (0 <= j)) (PreH13 : (j <= width)) (PreH14 : (0 <= ((i * width ) + j ))) (PreH15 : (((i * width ) + j ) <= (width * width ))) (PreH16 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH17 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH18 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH19 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full choose_mod (width * width ) coeff )
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ (j <> i) ”
  &&  “ (j <> 0) ”
  &&  “ (j <= i) ”
  &&  “ (j <= limit) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= 2000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (width = (limit + 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= limit) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= width) ”
  &&  “ (0 <= ((i * width ) + j )) ”
  &&  “ (((i * width ) + j ) <= (width * width )) ”
  &&  “ ((j <= limit) -> (((i * width ) + j ) < (width * width ))) ”
  &&  “ ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width )))) ”
  &&  “ ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width )))) ”
  &&  “ (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width )))) ”
  &&  “ (PascalPrefixTable limit k ((i * width ) + j ) coeff counts ) ”
  &&  (((choose_mod + ((((i - 1 ) * width ) + j ) * sizeof(INT)))) # Int  |-> (Znth (((i - 1 ) * width ) + j ) coeff 0))
  **  (IntArray.missing_i choose_mod (((i - 1 ) * width ) + j ) 0 (width * width ) coeff )
  **  (IntArray.full prefix (width * width ) counts )
.

Definition P2822_prepare_partial_solve_wit_3 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j = 0)) (PreH2 : (j <= i)) (PreH3 : (j <= limit)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 2000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 21)) (PreH8 : (width = (limit + 1 ))) (PreH9 : (0 <= i)) (PreH10 : (i <= limit)) (PreH11 : (0 <= j)) (PreH12 : (j <= width)) (PreH13 : (0 <= ((i * width ) + j ))) (PreH14 : (((i * width ) + j ) <= (width * width ))) (PreH15 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH16 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH17 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH18 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH19 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full choose_mod (width * width ) coeff )
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ (j = 0) ”
  &&  “ (j <= i) ”
  &&  “ (j <= limit) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= 2000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (width = (limit + 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= limit) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= width) ”
  &&  “ (0 <= ((i * width ) + j )) ”
  &&  “ (((i * width ) + j ) <= (width * width )) ”
  &&  “ ((j <= limit) -> (((i * width ) + j ) < (width * width ))) ”
  &&  “ ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width )))) ”
  &&  “ ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width )))) ”
  &&  “ (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width )))) ”
  &&  “ (PascalPrefixTable limit k ((i * width ) + j ) coeff counts ) ”
  &&  (((choose_mod + (((i * width ) + j ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i choose_mod ((i * width ) + j ) 0 (width * width ) coeff )
  **  (IntArray.full prefix (width * width ) counts )
.

Definition P2822_prepare_partial_solve_wit_4 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j = i)) (PreH2 : (j <> 0)) (PreH3 : (j <= i)) (PreH4 : (j <= limit)) (PreH5 : (0 <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1 ))) (PreH10 : (0 <= i)) (PreH11 : (i <= limit)) (PreH12 : (0 <= j)) (PreH13 : (j <= width)) (PreH14 : (0 <= ((i * width ) + j ))) (PreH15 : (((i * width ) + j ) <= (width * width ))) (PreH16 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH17 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH18 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH19 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full choose_mod (width * width ) coeff )
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ (j = i) ”
  &&  “ (j <> 0) ”
  &&  “ (j <= i) ”
  &&  “ (j <= limit) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= 2000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (width = (limit + 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= limit) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= width) ”
  &&  “ (0 <= ((i * width ) + j )) ”
  &&  “ (((i * width ) + j ) <= (width * width )) ”
  &&  “ ((j <= limit) -> (((i * width ) + j ) < (width * width ))) ”
  &&  “ ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width )))) ”
  &&  “ ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width )))) ”
  &&  “ (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width )))) ”
  &&  “ (PascalPrefixTable limit k ((i * width ) + j ) coeff counts ) ”
  &&  (((choose_mod + (((i * width ) + j ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i choose_mod ((i * width ) + j ) 0 (width * width ) coeff )
  **  (IntArray.full prefix (width * width ) counts )
.

Definition P2822_prepare_partial_solve_wit_5 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <> i)) (PreH2 : (j <> 0)) (PreH3 : (j <= i)) (PreH4 : (j <= limit)) (PreH5 : (0 <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1 ))) (PreH10 : (0 <= i)) (PreH11 : (i <= limit)) (PreH12 : (0 <= j)) (PreH13 : (j <= width)) (PreH14 : (0 <= ((i * width ) + j ))) (PreH15 : (((i * width ) + j ) <= (width * width ))) (PreH16 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH17 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH18 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH19 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full choose_mod (width * width ) coeff )
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ (j <> i) ”
  &&  “ (j <> 0) ”
  &&  “ (j <= i) ”
  &&  “ (j <= limit) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= 2000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (width = (limit + 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= limit) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= width) ”
  &&  “ (0 <= ((i * width ) + j )) ”
  &&  “ (((i * width ) + j ) <= (width * width )) ”
  &&  “ ((j <= limit) -> (((i * width ) + j ) < (width * width ))) ”
  &&  “ ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width )))) ”
  &&  “ ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width )))) ”
  &&  “ (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width )))) ”
  &&  “ (PascalPrefixTable limit k ((i * width ) + j ) coeff counts ) ”
  &&  (((choose_mod + (((i * width ) + j ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i choose_mod ((i * width ) + j ) 0 (width * width ) coeff )
  **  (IntArray.full prefix (width * width ) counts )
.

Definition P2822_prepare_partial_solve_wit_6 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > i)) (PreH2 : (j <= limit)) (PreH3 : (0 <= limit)) (PreH4 : (limit <= 2000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 21)) (PreH7 : (width = (limit + 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i <= limit)) (PreH10 : (0 <= j)) (PreH11 : (j <= width)) (PreH12 : (0 <= ((i * width ) + j ))) (PreH13 : (((i * width ) + j ) <= (width * width ))) (PreH14 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH15 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH16 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH17 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH18 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full choose_mod (width * width ) coeff )
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ (j > i) ”
  &&  “ (j <= limit) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= 2000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (width = (limit + 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= limit) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= width) ”
  &&  “ (0 <= ((i * width ) + j )) ”
  &&  “ (((i * width ) + j ) <= (width * width )) ”
  &&  “ ((j <= limit) -> (((i * width ) + j ) < (width * width ))) ”
  &&  “ ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width )))) ”
  &&  “ ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width )))) ”
  &&  “ (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width )))) ”
  &&  “ (PascalPrefixTable limit k ((i * width ) + j ) coeff counts ) ”
  &&  (((choose_mod + (((i * width ) + j ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i choose_mod ((i * width ) + j ) 0 (width * width ) coeff )
  **  (IntArray.full prefix (width * width ) counts )
.

Definition P2822_prepare_partial_solve_wit_7 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i > 0)) (PreH2 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) = 0)) (PreH3 : (j <= i)) (PreH4 : (j <> i)) (PreH5 : (j <> 0)) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : (0 <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i <= limit)) (PreH15 : (0 <= j)) (PreH16 : (j <= width)) (PreH17 : (0 <= ((i * width ) + j ))) (PreH18 : (((i * width ) + j ) <= (width * width ))) (PreH19 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH20 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH21 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ (i > 0) ”
  &&  “ ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) = 0) ”
  &&  “ (j <= i) ”
  &&  “ (j <> i) ”
  &&  “ (j <> 0) ”
  &&  “ (j <= i) ”
  &&  “ (j <= limit) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= 2000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (width = (limit + 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= limit) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= width) ”
  &&  “ (0 <= ((i * width ) + j )) ”
  &&  “ (((i * width ) + j ) <= (width * width )) ”
  &&  “ ((j <= limit) -> (((i * width ) + j ) < (width * width ))) ”
  &&  “ ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width )))) ”
  &&  “ ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width )))) ”
  &&  “ (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width )))) ”
  &&  “ (PascalPrefixTable limit k ((i * width ) + j ) coeff counts ) ”
  &&  (((prefix + ((((i - 1 ) * width ) + j ) * sizeof(INT)))) # Int  |-> (Znth (((i - 1 ) * width ) + j ) counts 0))
  **  (IntArray.missing_i prefix (((i - 1 ) * width ) + j ) 0 (width * width ) counts )
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
.

Definition P2822_prepare_partial_solve_wit_8 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i > 0)) (PreH2 : (j > i)) (PreH3 : (j > i)) (PreH4 : (j <= limit)) (PreH5 : (0 <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1 ))) (PreH10 : (0 <= i)) (PreH11 : (i <= limit)) (PreH12 : (0 <= j)) (PreH13 : (j <= width)) (PreH14 : (0 <= ((i * width ) + j ))) (PreH15 : (((i * width ) + j ) <= (width * width ))) (PreH16 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH17 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH18 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH19 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (coeff)) )
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ (i > 0) ”
  &&  “ (j > i) ”
  &&  “ (j > i) ”
  &&  “ (j <= limit) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= 2000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (width = (limit + 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= limit) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= width) ”
  &&  “ (0 <= ((i * width ) + j )) ”
  &&  “ (((i * width ) + j ) <= (width * width )) ”
  &&  “ ((j <= limit) -> (((i * width ) + j ) < (width * width ))) ”
  &&  “ ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width )))) ”
  &&  “ ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width )))) ”
  &&  “ (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width )))) ”
  &&  “ (PascalPrefixTable limit k ((i * width ) + j ) coeff counts ) ”
  &&  (((prefix + ((((i - 1 ) * width ) + j ) * sizeof(INT)))) # Int  |-> (Znth (((i - 1 ) * width ) + j ) counts 0))
  **  (IntArray.missing_i prefix (((i - 1 ) * width ) + j ) 0 (width * width ) counts )
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (coeff)) )
.

Definition P2822_prepare_partial_solve_wit_9 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i > 0)) (PreH2 : (j <= i)) (PreH3 : (j = 0)) (PreH4 : (j <= i)) (PreH5 : (j <= limit)) (PreH6 : (0 <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1 ))) (PreH11 : (0 <= i)) (PreH12 : (i <= limit)) (PreH13 : (0 <= j)) (PreH14 : (j <= width)) (PreH15 : (0 <= ((i * width ) + j ))) (PreH16 : (((i * width ) + j ) <= (width * width ))) (PreH17 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH18 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH19 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH21 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ (i > 0) ”
  &&  “ (j <= i) ”
  &&  “ (j = 0) ”
  &&  “ (j <= i) ”
  &&  “ (j <= limit) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= 2000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (width = (limit + 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= limit) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= width) ”
  &&  “ (0 <= ((i * width ) + j )) ”
  &&  “ (((i * width ) + j ) <= (width * width )) ”
  &&  “ ((j <= limit) -> (((i * width ) + j ) < (width * width ))) ”
  &&  “ ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width )))) ”
  &&  “ ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width )))) ”
  &&  “ (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width )))) ”
  &&  “ (PascalPrefixTable limit k ((i * width ) + j ) coeff counts ) ”
  &&  (((prefix + ((((i - 1 ) * width ) + j ) * sizeof(INT)))) # Int  |-> (Znth (((i - 1 ) * width ) + j ) counts 0))
  **  (IntArray.missing_i prefix (((i - 1 ) * width ) + j ) 0 (width * width ) counts )
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
.

Definition P2822_prepare_partial_solve_wit_10 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i > 0)) (PreH2 : (j <= i)) (PreH3 : (j = i)) (PreH4 : (j <> 0)) (PreH5 : (j <= i)) (PreH6 : (j <= limit)) (PreH7 : (0 <= limit)) (PreH8 : (limit <= 2000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 21)) (PreH11 : (width = (limit + 1 ))) (PreH12 : (0 <= i)) (PreH13 : (i <= limit)) (PreH14 : (0 <= j)) (PreH15 : (j <= width)) (PreH16 : (0 <= ((i * width ) + j ))) (PreH17 : (((i * width ) + j ) <= (width * width ))) (PreH18 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH19 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH20 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH21 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ (i > 0) ”
  &&  “ (j <= i) ”
  &&  “ (j = i) ”
  &&  “ (j <> 0) ”
  &&  “ (j <= i) ”
  &&  “ (j <= limit) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= 2000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (width = (limit + 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= limit) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= width) ”
  &&  “ (0 <= ((i * width ) + j )) ”
  &&  “ (((i * width ) + j ) <= (width * width )) ”
  &&  “ ((j <= limit) -> (((i * width ) + j ) < (width * width ))) ”
  &&  “ ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width )))) ”
  &&  “ ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width )))) ”
  &&  “ (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width )))) ”
  &&  “ (PascalPrefixTable limit k ((i * width ) + j ) coeff counts ) ”
  &&  (((prefix + ((((i - 1 ) * width ) + j ) * sizeof(INT)))) # Int  |-> (Znth (((i - 1 ) * width ) + j ) counts 0))
  **  (IntArray.missing_i prefix (((i - 1 ) * width ) + j ) 0 (width * width ) counts )
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
.

Definition P2822_prepare_partial_solve_wit_11 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i > 0)) (PreH2 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) <> 0)) (PreH3 : (j <= i)) (PreH4 : (j <> i)) (PreH5 : (j <> 0)) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : (0 <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i <= limit)) (PreH15 : (0 <= j)) (PreH16 : (j <= width)) (PreH17 : (0 <= ((i * width ) + j ))) (PreH18 : (((i * width ) + j ) <= (width * width ))) (PreH19 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH20 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH21 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ (i > 0) ”
  &&  “ ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) <> 0) ”
  &&  “ (j <= i) ”
  &&  “ (j <> i) ”
  &&  “ (j <> 0) ”
  &&  “ (j <= i) ”
  &&  “ (j <= limit) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= 2000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (width = (limit + 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= limit) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= width) ”
  &&  “ (0 <= ((i * width ) + j )) ”
  &&  “ (((i * width ) + j ) <= (width * width )) ”
  &&  “ ((j <= limit) -> (((i * width ) + j ) < (width * width ))) ”
  &&  “ ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width )))) ”
  &&  “ ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width )))) ”
  &&  “ (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width )))) ”
  &&  “ (PascalPrefixTable limit k ((i * width ) + j ) coeff counts ) ”
  &&  (((prefix + ((((i - 1 ) * width ) + j ) * sizeof(INT)))) # Int  |-> (Znth (((i - 1 ) * width ) + j ) counts 0))
  **  (IntArray.missing_i prefix (((i - 1 ) * width ) + j ) 0 (width * width ) counts )
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
.

Definition P2822_prepare_partial_solve_wit_12 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) = 0)) (PreH4 : (j <= i)) (PreH5 : (j <> i)) (PreH6 : (j <> 0)) (PreH7 : (j <= i)) (PreH8 : (j <= limit)) (PreH9 : (0 <= limit)) (PreH10 : (limit <= 2000)) (PreH11 : (2 <= k)) (PreH12 : (k <= 21)) (PreH13 : (width = (limit + 1 ))) (PreH14 : (0 <= i)) (PreH15 : (i <= limit)) (PreH16 : (0 <= j)) (PreH17 : (j <= width)) (PreH18 : (0 <= ((i * width ) + j ))) (PreH19 : (((i * width ) + j ) <= (width * width ))) (PreH20 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH21 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH22 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH24 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
|--
  “ (j > 0) ”
  &&  “ (i > 0) ”
  &&  “ ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) = 0) ”
  &&  “ (j <= i) ”
  &&  “ (j <> i) ”
  &&  “ (j <> 0) ”
  &&  “ (j <= i) ”
  &&  “ (j <= limit) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= 2000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (width = (limit + 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= limit) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= width) ”
  &&  “ (0 <= ((i * width ) + j )) ”
  &&  “ (((i * width ) + j ) <= (width * width )) ”
  &&  “ ((j <= limit) -> (((i * width ) + j ) < (width * width ))) ”
  &&  “ ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width )))) ”
  &&  “ ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width )))) ”
  &&  “ (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width )))) ”
  &&  “ (PascalPrefixTable limit k ((i * width ) + j ) coeff counts ) ”
  &&  (((prefix + ((((i * width ) + j ) - 1 ) * sizeof(INT)))) # Int  |-> (Znth (((i * width ) + j ) - 1 ) counts 0))
  **  (IntArray.missing_i prefix (((i * width ) + j ) - 1 ) 0 (width * width ) counts )
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
.

Definition P2822_prepare_partial_solve_wit_13 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > i)) (PreH4 : (j > i)) (PreH5 : (j <= limit)) (PreH6 : (0 <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1 ))) (PreH11 : (0 <= i)) (PreH12 : (i <= limit)) (PreH13 : (0 <= j)) (PreH14 : (j <= width)) (PreH15 : (0 <= ((i * width ) + j ))) (PreH16 : (((i * width ) + j ) <= (width * width ))) (PreH17 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH18 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH19 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH21 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (coeff)) )
|--
  “ (j > 0) ”
  &&  “ (i > 0) ”
  &&  “ (j > i) ”
  &&  “ (j > i) ”
  &&  “ (j <= limit) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= 2000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (width = (limit + 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= limit) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= width) ”
  &&  “ (0 <= ((i * width ) + j )) ”
  &&  “ (((i * width ) + j ) <= (width * width )) ”
  &&  “ ((j <= limit) -> (((i * width ) + j ) < (width * width ))) ”
  &&  “ ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width )))) ”
  &&  “ ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width )))) ”
  &&  “ (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width )))) ”
  &&  “ (PascalPrefixTable limit k ((i * width ) + j ) coeff counts ) ”
  &&  (((prefix + ((((i * width ) + j ) - 1 ) * sizeof(INT)))) # Int  |-> (Znth (((i * width ) + j ) - 1 ) counts 0))
  **  (IntArray.missing_i prefix (((i * width ) + j ) - 1 ) 0 (width * width ) counts )
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (coeff)) )
.

Definition P2822_prepare_partial_solve_wit_14 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j <= i)) (PreH4 : (j = i)) (PreH5 : (j <> 0)) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : (0 <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i <= limit)) (PreH15 : (0 <= j)) (PreH16 : (j <= width)) (PreH17 : (0 <= ((i * width ) + j ))) (PreH18 : (((i * width ) + j ) <= (width * width ))) (PreH19 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH20 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH21 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
|--
  “ (j > 0) ”
  &&  “ (i > 0) ”
  &&  “ (j <= i) ”
  &&  “ (j = i) ”
  &&  “ (j <> 0) ”
  &&  “ (j <= i) ”
  &&  “ (j <= limit) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= 2000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (width = (limit + 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= limit) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= width) ”
  &&  “ (0 <= ((i * width ) + j )) ”
  &&  “ (((i * width ) + j ) <= (width * width )) ”
  &&  “ ((j <= limit) -> (((i * width ) + j ) < (width * width ))) ”
  &&  “ ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width )))) ”
  &&  “ ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width )))) ”
  &&  “ (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width )))) ”
  &&  “ (PascalPrefixTable limit k ((i * width ) + j ) coeff counts ) ”
  &&  (((prefix + ((((i * width ) + j ) - 1 ) * sizeof(INT)))) # Int  |-> (Znth (((i * width ) + j ) - 1 ) counts 0))
  **  (IntArray.missing_i prefix (((i * width ) + j ) - 1 ) 0 (width * width ) counts )
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
.

Definition P2822_prepare_partial_solve_wit_15 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) <> 0)) (PreH4 : (j <= i)) (PreH5 : (j <> i)) (PreH6 : (j <> 0)) (PreH7 : (j <= i)) (PreH8 : (j <= limit)) (PreH9 : (0 <= limit)) (PreH10 : (limit <= 2000)) (PreH11 : (2 <= k)) (PreH12 : (k <= 21)) (PreH13 : (width = (limit + 1 ))) (PreH14 : (0 <= i)) (PreH15 : (i <= limit)) (PreH16 : (0 <= j)) (PreH17 : (j <= width)) (PreH18 : (0 <= ((i * width ) + j ))) (PreH19 : (((i * width ) + j ) <= (width * width ))) (PreH20 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH21 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH22 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH24 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
|--
  “ (j > 0) ”
  &&  “ (i > 0) ”
  &&  “ ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) <> 0) ”
  &&  “ (j <= i) ”
  &&  “ (j <> i) ”
  &&  “ (j <> 0) ”
  &&  “ (j <= i) ”
  &&  “ (j <= limit) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= 2000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (width = (limit + 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= limit) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= width) ”
  &&  “ (0 <= ((i * width ) + j )) ”
  &&  “ (((i * width ) + j ) <= (width * width )) ”
  &&  “ ((j <= limit) -> (((i * width ) + j ) < (width * width ))) ”
  &&  “ ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width )))) ”
  &&  “ ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width )))) ”
  &&  “ (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width )))) ”
  &&  “ (PascalPrefixTable limit k ((i * width ) + j ) coeff counts ) ”
  &&  (((prefix + ((((i * width ) + j ) - 1 ) * sizeof(INT)))) # Int  |-> (Znth (((i * width ) + j ) - 1 ) counts 0))
  **  (IntArray.missing_i prefix (((i * width ) + j ) - 1 ) 0 (width * width ) counts )
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
.

Definition P2822_prepare_partial_solve_wit_16 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i <= 0)) (PreH3 : (j > i)) (PreH4 : (j > i)) (PreH5 : (j <= limit)) (PreH6 : (0 <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1 ))) (PreH11 : (0 <= i)) (PreH12 : (i <= limit)) (PreH13 : (0 <= j)) (PreH14 : (j <= width)) (PreH15 : (0 <= ((i * width ) + j ))) (PreH16 : (((i * width ) + j ) <= (width * width ))) (PreH17 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH18 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH19 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH20 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH21 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (coeff)) )
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ (j > 0) ”
  &&  “ (i <= 0) ”
  &&  “ (j > i) ”
  &&  “ (j > i) ”
  &&  “ (j <= limit) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= 2000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (width = (limit + 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= limit) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= width) ”
  &&  “ (0 <= ((i * width ) + j )) ”
  &&  “ (((i * width ) + j ) <= (width * width )) ”
  &&  “ ((j <= limit) -> (((i * width ) + j ) < (width * width ))) ”
  &&  “ ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width )))) ”
  &&  “ ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width )))) ”
  &&  “ (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width )))) ”
  &&  “ (PascalPrefixTable limit k ((i * width ) + j ) coeff counts ) ”
  &&  (((prefix + ((((i * width ) + j ) - 1 ) * sizeof(INT)))) # Int  |-> (Znth (((i * width ) + j ) - 1 ) counts 0))
  **  (IntArray.missing_i prefix (((i * width ) + j ) - 1 ) 0 (width * width ) counts )
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (coeff)) )
.

Definition P2822_prepare_partial_solve_wit_17 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) = 0)) (PreH6 : (j <= i)) (PreH7 : (j <> i)) (PreH8 : (j <> 0)) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : (0 <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1 ))) (PreH16 : (0 <= i)) (PreH17 : (i <= limit)) (PreH18 : (0 <= j)) (PreH19 : (j <= width)) (PreH20 : (0 <= ((i * width ) + j ))) (PreH21 : (((i * width ) + j ) <= (width * width ))) (PreH22 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH23 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH24 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH25 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH26 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
|--
  “ (j > 0) ”
  &&  “ (i > 0) ”
  &&  “ (j > 0) ”
  &&  “ (i > 0) ”
  &&  “ ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) = 0) ”
  &&  “ (j <= i) ”
  &&  “ (j <> i) ”
  &&  “ (j <> 0) ”
  &&  “ (j <= i) ”
  &&  “ (j <= limit) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= 2000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (width = (limit + 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= limit) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= width) ”
  &&  “ (0 <= ((i * width ) + j )) ”
  &&  “ (((i * width ) + j ) <= (width * width )) ”
  &&  “ ((j <= limit) -> (((i * width ) + j ) < (width * width ))) ”
  &&  “ ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width )))) ”
  &&  “ ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width )))) ”
  &&  “ (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width )))) ”
  &&  “ (PascalPrefixTable limit k ((i * width ) + j ) coeff counts ) ”
  &&  (((prefix + (((((i - 1 ) * width ) + j ) - 1 ) * sizeof(INT)))) # Int  |-> (Znth ((((i - 1 ) * width ) + j ) - 1 ) counts 0))
  **  (IntArray.missing_i prefix ((((i - 1 ) * width ) + j ) - 1 ) 0 (width * width ) counts )
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
.

Definition P2822_prepare_partial_solve_wit_18 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : (j > i)) (PreH6 : (j > i)) (PreH7 : (j <= limit)) (PreH8 : (0 <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i <= limit)) (PreH15 : (0 <= j)) (PreH16 : (j <= width)) (PreH17 : (0 <= ((i * width ) + j ))) (PreH18 : (((i * width ) + j ) <= (width * width ))) (PreH19 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH20 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH21 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (coeff)) )
|--
  “ (j > 0) ”
  &&  “ (i > 0) ”
  &&  “ (j > 0) ”
  &&  “ (i > 0) ”
  &&  “ (j > i) ”
  &&  “ (j > i) ”
  &&  “ (j <= limit) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= 2000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (width = (limit + 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= limit) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= width) ”
  &&  “ (0 <= ((i * width ) + j )) ”
  &&  “ (((i * width ) + j ) <= (width * width )) ”
  &&  “ ((j <= limit) -> (((i * width ) + j ) < (width * width ))) ”
  &&  “ ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width )))) ”
  &&  “ ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width )))) ”
  &&  “ (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width )))) ”
  &&  “ (PascalPrefixTable limit k ((i * width ) + j ) coeff counts ) ”
  &&  (((prefix + (((((i - 1 ) * width ) + j ) - 1 ) * sizeof(INT)))) # Int  |-> (Znth ((((i - 1 ) * width ) + j ) - 1 ) counts 0))
  **  (IntArray.missing_i prefix ((((i - 1 ) * width ) + j ) - 1 ) 0 (width * width ) counts )
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (coeff)) )
.

Definition P2822_prepare_partial_solve_wit_19 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : (j <= i)) (PreH6 : (j = i)) (PreH7 : (j <> 0)) (PreH8 : (j <= i)) (PreH9 : (j <= limit)) (PreH10 : (0 <= limit)) (PreH11 : (limit <= 2000)) (PreH12 : (2 <= k)) (PreH13 : (k <= 21)) (PreH14 : (width = (limit + 1 ))) (PreH15 : (0 <= i)) (PreH16 : (i <= limit)) (PreH17 : (0 <= j)) (PreH18 : (j <= width)) (PreH19 : (0 <= ((i * width ) + j ))) (PreH20 : (((i * width ) + j ) <= (width * width ))) (PreH21 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH22 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH23 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH24 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH25 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
|--
  “ (j > 0) ”
  &&  “ (i > 0) ”
  &&  “ (j > 0) ”
  &&  “ (i > 0) ”
  &&  “ (j <= i) ”
  &&  “ (j = i) ”
  &&  “ (j <> 0) ”
  &&  “ (j <= i) ”
  &&  “ (j <= limit) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= 2000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (width = (limit + 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= limit) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= width) ”
  &&  “ (0 <= ((i * width ) + j )) ”
  &&  “ (((i * width ) + j ) <= (width * width )) ”
  &&  “ ((j <= limit) -> (((i * width ) + j ) < (width * width ))) ”
  &&  “ ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width )))) ”
  &&  “ ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width )))) ”
  &&  “ (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width )))) ”
  &&  “ (PascalPrefixTable limit k ((i * width ) + j ) coeff counts ) ”
  &&  (((prefix + (((((i - 1 ) * width ) + j ) - 1 ) * sizeof(INT)))) # Int  |-> (Znth ((((i - 1 ) * width ) + j ) - 1 ) counts 0))
  **  (IntArray.missing_i prefix ((((i - 1 ) * width ) + j ) - 1 ) 0 (width * width ) counts )
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
.

Definition P2822_prepare_partial_solve_wit_20 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) <> 0)) (PreH6 : (j <= i)) (PreH7 : (j <> i)) (PreH8 : (j <> 0)) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : (0 <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1 ))) (PreH16 : (0 <= i)) (PreH17 : (i <= limit)) (PreH18 : (0 <= j)) (PreH19 : (j <= width)) (PreH20 : (0 <= ((i * width ) + j ))) (PreH21 : (((i * width ) + j ) <= (width * width ))) (PreH22 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH23 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH24 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH25 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH26 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
|--
  “ (j > 0) ”
  &&  “ (i > 0) ”
  &&  “ (j > 0) ”
  &&  “ (i > 0) ”
  &&  “ ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) <> 0) ”
  &&  “ (j <= i) ”
  &&  “ (j <> i) ”
  &&  “ (j <> 0) ”
  &&  “ (j <= i) ”
  &&  “ (j <= limit) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= 2000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (width = (limit + 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= limit) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= width) ”
  &&  “ (0 <= ((i * width ) + j )) ”
  &&  “ (((i * width ) + j ) <= (width * width )) ”
  &&  “ ((j <= limit) -> (((i * width ) + j ) < (width * width ))) ”
  &&  “ ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width )))) ”
  &&  “ ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width )))) ”
  &&  “ (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width )))) ”
  &&  “ (PascalPrefixTable limit k ((i * width ) + j ) coeff counts ) ”
  &&  (((prefix + (((((i - 1 ) * width ) + j ) - 1 ) * sizeof(INT)))) # Int  |-> (Znth ((((i - 1 ) * width ) + j ) - 1 ) counts 0))
  **  (IntArray.missing_i prefix ((((i - 1 ) * width ) + j ) - 1 ) 0 (width * width ) counts )
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
.

Definition P2822_prepare_partial_solve_wit_21 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) = 0)) (PreH6 : (j <= i)) (PreH7 : (j <> i)) (PreH8 : (j <> 0)) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : (0 <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1 ))) (PreH16 : (0 <= i)) (PreH17 : (i <= limit)) (PreH18 : (0 <= j)) (PreH19 : (j <= width)) (PreH20 : (0 <= ((i * width ) + j ))) (PreH21 : (((i * width ) + j ) <= (width * width ))) (PreH22 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH23 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH24 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH25 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH26 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
|--
  “ (j > 0) ”
  &&  “ (i > 0) ”
  &&  “ (j > 0) ”
  &&  “ (i > 0) ”
  &&  “ ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) = 0) ”
  &&  “ (j <= i) ”
  &&  “ (j <> i) ”
  &&  “ (j <> 0) ”
  &&  “ (j <= i) ”
  &&  “ (j <= limit) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= 2000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (width = (limit + 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= limit) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= width) ”
  &&  “ (0 <= ((i * width ) + j )) ”
  &&  “ (((i * width ) + j ) <= (width * width )) ”
  &&  “ ((j <= limit) -> (((i * width ) + j ) < (width * width ))) ”
  &&  “ ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width )))) ”
  &&  “ ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width )))) ”
  &&  “ (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width )))) ”
  &&  “ (PascalPrefixTable limit k ((i * width ) + j ) coeff counts ) ”
  &&  (((prefix + (((i * width ) + j ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i prefix ((i * width ) + j ) 0 (width * width ) counts )
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
.

Definition P2822_prepare_partial_solve_wit_22 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : (j > i)) (PreH6 : (j > i)) (PreH7 : (j <= limit)) (PreH8 : (0 <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i <= limit)) (PreH15 : (0 <= j)) (PreH16 : (j <= width)) (PreH17 : (0 <= ((i * width ) + j ))) (PreH18 : (((i * width ) + j ) <= (width * width ))) (PreH19 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH20 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH21 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (coeff)) )
|--
  “ (j > 0) ”
  &&  “ (i > 0) ”
  &&  “ (j > 0) ”
  &&  “ (i > 0) ”
  &&  “ (j > i) ”
  &&  “ (j > i) ”
  &&  “ (j <= limit) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= 2000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (width = (limit + 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= limit) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= width) ”
  &&  “ (0 <= ((i * width ) + j )) ”
  &&  “ (((i * width ) + j ) <= (width * width )) ”
  &&  “ ((j <= limit) -> (((i * width ) + j ) < (width * width ))) ”
  &&  “ ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width )))) ”
  &&  “ ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width )))) ”
  &&  “ (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width )))) ”
  &&  “ (PascalPrefixTable limit k ((i * width ) + j ) coeff counts ) ”
  &&  (((prefix + (((i * width ) + j ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i prefix ((i * width ) + j ) 0 (width * width ) counts )
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (coeff)) )
.

Definition P2822_prepare_partial_solve_wit_23 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : (j <= i)) (PreH6 : (j = i)) (PreH7 : (j <> 0)) (PreH8 : (j <= i)) (PreH9 : (j <= limit)) (PreH10 : (0 <= limit)) (PreH11 : (limit <= 2000)) (PreH12 : (2 <= k)) (PreH13 : (k <= 21)) (PreH14 : (width = (limit + 1 ))) (PreH15 : (0 <= i)) (PreH16 : (i <= limit)) (PreH17 : (0 <= j)) (PreH18 : (j <= width)) (PreH19 : (0 <= ((i * width ) + j ))) (PreH20 : (((i * width ) + j ) <= (width * width ))) (PreH21 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH22 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH23 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH24 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH25 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
|--
  “ (j > 0) ”
  &&  “ (i > 0) ”
  &&  “ (j > 0) ”
  &&  “ (i > 0) ”
  &&  “ (j <= i) ”
  &&  “ (j = i) ”
  &&  “ (j <> 0) ”
  &&  “ (j <= i) ”
  &&  “ (j <= limit) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= 2000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (width = (limit + 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= limit) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= width) ”
  &&  “ (0 <= ((i * width ) + j )) ”
  &&  “ (((i * width ) + j ) <= (width * width )) ”
  &&  “ ((j <= limit) -> (((i * width ) + j ) < (width * width ))) ”
  &&  “ ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width )))) ”
  &&  “ ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width )))) ”
  &&  “ (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width )))) ”
  &&  “ (PascalPrefixTable limit k ((i * width ) + j ) coeff counts ) ”
  &&  (((prefix + (((i * width ) + j ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i prefix ((i * width ) + j ) 0 (width * width ) counts )
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
.

Definition P2822_prepare_partial_solve_wit_24 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (i > 0)) (PreH3 : (j > 0)) (PreH4 : (i > 0)) (PreH5 : ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) <> 0)) (PreH6 : (j <= i)) (PreH7 : (j <> i)) (PreH8 : (j <> 0)) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : (0 <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1 ))) (PreH16 : (0 <= i)) (PreH17 : (i <= limit)) (PreH18 : (0 <= j)) (PreH19 : (j <= width)) (PreH20 : (0 <= ((i * width ) + j ))) (PreH21 : (((i * width ) + j ) <= (width * width ))) (PreH22 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH23 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH24 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH25 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH26 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
|--
  “ (j > 0) ”
  &&  “ (i > 0) ”
  &&  “ (j > 0) ”
  &&  “ (i > 0) ”
  &&  “ ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) ) <> 0) ”
  &&  “ (j <= i) ”
  &&  “ (j <> i) ”
  &&  “ (j <> 0) ”
  &&  “ (j <= i) ”
  &&  “ (j <= limit) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= 2000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (width = (limit + 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= limit) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= width) ”
  &&  “ (0 <= ((i * width ) + j )) ”
  &&  “ (((i * width ) + j ) <= (width * width )) ”
  &&  “ ((j <= limit) -> (((i * width ) + j ) < (width * width ))) ”
  &&  “ ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width )))) ”
  &&  “ ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width )))) ”
  &&  “ (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width )))) ”
  &&  “ (PascalPrefixTable limit k ((i * width ) + j ) coeff counts ) ”
  &&  (((prefix + (((i * width ) + j ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i prefix ((i * width ) + j ) 0 (width * width ) counts )
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) ((((Znth ((((i - 1 ) * width ) + j ) - 1 ) coeff 0) + (Znth (((i - 1 ) * width ) + j ) coeff 0) ) % ( k ) )) (coeff)) )
.

Definition P2822_prepare_partial_solve_wit_25 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i <= 0)) (PreH2 : (j <= 0)) (PreH3 : (i <= 0)) (PreH4 : (j <= i)) (PreH5 : (j = 0)) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : (0 <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i <= limit)) (PreH15 : (0 <= j)) (PreH16 : (j <= width)) (PreH17 : (0 <= ((i * width ) + j ))) (PreH18 : (((i * width ) + j ) <= (width * width ))) (PreH19 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH20 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH21 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
  **  (IntArray.full prefix (width * width ) counts )
|--
  “ (i <= 0) ”
  &&  “ (j <= 0) ”
  &&  “ (i <= 0) ”
  &&  “ (j <= i) ”
  &&  “ (j = 0) ”
  &&  “ (j <= i) ”
  &&  “ (j <= limit) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= 2000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (width = (limit + 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= limit) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= width) ”
  &&  “ (0 <= ((i * width ) + j )) ”
  &&  “ (((i * width ) + j ) <= (width * width )) ”
  &&  “ ((j <= limit) -> (((i * width ) + j ) < (width * width ))) ”
  &&  “ ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width )))) ”
  &&  “ ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width )))) ”
  &&  “ (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width )))) ”
  &&  “ (PascalPrefixTable limit k ((i * width ) + j ) coeff counts ) ”
  &&  (((prefix + (((i * width ) + j ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i prefix ((i * width ) + j ) 0 (width * width ) counts )
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
.

Definition P2822_prepare_partial_solve_wit_26 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (i <= 0)) (PreH2 : (j > 0)) (PreH3 : (i <= 0)) (PreH4 : (j > i)) (PreH5 : (j > i)) (PreH6 : (j <= limit)) (PreH7 : (0 <= limit)) (PreH8 : (limit <= 2000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 21)) (PreH11 : (width = (limit + 1 ))) (PreH12 : (0 <= i)) (PreH13 : (i <= limit)) (PreH14 : (0 <= j)) (PreH15 : (j <= width)) (PreH16 : (0 <= ((i * width ) + j ))) (PreH17 : (((i * width ) + j ) <= (width * width ))) (PreH18 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH19 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH20 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH21 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH22 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (coeff)) )
|--
  “ (i <= 0) ”
  &&  “ (j > 0) ”
  &&  “ (i <= 0) ”
  &&  “ (j > i) ”
  &&  “ (j > i) ”
  &&  “ (j <= limit) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= 2000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (width = (limit + 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= limit) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= width) ”
  &&  “ (0 <= ((i * width ) + j )) ”
  &&  “ (((i * width ) + j ) <= (width * width )) ”
  &&  “ ((j <= limit) -> (((i * width ) + j ) < (width * width ))) ”
  &&  “ ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width )))) ”
  &&  “ ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width )))) ”
  &&  “ (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width )))) ”
  &&  “ (PascalPrefixTable limit k ((i * width ) + j ) coeff counts ) ”
  &&  (((prefix + (((i * width ) + j ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i prefix ((i * width ) + j ) 0 (width * width ) counts )
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (0) (coeff)) )
.

Definition P2822_prepare_partial_solve_wit_27 :=
forall (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <= 0)) (PreH2 : (i > 0)) (PreH3 : (j <= 0)) (PreH4 : (i > 0)) (PreH5 : (j <= i)) (PreH6 : (j = 0)) (PreH7 : (j <= i)) (PreH8 : (j <= limit)) (PreH9 : (0 <= limit)) (PreH10 : (limit <= 2000)) (PreH11 : (2 <= k)) (PreH12 : (k <= 21)) (PreH13 : (width = (limit + 1 ))) (PreH14 : (0 <= i)) (PreH15 : (i <= limit)) (PreH16 : (0 <= j)) (PreH17 : (j <= width)) (PreH18 : (0 <= ((i * width ) + j ))) (PreH19 : (((i * width ) + j ) <= (width * width ))) (PreH20 : ((j <= limit) -> (((i * width ) + j ) < (width * width )))) (PreH21 : ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width ))))) (PreH22 : ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width ))))) (PreH23 : (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width ))))) (PreH24 : (PascalPrefixTable limit k ((i * width ) + j ) coeff counts )),
  (IntArray.full prefix (width * width ) counts )
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
|--
  “ (j <= 0) ”
  &&  “ (i > 0) ”
  &&  “ (j <= 0) ”
  &&  “ (i > 0) ”
  &&  “ (j <= i) ”
  &&  “ (j = 0) ”
  &&  “ (j <= i) ”
  &&  “ (j <= limit) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= 2000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (width = (limit + 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= limit) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= width) ”
  &&  “ (0 <= ((i * width ) + j )) ”
  &&  “ (((i * width ) + j ) <= (width * width )) ”
  &&  “ ((j <= limit) -> (((i * width ) + j ) < (width * width ))) ”
  &&  “ ((i > 0) -> ((0 <= (((i - 1 ) * width ) + j )) /\ ((((i - 1 ) * width ) + j ) < (width * width )))) ”
  &&  “ ((j > 0) -> ((0 <= (((i * width ) + j ) - 1 )) /\ ((((i * width ) + j ) - 1 ) < (width * width )))) ”
  &&  “ (((i > 0) /\ (j > 0)) -> ((0 <= ((((i - 1 ) * width ) + j ) - 1 )) /\ (((((i - 1 ) * width ) + j ) - 1 ) < (width * width )))) ”
  &&  “ (PascalPrefixTable limit k ((i * width ) + j ) coeff counts ) ”
  &&  (((prefix + (((i * width ) + j ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i prefix ((i * width ) + j ) 0 (width * width ) counts )
  **  (IntArray.full choose_mod (width * width ) ((@replace_Znth Z) (((i * width ) + j )) (1) (coeff)) )
.

(*----- Function P2822_query -----*)

Definition P2822_query_safety_wit_1 :=
forall (counts: (@list Z)) (k: Z) (n: Z) (m: Z) (limit: Z) (prefix: Z)  (PreH1 : (0 <= limit)) (PreH2 : (limit <= 2000)) (PreH3 : (0 <= n)) (PreH4 : (n <= limit)) (PreH5 : (0 <= m)) (PreH6 : (m <= limit)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r <= limit)) /\ (0 <= c)) /\ (c <= limit)) -> (BinomialRectangleCount r c k (Znth ((r * (limit + 1 ) ) + c ) counts 0) ))) (PreH10 : (0 <= ((n * (limit + 1 ) ) + m ))) (PreH11 : (((n * (limit + 1 ) ) + m ) < ((limit + 1 ) * (limit + 1 ) ))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  (IntArray.full prefix ((limit + 1 ) * (limit + 1 ) ) counts )
|--
  “ (((n * (limit + 1 ) ) + m ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((n * (limit + 1 ) ) + m )) ”
.

Definition P2822_query_safety_wit_2 :=
forall (counts: (@list Z)) (k: Z) (n: Z) (m: Z) (limit: Z) (prefix: Z)  (PreH1 : (0 <= limit)) (PreH2 : (limit <= 2000)) (PreH3 : (0 <= n)) (PreH4 : (n <= limit)) (PreH5 : (0 <= m)) (PreH6 : (m <= limit)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r <= limit)) /\ (0 <= c)) /\ (c <= limit)) -> (BinomialRectangleCount r c k (Znth ((r * (limit + 1 ) ) + c ) counts 0) ))) (PreH10 : (0 <= ((n * (limit + 1 ) ) + m ))) (PreH11 : (((n * (limit + 1 ) ) + m ) < ((limit + 1 ) * (limit + 1 ) ))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  (IntArray.full prefix ((limit + 1 ) * (limit + 1 ) ) counts )
|--
  “ ((n * (limit + 1 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n * (limit + 1 ) )) ”
.

Definition P2822_query_safety_wit_3 :=
forall (counts: (@list Z)) (k: Z) (n: Z) (m: Z) (limit: Z) (prefix: Z)  (PreH1 : (0 <= limit)) (PreH2 : (limit <= 2000)) (PreH3 : (0 <= n)) (PreH4 : (n <= limit)) (PreH5 : (0 <= m)) (PreH6 : (m <= limit)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r <= limit)) /\ (0 <= c)) /\ (c <= limit)) -> (BinomialRectangleCount r c k (Znth ((r * (limit + 1 ) ) + c ) counts 0) ))) (PreH10 : (0 <= ((n * (limit + 1 ) ) + m ))) (PreH11 : (((n * (limit + 1 ) ) + m ) < ((limit + 1 ) * (limit + 1 ) ))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  (IntArray.full prefix ((limit + 1 ) * (limit + 1 ) ) counts )
|--
  “ ((limit + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (limit + 1 )) ”
.

Definition P2822_query_safety_wit_4 :=
forall (counts: (@list Z)) (k: Z) (n: Z) (m: Z) (limit: Z) (prefix: Z)  (PreH1 : (0 <= limit)) (PreH2 : (limit <= 2000)) (PreH3 : (0 <= n)) (PreH4 : (n <= limit)) (PreH5 : (0 <= m)) (PreH6 : (m <= limit)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r <= limit)) /\ (0 <= c)) /\ (c <= limit)) -> (BinomialRectangleCount r c k (Znth ((r * (limit + 1 ) ) + c ) counts 0) ))) (PreH10 : (0 <= ((n * (limit + 1 ) ) + m ))) (PreH11 : (((n * (limit + 1 ) ) + m ) < ((limit + 1 ) * (limit + 1 ) ))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  (IntArray.full prefix ((limit + 1 ) * (limit + 1 ) ) counts )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P2822_query_return_wit_1 :=
(
forall (counts: (@list Z)) (k: Z) (n: Z) (m: Z) (limit: Z) (prefix: Z)  (PreH1 : (0 <= limit)) (PreH2 : (limit <= 2000)) (PreH3 : (0 <= n)) (PreH4 : (n <= limit)) (PreH5 : (0 <= m)) (PreH6 : (m <= limit)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r <= limit)) /\ (0 <= c)) /\ (c <= limit)) -> (BinomialRectangleCount r c k (Znth ((r * (limit + 1 ) ) + c ) counts 0) ))) (PreH10 : (0 <= ((n * (limit + 1 ) ) + m ))) (PreH11 : (((n * (limit + 1 ) ) + m ) < ((limit + 1 ) * (limit + 1 ) ))),
  (IntArray.full prefix ((limit + 1 ) * (limit + 1 ) ) counts )
|--
  “ (BinomialRectangleCount n m k (Znth ((n * (limit + 1 ) ) + m ) counts 0) ) ”
  &&  (IntArray.full prefix ((limit + 1 ) * (limit + 1 ) ) counts )
) \/
(
forall (counts: (@list Z)) (k: Z) (n: Z) (m: Z) (limit: Z)  (PreH1 : (0 <= limit)) (PreH2 : (limit <= 2000)) (PreH3 : (0 <= n)) (PreH4 : (n <= limit)) (PreH5 : (0 <= m)) (PreH6 : (m <= limit)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r <= limit)) /\ (0 <= c)) /\ (c <= limit)) -> (BinomialRectangleCount r c k (Znth ((r * (limit + 1 ) ) + c ) counts 0) ))) (PreH10 : (0 <= ((n * (limit + 1 ) ) + m ))) (PreH11 : (((n * (limit + 1 ) ) + m ) < ((limit + 1 ) * (limit + 1 ) ))),
  TT && emp 
|--
  “ (BinomialRectangleCount n m k (Znth ((n * (limit + 1 ) ) + m ) counts 0) ) ”
  &&  emp
).

Definition P2822_query_return_wit_1_split_goal_1 :=
forall (counts: (@list Z)) (k: Z) (n: Z) (m: Z) (limit: Z)  (PreH1 : (0 <= limit)) (PreH2 : (limit <= 2000)) (PreH3 : (0 <= n)) (PreH4 : (n <= limit)) (PreH5 : (0 <= m)) (PreH6 : (m <= limit)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r <= limit)) /\ (0 <= c)) /\ (c <= limit)) -> (BinomialRectangleCount r c k (Znth ((r * (limit + 1 ) ) + c ) counts 0) ))) (PreH10 : (0 <= ((n * (limit + 1 ) ) + m ))) (PreH11 : (((n * (limit + 1 ) ) + m ) < ((limit + 1 ) * (limit + 1 ) ))),
  (BinomialRectangleCount n m k (Znth ((n * (limit + 1 ) ) + m ) counts 0) )
.

Definition P2822_query_partial_solve_wit_1 :=
forall (counts: (@list Z)) (k: Z) (n: Z) (m: Z) (limit: Z) (prefix: Z)  (PreH1 : (0 <= limit)) (PreH2 : (limit <= 2000)) (PreH3 : (0 <= n)) (PreH4 : (n <= limit)) (PreH5 : (0 <= m)) (PreH6 : (m <= limit)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r <= limit)) /\ (0 <= c)) /\ (c <= limit)) -> (BinomialRectangleCount r c k (Znth ((r * (limit + 1 ) ) + c ) counts 0) ))) (PreH10 : (0 <= ((n * (limit + 1 ) ) + m ))) (PreH11 : (((n * (limit + 1 ) ) + m ) < ((limit + 1 ) * (limit + 1 ) ))),
  (IntArray.full prefix ((limit + 1 ) * (limit + 1 ) ) counts )
|--
  “ (0 <= limit) ”
  &&  “ (limit <= 2000) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= limit) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= limit) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r <= limit)) /\ (0 <= c)) /\ (c <= limit)) -> (BinomialRectangleCount r c k (Znth ((r * (limit + 1 ) ) + c ) counts 0) )) ”
  &&  “ (0 <= ((n * (limit + 1 ) ) + m )) ”
  &&  “ (((n * (limit + 1 ) ) + m ) < ((limit + 1 ) * (limit + 1 ) )) ”
  &&  (((prefix + (((n * (limit + 1 ) ) + m ) * sizeof(INT)))) # Int  |-> (Znth ((n * (limit + 1 ) ) + m ) counts 0))
  **  (IntArray.missing_i prefix ((n * (limit + 1 ) ) + m ) 0 ((limit + 1 ) * (limit + 1 ) ) counts )
.

(*----- Function P2822 -----*)

Definition P2822_safety_wit_1 :=
forall (n: Z) (m: Z) (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z))  (PreH1 : (PascalPrefixTable limit k ((limit + 1 ) * (limit + 1 ) ) coeff counts )) (PreH2 : (0 <= limit)) (PreH3 : (limit <= 2000)) (PreH4 : (0 <= n)) (PreH5 : (n <= limit)) (PreH6 : (0 <= m)) (PreH7 : (m <= limit)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (0 <= ((n * (limit + 1 ) ) + m ))) (PreH11 : (((n * (limit + 1 ) ) + m ) < ((limit + 1 ) * (limit + 1 ) ))),
  (IntArray.full choose_mod ((limit + 1 ) * (limit + 1 ) ) coeff )
  **  (IntArray.full prefix ((limit + 1 ) * (limit + 1 ) ) counts )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
|--
  “ (((n * (limit + 1 ) ) + m ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((n * (limit + 1 ) ) + m )) ”
.

Definition P2822_safety_wit_2 :=
forall (n: Z) (m: Z) (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z))  (PreH1 : (PascalPrefixTable limit k ((limit + 1 ) * (limit + 1 ) ) coeff counts )) (PreH2 : (0 <= limit)) (PreH3 : (limit <= 2000)) (PreH4 : (0 <= n)) (PreH5 : (n <= limit)) (PreH6 : (0 <= m)) (PreH7 : (m <= limit)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (0 <= ((n * (limit + 1 ) ) + m ))) (PreH11 : (((n * (limit + 1 ) ) + m ) < ((limit + 1 ) * (limit + 1 ) ))),
  (IntArray.full choose_mod ((limit + 1 ) * (limit + 1 ) ) coeff )
  **  (IntArray.full prefix ((limit + 1 ) * (limit + 1 ) ) counts )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
|--
  “ ((n * (limit + 1 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n * (limit + 1 ) )) ”
.

Definition P2822_safety_wit_3 :=
forall (n: Z) (m: Z) (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z))  (PreH1 : (PascalPrefixTable limit k ((limit + 1 ) * (limit + 1 ) ) coeff counts )) (PreH2 : (0 <= limit)) (PreH3 : (limit <= 2000)) (PreH4 : (0 <= n)) (PreH5 : (n <= limit)) (PreH6 : (0 <= m)) (PreH7 : (m <= limit)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (0 <= ((n * (limit + 1 ) ) + m ))) (PreH11 : (((n * (limit + 1 ) ) + m ) < ((limit + 1 ) * (limit + 1 ) ))),
  (IntArray.full choose_mod ((limit + 1 ) * (limit + 1 ) ) coeff )
  **  (IntArray.full prefix ((limit + 1 ) * (limit + 1 ) ) counts )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
|--
  “ ((limit + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (limit + 1 )) ”
.

Definition P2822_safety_wit_4 :=
forall (n: Z) (m: Z) (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z))  (PreH1 : (PascalPrefixTable limit k ((limit + 1 ) * (limit + 1 ) ) coeff counts )) (PreH2 : (0 <= limit)) (PreH3 : (limit <= 2000)) (PreH4 : (0 <= n)) (PreH5 : (n <= limit)) (PreH6 : (0 <= m)) (PreH7 : (m <= limit)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (0 <= ((n * (limit + 1 ) ) + m ))) (PreH11 : (((n * (limit + 1 ) ) + m ) < ((limit + 1 ) * (limit + 1 ) ))),
  (IntArray.full choose_mod ((limit + 1 ) * (limit + 1 ) ) coeff )
  **  (IntArray.full prefix ((limit + 1 ) * (limit + 1 ) ) counts )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "choose_mod" ) )) # Ptr  |-> choose_mod)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P2822_return_wit_1 :=
(
forall (n: Z) (m: Z) (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z))  (PreH1 : (PascalPrefixTable limit k ((limit + 1 ) * (limit + 1 ) ) coeff counts )) (PreH2 : (0 <= limit)) (PreH3 : (limit <= 2000)) (PreH4 : (0 <= n)) (PreH5 : (n <= limit)) (PreH6 : (0 <= m)) (PreH7 : (m <= limit)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (0 <= ((n * (limit + 1 ) ) + m ))) (PreH11 : (((n * (limit + 1 ) ) + m ) < ((limit + 1 ) * (limit + 1 ) ))),
  (IntArray.full prefix ((limit + 1 ) * (limit + 1 ) ) counts )
  **  (IntArray.full choose_mod ((limit + 1 ) * (limit + 1 ) ) coeff )
|--
  EX (coeff_2: (@list Z))  (counts_2: (@list Z)) ,
  “ (BinomialRectangleCount n m k (Znth ((n * (limit + 1 ) ) + m ) counts 0) ) ”
  &&  “ (PascalPrefixTable limit k ((limit + 1 ) * (limit + 1 ) ) coeff_2 counts_2 ) ”
  &&  (IntArray.full choose_mod ((limit + 1 ) * (limit + 1 ) ) coeff_2 )
  **  (IntArray.full prefix ((limit + 1 ) * (limit + 1 ) ) counts_2 )
) \/
(
forall (n: Z) (m: Z) (limit: Z) (k: Z) (coeff: (@list Z)) (counts: (@list Z))  (PreH1 : (PascalPrefixTable limit k ((limit + 1 ) * (limit + 1 ) ) coeff counts )) (PreH2 : (0 <= limit)) (PreH3 : (limit <= 2000)) (PreH4 : (0 <= n)) (PreH5 : (n <= limit)) (PreH6 : (0 <= m)) (PreH7 : (m <= limit)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (0 <= ((n * (limit + 1 ) ) + m ))) (PreH11 : (((n * (limit + 1 ) ) + m ) < ((limit + 1 ) * (limit + 1 ) ))),
  TT && emp 
|--
  “ (BinomialRectangleCount n m k (Znth ((n * (limit + 1 ) ) + m ) counts 0) ) ”
  &&  emp
).

Definition P2822_return_wit_1_split_goal_1 :=
forall (n: Z) (m: Z) (limit: Z) (k: Z) (coeff: (@list Z)) (counts: (@list Z))  (PreH1 : (PascalPrefixTable limit k ((limit + 1 ) * (limit + 1 ) ) coeff counts )) (PreH2 : (0 <= limit)) (PreH3 : (limit <= 2000)) (PreH4 : (0 <= n)) (PreH5 : (n <= limit)) (PreH6 : (0 <= m)) (PreH7 : (m <= limit)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (0 <= ((n * (limit + 1 ) ) + m ))) (PreH11 : (((n * (limit + 1 ) ) + m ) < ((limit + 1 ) * (limit + 1 ) ))),
  (BinomialRectangleCount n m k (Znth ((n * (limit + 1 ) ) + m ) counts 0) )
.

Definition P2822_partial_solve_wit_1 :=
forall (n: Z) (m: Z) (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z)  (PreH1 : (0 <= limit)) (PreH2 : (limit <= 2000)) (PreH3 : (0 <= n)) (PreH4 : (n <= limit)) (PreH5 : (0 <= m)) (PreH6 : (m <= limit)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (0 <= ((n * (limit + 1 ) ) + m ))) (PreH10 : (((n * (limit + 1 ) ) + m ) < ((limit + 1 ) * (limit + 1 ) ))),
  (IntArray.full_shape choose_mod ((limit + 1 ) * (limit + 1 ) ) )
  **  (IntArray.full_shape prefix ((limit + 1 ) * (limit + 1 ) ) )
|--
  “ (0 <= limit) ”
  &&  “ (limit <= 2000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= 2000) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= limit) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= limit) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (0 <= ((n * (limit + 1 ) ) + m )) ”
  &&  “ (((n * (limit + 1 ) ) + m ) < ((limit + 1 ) * (limit + 1 ) )) ”
  &&  (IntArray.full_shape choose_mod ((limit + 1 ) * (limit + 1 ) ) )
  **  (IntArray.full_shape prefix ((limit + 1 ) * (limit + 1 ) ) )
.

Definition P2822_partial_solve_wit_2 :=
forall (n: Z) (m: Z) (limit: Z) (k: Z) (choose_mod: Z) (prefix: Z) (coeff: (@list Z)) (counts: (@list Z))  (PreH1 : (PascalPrefixTable limit k ((limit + 1 ) * (limit + 1 ) ) coeff counts )) (PreH2 : (0 <= limit)) (PreH3 : (limit <= 2000)) (PreH4 : (0 <= n)) (PreH5 : (n <= limit)) (PreH6 : (0 <= m)) (PreH7 : (m <= limit)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (0 <= ((n * (limit + 1 ) ) + m ))) (PreH11 : (((n * (limit + 1 ) ) + m ) < ((limit + 1 ) * (limit + 1 ) ))),
  (IntArray.full choose_mod ((limit + 1 ) * (limit + 1 ) ) coeff )
  **  (IntArray.full prefix ((limit + 1 ) * (limit + 1 ) ) counts )
|--
  “ (PascalPrefixTable limit k ((limit + 1 ) * (limit + 1 ) ) coeff counts ) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= 2000) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= limit) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= limit) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (0 <= ((n * (limit + 1 ) ) + m )) ”
  &&  “ (((n * (limit + 1 ) ) + m ) < ((limit + 1 ) * (limit + 1 ) )) ”
  &&  (((prefix + (((n * (limit + 1 ) ) + m ) * sizeof(INT)))) # Int  |-> (Znth ((n * (limit + 1 ) ) + m ) counts 0))
  **  (IntArray.missing_i prefix ((n * (limit + 1 ) ) + m ) 0 ((limit + 1 ) * (limit + 1 ) ) counts )
  **  (IntArray.full choose_mod ((limit + 1 ) * (limit + 1 ) ) coeff )
.

Module Type VC_Correct.


Axiom proof_of_P2822_prepare_safety_wit_1 : P2822_prepare_safety_wit_1.
Axiom proof_of_P2822_prepare_safety_wit_2 : P2822_prepare_safety_wit_2.
Axiom proof_of_P2822_prepare_safety_wit_3 : P2822_prepare_safety_wit_3.
Axiom proof_of_P2822_prepare_safety_wit_4 : P2822_prepare_safety_wit_4.
Axiom proof_of_P2822_prepare_safety_wit_5 : P2822_prepare_safety_wit_5.
Axiom proof_of_P2822_prepare_safety_wit_6 : P2822_prepare_safety_wit_6.
Axiom proof_of_P2822_prepare_safety_wit_7 : P2822_prepare_safety_wit_7.
Axiom proof_of_P2822_prepare_safety_wit_8 : P2822_prepare_safety_wit_8.
Axiom proof_of_P2822_prepare_safety_wit_9 : P2822_prepare_safety_wit_9.
Axiom proof_of_P2822_prepare_safety_wit_10 : P2822_prepare_safety_wit_10.
Axiom proof_of_P2822_prepare_safety_wit_11 : P2822_prepare_safety_wit_11.
Axiom proof_of_P2822_prepare_safety_wit_12 : P2822_prepare_safety_wit_12.
Axiom proof_of_P2822_prepare_safety_wit_13 : P2822_prepare_safety_wit_13.
Axiom proof_of_P2822_prepare_safety_wit_14 : P2822_prepare_safety_wit_14.
Axiom proof_of_P2822_prepare_safety_wit_15 : P2822_prepare_safety_wit_15.
Axiom proof_of_P2822_prepare_safety_wit_16 : P2822_prepare_safety_wit_16.
Axiom proof_of_P2822_prepare_safety_wit_17 : P2822_prepare_safety_wit_17.
Axiom proof_of_P2822_prepare_safety_wit_18 : P2822_prepare_safety_wit_18.
Axiom proof_of_P2822_prepare_safety_wit_19 : P2822_prepare_safety_wit_19.
Axiom proof_of_P2822_prepare_safety_wit_20 : P2822_prepare_safety_wit_20.
Axiom proof_of_P2822_prepare_safety_wit_21 : P2822_prepare_safety_wit_21.
Axiom proof_of_P2822_prepare_safety_wit_22 : P2822_prepare_safety_wit_22.
Axiom proof_of_P2822_prepare_safety_wit_23 : P2822_prepare_safety_wit_23.
Axiom proof_of_P2822_prepare_safety_wit_24 : P2822_prepare_safety_wit_24.
Axiom proof_of_P2822_prepare_safety_wit_25 : P2822_prepare_safety_wit_25.
Axiom proof_of_P2822_prepare_safety_wit_26 : P2822_prepare_safety_wit_26.
Axiom proof_of_P2822_prepare_safety_wit_27 : P2822_prepare_safety_wit_27.
Axiom proof_of_P2822_prepare_safety_wit_28 : P2822_prepare_safety_wit_28.
Axiom proof_of_P2822_prepare_safety_wit_29 : P2822_prepare_safety_wit_29.
Axiom proof_of_P2822_prepare_safety_wit_30 : P2822_prepare_safety_wit_30.
Axiom proof_of_P2822_prepare_safety_wit_31 : P2822_prepare_safety_wit_31.
Axiom proof_of_P2822_prepare_safety_wit_32 : P2822_prepare_safety_wit_32.
Axiom proof_of_P2822_prepare_safety_wit_33 : P2822_prepare_safety_wit_33.
Axiom proof_of_P2822_prepare_safety_wit_34 : P2822_prepare_safety_wit_34.
Axiom proof_of_P2822_prepare_safety_wit_35 : P2822_prepare_safety_wit_35.
Axiom proof_of_P2822_prepare_safety_wit_36 : P2822_prepare_safety_wit_36.
Axiom proof_of_P2822_prepare_safety_wit_37 : P2822_prepare_safety_wit_37.
Axiom proof_of_P2822_prepare_safety_wit_38 : P2822_prepare_safety_wit_38.
Axiom proof_of_P2822_prepare_safety_wit_39 : P2822_prepare_safety_wit_39.
Axiom proof_of_P2822_prepare_safety_wit_40 : P2822_prepare_safety_wit_40.
Axiom proof_of_P2822_prepare_safety_wit_41 : P2822_prepare_safety_wit_41.
Axiom proof_of_P2822_prepare_safety_wit_42 : P2822_prepare_safety_wit_42.
Axiom proof_of_P2822_prepare_safety_wit_43 : P2822_prepare_safety_wit_43.
Axiom proof_of_P2822_prepare_safety_wit_44 : P2822_prepare_safety_wit_44.
Axiom proof_of_P2822_prepare_safety_wit_45 : P2822_prepare_safety_wit_45.
Axiom proof_of_P2822_prepare_safety_wit_46 : P2822_prepare_safety_wit_46.
Axiom proof_of_P2822_prepare_safety_wit_47 : P2822_prepare_safety_wit_47.
Axiom proof_of_P2822_prepare_safety_wit_48 : P2822_prepare_safety_wit_48.
Axiom proof_of_P2822_prepare_safety_wit_49 : P2822_prepare_safety_wit_49.
Axiom proof_of_P2822_prepare_safety_wit_50 : P2822_prepare_safety_wit_50.
Axiom proof_of_P2822_prepare_safety_wit_51 : P2822_prepare_safety_wit_51.
Axiom proof_of_P2822_prepare_safety_wit_52 : P2822_prepare_safety_wit_52.
Axiom proof_of_P2822_prepare_safety_wit_53 : P2822_prepare_safety_wit_53.
Axiom proof_of_P2822_prepare_safety_wit_54 : P2822_prepare_safety_wit_54.
Axiom proof_of_P2822_prepare_safety_wit_55 : P2822_prepare_safety_wit_55.
Axiom proof_of_P2822_prepare_safety_wit_56 : P2822_prepare_safety_wit_56.
Axiom proof_of_P2822_prepare_safety_wit_57 : P2822_prepare_safety_wit_57.
Axiom proof_of_P2822_prepare_safety_wit_58 : P2822_prepare_safety_wit_58.
Axiom proof_of_P2822_prepare_safety_wit_59 : P2822_prepare_safety_wit_59.
Axiom proof_of_P2822_prepare_safety_wit_60 : P2822_prepare_safety_wit_60.
Axiom proof_of_P2822_prepare_safety_wit_61 : P2822_prepare_safety_wit_61.
Axiom proof_of_P2822_prepare_safety_wit_62 : P2822_prepare_safety_wit_62.
Axiom proof_of_P2822_prepare_safety_wit_63 : P2822_prepare_safety_wit_63.
Axiom proof_of_P2822_prepare_safety_wit_64 : P2822_prepare_safety_wit_64.
Axiom proof_of_P2822_prepare_safety_wit_65 : P2822_prepare_safety_wit_65.
Axiom proof_of_P2822_prepare_safety_wit_66 : P2822_prepare_safety_wit_66.
Axiom proof_of_P2822_prepare_safety_wit_67 : P2822_prepare_safety_wit_67.
Axiom proof_of_P2822_prepare_safety_wit_68 : P2822_prepare_safety_wit_68.
Axiom proof_of_P2822_prepare_safety_wit_69 : P2822_prepare_safety_wit_69.
Axiom proof_of_P2822_prepare_safety_wit_70 : P2822_prepare_safety_wit_70.
Axiom proof_of_P2822_prepare_safety_wit_71 : P2822_prepare_safety_wit_71.
Axiom proof_of_P2822_prepare_safety_wit_72 : P2822_prepare_safety_wit_72.
Axiom proof_of_P2822_prepare_safety_wit_73 : P2822_prepare_safety_wit_73.
Axiom proof_of_P2822_prepare_safety_wit_74 : P2822_prepare_safety_wit_74.
Axiom proof_of_P2822_prepare_safety_wit_75 : P2822_prepare_safety_wit_75.
Axiom proof_of_P2822_prepare_safety_wit_76 : P2822_prepare_safety_wit_76.
Axiom proof_of_P2822_prepare_safety_wit_77 : P2822_prepare_safety_wit_77.
Axiom proof_of_P2822_prepare_safety_wit_78 : P2822_prepare_safety_wit_78.
Axiom proof_of_P2822_prepare_safety_wit_79 : P2822_prepare_safety_wit_79.
Axiom proof_of_P2822_prepare_safety_wit_80 : P2822_prepare_safety_wit_80.
Axiom proof_of_P2822_prepare_safety_wit_81 : P2822_prepare_safety_wit_81.
Axiom proof_of_P2822_prepare_safety_wit_82 : P2822_prepare_safety_wit_82.
Axiom proof_of_P2822_prepare_safety_wit_83 : P2822_prepare_safety_wit_83.
Axiom proof_of_P2822_prepare_safety_wit_84 : P2822_prepare_safety_wit_84.
Axiom proof_of_P2822_prepare_safety_wit_85 : P2822_prepare_safety_wit_85.
Axiom proof_of_P2822_prepare_safety_wit_86 : P2822_prepare_safety_wit_86.
Axiom proof_of_P2822_prepare_safety_wit_87 : P2822_prepare_safety_wit_87.
Axiom proof_of_P2822_prepare_safety_wit_88 : P2822_prepare_safety_wit_88.
Axiom proof_of_P2822_prepare_safety_wit_89 : P2822_prepare_safety_wit_89.
Axiom proof_of_P2822_prepare_safety_wit_90 : P2822_prepare_safety_wit_90.
Axiom proof_of_P2822_prepare_safety_wit_91 : P2822_prepare_safety_wit_91.
Axiom proof_of_P2822_prepare_safety_wit_92 : P2822_prepare_safety_wit_92.
Axiom proof_of_P2822_prepare_safety_wit_93 : P2822_prepare_safety_wit_93.
Axiom proof_of_P2822_prepare_safety_wit_94 : P2822_prepare_safety_wit_94.
Axiom proof_of_P2822_prepare_safety_wit_95 : P2822_prepare_safety_wit_95.
Axiom proof_of_P2822_prepare_safety_wit_96 : P2822_prepare_safety_wit_96.
Axiom proof_of_P2822_prepare_safety_wit_97 : P2822_prepare_safety_wit_97.
Axiom proof_of_P2822_prepare_safety_wit_98 : P2822_prepare_safety_wit_98.
Axiom proof_of_P2822_prepare_safety_wit_99 : P2822_prepare_safety_wit_99.
Axiom proof_of_P2822_prepare_safety_wit_100 : P2822_prepare_safety_wit_100.
Axiom proof_of_P2822_prepare_safety_wit_101 : P2822_prepare_safety_wit_101.
Axiom proof_of_P2822_prepare_safety_wit_102 : P2822_prepare_safety_wit_102.
Axiom proof_of_P2822_prepare_safety_wit_103 : P2822_prepare_safety_wit_103.
Axiom proof_of_P2822_prepare_safety_wit_104 : P2822_prepare_safety_wit_104.
Axiom proof_of_P2822_prepare_safety_wit_105 : P2822_prepare_safety_wit_105.
Axiom proof_of_P2822_prepare_safety_wit_106 : P2822_prepare_safety_wit_106.
Axiom proof_of_P2822_prepare_safety_wit_107 : P2822_prepare_safety_wit_107.
Axiom proof_of_P2822_prepare_safety_wit_108 : P2822_prepare_safety_wit_108.
Axiom proof_of_P2822_prepare_safety_wit_109 : P2822_prepare_safety_wit_109.
Axiom proof_of_P2822_prepare_safety_wit_110 : P2822_prepare_safety_wit_110.
Axiom proof_of_P2822_prepare_safety_wit_111 : P2822_prepare_safety_wit_111.
Axiom proof_of_P2822_prepare_safety_wit_112 : P2822_prepare_safety_wit_112.
Axiom proof_of_P2822_prepare_safety_wit_113 : P2822_prepare_safety_wit_113.
Axiom proof_of_P2822_prepare_safety_wit_114 : P2822_prepare_safety_wit_114.
Axiom proof_of_P2822_prepare_safety_wit_115 : P2822_prepare_safety_wit_115.
Axiom proof_of_P2822_prepare_safety_wit_116 : P2822_prepare_safety_wit_116.
Axiom proof_of_P2822_prepare_safety_wit_117 : P2822_prepare_safety_wit_117.
Axiom proof_of_P2822_prepare_safety_wit_118 : P2822_prepare_safety_wit_118.
Axiom proof_of_P2822_prepare_safety_wit_119 : P2822_prepare_safety_wit_119.
Axiom proof_of_P2822_prepare_safety_wit_120 : P2822_prepare_safety_wit_120.
Axiom proof_of_P2822_prepare_safety_wit_121 : P2822_prepare_safety_wit_121.
Axiom proof_of_P2822_prepare_safety_wit_122 : P2822_prepare_safety_wit_122.
Axiom proof_of_P2822_prepare_safety_wit_123 : P2822_prepare_safety_wit_123.
Axiom proof_of_P2822_prepare_safety_wit_124 : P2822_prepare_safety_wit_124.
Axiom proof_of_P2822_prepare_safety_wit_125 : P2822_prepare_safety_wit_125.
Axiom proof_of_P2822_prepare_safety_wit_126 : P2822_prepare_safety_wit_126.
Axiom proof_of_P2822_prepare_safety_wit_127 : P2822_prepare_safety_wit_127.
Axiom proof_of_P2822_prepare_safety_wit_128 : P2822_prepare_safety_wit_128.
Axiom proof_of_P2822_prepare_safety_wit_129 : P2822_prepare_safety_wit_129.
Axiom proof_of_P2822_prepare_safety_wit_130 : P2822_prepare_safety_wit_130.
Axiom proof_of_P2822_prepare_safety_wit_131 : P2822_prepare_safety_wit_131.
Axiom proof_of_P2822_prepare_safety_wit_132 : P2822_prepare_safety_wit_132.
Axiom proof_of_P2822_prepare_safety_wit_133 : P2822_prepare_safety_wit_133.
Axiom proof_of_P2822_prepare_safety_wit_134 : P2822_prepare_safety_wit_134.
Axiom proof_of_P2822_prepare_safety_wit_135 : P2822_prepare_safety_wit_135.
Axiom proof_of_P2822_prepare_safety_wit_136 : P2822_prepare_safety_wit_136.
Axiom proof_of_P2822_prepare_safety_wit_137 : P2822_prepare_safety_wit_137.
Axiom proof_of_P2822_prepare_safety_wit_138 : P2822_prepare_safety_wit_138.
Axiom proof_of_P2822_prepare_safety_wit_139 : P2822_prepare_safety_wit_139.
Axiom proof_of_P2822_prepare_safety_wit_140 : P2822_prepare_safety_wit_140.
Axiom proof_of_P2822_prepare_safety_wit_141 : P2822_prepare_safety_wit_141.
Axiom proof_of_P2822_prepare_safety_wit_142 : P2822_prepare_safety_wit_142.
Axiom proof_of_P2822_prepare_safety_wit_143 : P2822_prepare_safety_wit_143.
Axiom proof_of_P2822_prepare_safety_wit_144 : P2822_prepare_safety_wit_144.
Axiom proof_of_P2822_prepare_safety_wit_145 : P2822_prepare_safety_wit_145.
Axiom proof_of_P2822_prepare_safety_wit_146 : P2822_prepare_safety_wit_146.
Axiom proof_of_P2822_prepare_safety_wit_147 : P2822_prepare_safety_wit_147.
Axiom proof_of_P2822_prepare_safety_wit_148 : P2822_prepare_safety_wit_148.
Axiom proof_of_P2822_prepare_safety_wit_149 : P2822_prepare_safety_wit_149.
Axiom proof_of_P2822_prepare_safety_wit_150 : P2822_prepare_safety_wit_150.
Axiom proof_of_P2822_prepare_safety_wit_151 : P2822_prepare_safety_wit_151.
Axiom proof_of_P2822_prepare_safety_wit_152 : P2822_prepare_safety_wit_152.
Axiom proof_of_P2822_prepare_safety_wit_153 : P2822_prepare_safety_wit_153.
Axiom proof_of_P2822_prepare_safety_wit_154 : P2822_prepare_safety_wit_154.
Axiom proof_of_P2822_prepare_safety_wit_155 : P2822_prepare_safety_wit_155.
Axiom proof_of_P2822_prepare_safety_wit_156 : P2822_prepare_safety_wit_156.
Axiom proof_of_P2822_prepare_safety_wit_157 : P2822_prepare_safety_wit_157.
Axiom proof_of_P2822_prepare_safety_wit_158 : P2822_prepare_safety_wit_158.
Axiom proof_of_P2822_prepare_safety_wit_159 : P2822_prepare_safety_wit_159.
Axiom proof_of_P2822_prepare_safety_wit_160 : P2822_prepare_safety_wit_160.
Axiom proof_of_P2822_prepare_safety_wit_161 : P2822_prepare_safety_wit_161.
Axiom proof_of_P2822_prepare_safety_wit_162 : P2822_prepare_safety_wit_162.
Axiom proof_of_P2822_prepare_safety_wit_163 : P2822_prepare_safety_wit_163.
Axiom proof_of_P2822_prepare_safety_wit_164 : P2822_prepare_safety_wit_164.
Axiom proof_of_P2822_prepare_safety_wit_165 : P2822_prepare_safety_wit_165.
Axiom proof_of_P2822_prepare_safety_wit_166 : P2822_prepare_safety_wit_166.
Axiom proof_of_P2822_prepare_safety_wit_167 : P2822_prepare_safety_wit_167.
Axiom proof_of_P2822_prepare_safety_wit_168 : P2822_prepare_safety_wit_168.
Axiom proof_of_P2822_prepare_safety_wit_169 : P2822_prepare_safety_wit_169.
Axiom proof_of_P2822_prepare_safety_wit_170 : P2822_prepare_safety_wit_170.
Axiom proof_of_P2822_prepare_safety_wit_171 : P2822_prepare_safety_wit_171.
Axiom proof_of_P2822_prepare_safety_wit_172 : P2822_prepare_safety_wit_172.
Axiom proof_of_P2822_prepare_safety_wit_173 : P2822_prepare_safety_wit_173.
Axiom proof_of_P2822_prepare_safety_wit_174 : P2822_prepare_safety_wit_174.
Axiom proof_of_P2822_prepare_entail_wit_1 : P2822_prepare_entail_wit_1.
Axiom proof_of_P2822_prepare_entail_wit_2 : P2822_prepare_entail_wit_2.
Axiom proof_of_P2822_prepare_entail_wit_3_1 : P2822_prepare_entail_wit_3_1.
Axiom proof_of_P2822_prepare_entail_wit_3_2 : P2822_prepare_entail_wit_3_2.
Axiom proof_of_P2822_prepare_entail_wit_3_3 : P2822_prepare_entail_wit_3_3.
Axiom proof_of_P2822_prepare_entail_wit_3_4 : P2822_prepare_entail_wit_3_4.
Axiom proof_of_P2822_prepare_entail_wit_3_5 : P2822_prepare_entail_wit_3_5.
Axiom proof_of_P2822_prepare_entail_wit_3_6 : P2822_prepare_entail_wit_3_6.
Axiom proof_of_P2822_prepare_entail_wit_3_7 : P2822_prepare_entail_wit_3_7.
Axiom proof_of_P2822_prepare_entail_wit_4 : P2822_prepare_entail_wit_4.
Axiom proof_of_P2822_prepare_return_wit_1 : P2822_prepare_return_wit_1.
Axiom proof_of_P2822_prepare_partial_solve_wit_1 : P2822_prepare_partial_solve_wit_1.
Axiom proof_of_P2822_prepare_partial_solve_wit_2 : P2822_prepare_partial_solve_wit_2.
Axiom proof_of_P2822_prepare_partial_solve_wit_3 : P2822_prepare_partial_solve_wit_3.
Axiom proof_of_P2822_prepare_partial_solve_wit_4 : P2822_prepare_partial_solve_wit_4.
Axiom proof_of_P2822_prepare_partial_solve_wit_5 : P2822_prepare_partial_solve_wit_5.
Axiom proof_of_P2822_prepare_partial_solve_wit_6 : P2822_prepare_partial_solve_wit_6.
Axiom proof_of_P2822_prepare_partial_solve_wit_7 : P2822_prepare_partial_solve_wit_7.
Axiom proof_of_P2822_prepare_partial_solve_wit_8 : P2822_prepare_partial_solve_wit_8.
Axiom proof_of_P2822_prepare_partial_solve_wit_9 : P2822_prepare_partial_solve_wit_9.
Axiom proof_of_P2822_prepare_partial_solve_wit_10 : P2822_prepare_partial_solve_wit_10.
Axiom proof_of_P2822_prepare_partial_solve_wit_11 : P2822_prepare_partial_solve_wit_11.
Axiom proof_of_P2822_prepare_partial_solve_wit_12 : P2822_prepare_partial_solve_wit_12.
Axiom proof_of_P2822_prepare_partial_solve_wit_13 : P2822_prepare_partial_solve_wit_13.
Axiom proof_of_P2822_prepare_partial_solve_wit_14 : P2822_prepare_partial_solve_wit_14.
Axiom proof_of_P2822_prepare_partial_solve_wit_15 : P2822_prepare_partial_solve_wit_15.
Axiom proof_of_P2822_prepare_partial_solve_wit_16 : P2822_prepare_partial_solve_wit_16.
Axiom proof_of_P2822_prepare_partial_solve_wit_17 : P2822_prepare_partial_solve_wit_17.
Axiom proof_of_P2822_prepare_partial_solve_wit_18 : P2822_prepare_partial_solve_wit_18.
Axiom proof_of_P2822_prepare_partial_solve_wit_19 : P2822_prepare_partial_solve_wit_19.
Axiom proof_of_P2822_prepare_partial_solve_wit_20 : P2822_prepare_partial_solve_wit_20.
Axiom proof_of_P2822_prepare_partial_solve_wit_21 : P2822_prepare_partial_solve_wit_21.
Axiom proof_of_P2822_prepare_partial_solve_wit_22 : P2822_prepare_partial_solve_wit_22.
Axiom proof_of_P2822_prepare_partial_solve_wit_23 : P2822_prepare_partial_solve_wit_23.
Axiom proof_of_P2822_prepare_partial_solve_wit_24 : P2822_prepare_partial_solve_wit_24.
Axiom proof_of_P2822_prepare_partial_solve_wit_25 : P2822_prepare_partial_solve_wit_25.
Axiom proof_of_P2822_prepare_partial_solve_wit_26 : P2822_prepare_partial_solve_wit_26.
Axiom proof_of_P2822_prepare_partial_solve_wit_27 : P2822_prepare_partial_solve_wit_27.
Axiom proof_of_P2822_query_safety_wit_1 : P2822_query_safety_wit_1.
Axiom proof_of_P2822_query_safety_wit_2 : P2822_query_safety_wit_2.
Axiom proof_of_P2822_query_safety_wit_3 : P2822_query_safety_wit_3.
Axiom proof_of_P2822_query_safety_wit_4 : P2822_query_safety_wit_4.
Axiom proof_of_P2822_query_return_wit_1 : P2822_query_return_wit_1.
Axiom proof_of_P2822_query_partial_solve_wit_1 : P2822_query_partial_solve_wit_1.
Axiom proof_of_P2822_safety_wit_1 : P2822_safety_wit_1.
Axiom proof_of_P2822_safety_wit_2 : P2822_safety_wit_2.
Axiom proof_of_P2822_safety_wit_3 : P2822_safety_wit_3.
Axiom proof_of_P2822_safety_wit_4 : P2822_safety_wit_4.
Axiom proof_of_P2822_return_wit_1 : P2822_return_wit_1.
Axiom proof_of_P2822_partial_solve_wit_1 : P2822_partial_solve_wit_1.
Axiom proof_of_P2822_partial_solve_wit_2 : P2822_partial_solve_wit_2.

End VC_Correct.
