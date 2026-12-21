From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2012.P1080 Require Import kings_game_c_program.
From SimpleC.EE.LLM_bench.NOIP.y2012.P1080 Require Import kings_game_c_program_spec.
Import kings_game_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2012.P1080.kings_game_lib.
Local Open Scope sac_scope.

(*----- Function sort_ministers -----*)

Definition sort_ministers_safety_wit_1 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (left: Z) (right: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (((@Zlength Z) (left0)) = n)) (PreH4 : (((@Zlength Z) (right0)) = n)) (PreH5 : (MinisterHandsBounded n left0 right0 )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  (IntArray.full left n left0 )
  **  (IntArray.full right n right0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition sort_ministers_safety_wit_2 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (left: Z) (right: Z) (l: (@list Z)) (r: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Z) (left0)) = n)) (PreH7 : (((@Zlength Z) (right0)) = n)) (PreH8 : (MinisterPermutation left0 right0 l r )) (PreH9 : (increasing ((@sublist Z) (0) (i) ((hand_products (l) (r)))) )) (PreH10 : forall (k : Z), forall (h : Z), (((((0 <= k) /\ (k < i)) /\ (i <= h)) /\ (h < n)) -> ((((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ) <= (((@Znth Z) (h) (l) (0)) * ((@Znth Z) (h) (r) (0)) )))) (PreH11 : (MinisterHandsBounded n l r )),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "pick" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full left n l )
  **  (IntArray.full right n r )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition sort_ministers_safety_wit_3 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (left: Z) (right: Z) (l: (@list Z)) (r: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Z) (left0)) = n)) (PreH7 : (((@Zlength Z) (right0)) = n)) (PreH8 : (MinisterPermutation left0 right0 l r )) (PreH9 : (increasing ((@sublist Z) (0) (i) ((hand_products (l) (r)))) )) (PreH10 : forall (k : Z), forall (h : Z), (((((0 <= k) /\ (k < i)) /\ (i <= h)) /\ (h < n)) -> ((((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ) <= (((@Znth Z) (h) (l) (0)) * ((@Znth Z) (h) (r) (0)) )))) (PreH11 : (MinisterHandsBounded n l r )),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "pick" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full left n l )
  **  (IntArray.full right n r )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_ministers_safety_wit_4 :=
(
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (left: Z) (right: Z) (l: (@list Z)) (r: (@list Z)) (i: Z) (j: Z) (pick: Z)  (PreH1 : (j < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : ((i + 1 ) <= j)) (PreH7 : (j <= n)) (PreH8 : (i <= pick)) (PreH9 : (pick < j)) (PreH10 : (((@Zlength Z) (left0)) = n)) (PreH11 : (((@Zlength Z) (right0)) = n)) (PreH12 : (MinisterPermutation left0 right0 l r )) (PreH13 : (increasing ((@sublist Z) (0) (i) ((hand_products (l) (r)))) )) (PreH14 : forall (k : Z), forall (h : Z), (((((0 <= k) /\ (k < i)) /\ (i <= h)) /\ (h < n)) -> ((((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ) <= (((@Znth Z) (h) (l) (0)) * ((@Znth Z) (h) (r) (0)) )))) (PreH15 : forall (k : Z), (((i <= k) /\ (k < j)) -> ((((@Znth Z) (pick) (l) (0)) * ((@Znth Z) (pick) (r) (0)) ) <= (((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) )))) (PreH16 : (MinisterHandsBounded n l r )),
  (IntArray.full right n r )
  **  (IntArray.full left n l )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pick" ) )) # Int  |-> pick)
|--
  “ (((Znth pick l 0) * (Znth pick r 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth pick l 0) * (Znth pick r 0) )) ”
) \/
(
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (left: Z) (right: Z) (l: (@list Z)) (r: (@list Z)) (i: Z) (j: Z) (pick: Z)  (PreH1 : (j < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : ((i + 1 ) <= j)) (PreH7 : (j <= n)) (PreH8 : (i <= pick)) (PreH9 : (pick < j)) (PreH10 : (((@Zlength Z) (left0)) = n)) (PreH11 : (((@Zlength Z) (right0)) = n)) (PreH12 : (MinisterPermutation left0 right0 l r )) (PreH13 : (increasing ((@sublist Z) (0) (i) ((hand_products (l) (r)))) )) (PreH14 : forall (k : Z), forall (h : Z), (((((0 <= k) /\ (k < i)) /\ (i <= h)) /\ (h < n)) -> ((((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ) <= (((@Znth Z) (h) (l) (0)) * ((@Znth Z) (h) (r) (0)) )))) (PreH15 : forall (k : Z), (((i <= k) /\ (k < j)) -> ((((@Znth Z) (pick) (l) (0)) * ((@Znth Z) (pick) (r) (0)) ) <= (((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) )))) (PreH16 : (MinisterHandsBounded n l r )),
  (IntArray.full right n r )
  **  (IntArray.full left n l )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pick" ) )) # Int  |-> pick)
|--
  “ (((Znth pick l 0) * (Znth pick r 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth pick l 0) * (Znth pick r 0) )) ”
).

Definition sort_ministers_safety_wit_4_split_goal_1 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (left: Z) (right: Z) (l: (@list Z)) (r: (@list Z)) (i: Z) (j: Z) (pick: Z)  (PreH1 : (j < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : ((i + 1 ) <= j)) (PreH7 : (j <= n)) (PreH8 : (i <= pick)) (PreH9 : (pick < j)) (PreH10 : (((@Zlength Z) (left0)) = n)) (PreH11 : (((@Zlength Z) (right0)) = n)) (PreH12 : (MinisterPermutation left0 right0 l r )) (PreH13 : (increasing ((@sublist Z) (0) (i) ((hand_products (l) (r)))) )) (PreH14 : forall (k : Z), forall (h : Z), (((((0 <= k) /\ (k < i)) /\ (i <= h)) /\ (h < n)) -> ((((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ) <= (((@Znth Z) (h) (l) (0)) * ((@Znth Z) (h) (r) (0)) )))) (PreH15 : forall (k : Z), (((i <= k) /\ (k < j)) -> ((((@Znth Z) (pick) (l) (0)) * ((@Znth Z) (pick) (r) (0)) ) <= (((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) )))) (PreH16 : (MinisterHandsBounded n l r )),
  (IntArray.full right n r )
  **  (IntArray.full left n l )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pick" ) )) # Int  |-> pick)
|--
  “ (((Znth pick l 0) * (Znth pick r 0) ) <= INT_MAX) ”
.

Definition sort_ministers_safety_wit_4_split_goal_2 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (left: Z) (right: Z) (l: (@list Z)) (r: (@list Z)) (i: Z) (j: Z) (pick: Z)  (PreH1 : (j < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : ((i + 1 ) <= j)) (PreH7 : (j <= n)) (PreH8 : (i <= pick)) (PreH9 : (pick < j)) (PreH10 : (((@Zlength Z) (left0)) = n)) (PreH11 : (((@Zlength Z) (right0)) = n)) (PreH12 : (MinisterPermutation left0 right0 l r )) (PreH13 : (increasing ((@sublist Z) (0) (i) ((hand_products (l) (r)))) )) (PreH14 : forall (k : Z), forall (h : Z), (((((0 <= k) /\ (k < i)) /\ (i <= h)) /\ (h < n)) -> ((((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ) <= (((@Znth Z) (h) (l) (0)) * ((@Znth Z) (h) (r) (0)) )))) (PreH15 : forall (k : Z), (((i <= k) /\ (k < j)) -> ((((@Znth Z) (pick) (l) (0)) * ((@Znth Z) (pick) (r) (0)) ) <= (((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) )))) (PreH16 : (MinisterHandsBounded n l r )),
  (IntArray.full right n r )
  **  (IntArray.full left n l )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pick" ) )) # Int  |-> pick)
|--
  “ ((INT_MIN) <= ((Znth pick l 0) * (Znth pick r 0) )) ”
.

Definition sort_ministers_safety_wit_5 :=
(
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (left: Z) (right: Z) (l: (@list Z)) (r: (@list Z)) (i: Z) (j: Z) (pick: Z)  (PreH1 : (j < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : ((i + 1 ) <= j)) (PreH7 : (j <= n)) (PreH8 : (i <= pick)) (PreH9 : (pick < j)) (PreH10 : (((@Zlength Z) (left0)) = n)) (PreH11 : (((@Zlength Z) (right0)) = n)) (PreH12 : (MinisterPermutation left0 right0 l r )) (PreH13 : (increasing ((@sublist Z) (0) (i) ((hand_products (l) (r)))) )) (PreH14 : forall (k : Z), forall (h : Z), (((((0 <= k) /\ (k < i)) /\ (i <= h)) /\ (h < n)) -> ((((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ) <= (((@Znth Z) (h) (l) (0)) * ((@Znth Z) (h) (r) (0)) )))) (PreH15 : forall (k : Z), (((i <= k) /\ (k < j)) -> ((((@Znth Z) (pick) (l) (0)) * ((@Znth Z) (pick) (r) (0)) ) <= (((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) )))) (PreH16 : (MinisterHandsBounded n l r )),
  (IntArray.full right n r )
  **  (IntArray.full left n l )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pick" ) )) # Int  |-> pick)
|--
  “ (((Znth j l 0) * (Znth j r 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth j l 0) * (Znth j r 0) )) ”
) \/
(
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (left: Z) (right: Z) (l: (@list Z)) (r: (@list Z)) (i: Z) (j: Z) (pick: Z)  (PreH1 : (j < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : ((i + 1 ) <= j)) (PreH7 : (j <= n)) (PreH8 : (i <= pick)) (PreH9 : (pick < j)) (PreH10 : (((@Zlength Z) (left0)) = n)) (PreH11 : (((@Zlength Z) (right0)) = n)) (PreH12 : (MinisterPermutation left0 right0 l r )) (PreH13 : (increasing ((@sublist Z) (0) (i) ((hand_products (l) (r)))) )) (PreH14 : forall (k : Z), forall (h : Z), (((((0 <= k) /\ (k < i)) /\ (i <= h)) /\ (h < n)) -> ((((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ) <= (((@Znth Z) (h) (l) (0)) * ((@Znth Z) (h) (r) (0)) )))) (PreH15 : forall (k : Z), (((i <= k) /\ (k < j)) -> ((((@Znth Z) (pick) (l) (0)) * ((@Znth Z) (pick) (r) (0)) ) <= (((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) )))) (PreH16 : (MinisterHandsBounded n l r )),
  (IntArray.full right n r )
  **  (IntArray.full left n l )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pick" ) )) # Int  |-> pick)
|--
  “ (((Znth j l 0) * (Znth j r 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth j l 0) * (Znth j r 0) )) ”
).

Definition sort_ministers_safety_wit_5_split_goal_1 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (left: Z) (right: Z) (l: (@list Z)) (r: (@list Z)) (i: Z) (j: Z) (pick: Z)  (PreH1 : (j < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : ((i + 1 ) <= j)) (PreH7 : (j <= n)) (PreH8 : (i <= pick)) (PreH9 : (pick < j)) (PreH10 : (((@Zlength Z) (left0)) = n)) (PreH11 : (((@Zlength Z) (right0)) = n)) (PreH12 : (MinisterPermutation left0 right0 l r )) (PreH13 : (increasing ((@sublist Z) (0) (i) ((hand_products (l) (r)))) )) (PreH14 : forall (k : Z), forall (h : Z), (((((0 <= k) /\ (k < i)) /\ (i <= h)) /\ (h < n)) -> ((((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ) <= (((@Znth Z) (h) (l) (0)) * ((@Znth Z) (h) (r) (0)) )))) (PreH15 : forall (k : Z), (((i <= k) /\ (k < j)) -> ((((@Znth Z) (pick) (l) (0)) * ((@Znth Z) (pick) (r) (0)) ) <= (((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) )))) (PreH16 : (MinisterHandsBounded n l r )),
  (IntArray.full right n r )
  **  (IntArray.full left n l )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pick" ) )) # Int  |-> pick)
|--
  “ (((Znth j l 0) * (Znth j r 0) ) <= INT_MAX) ”
.

Definition sort_ministers_safety_wit_5_split_goal_2 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (left: Z) (right: Z) (l: (@list Z)) (r: (@list Z)) (i: Z) (j: Z) (pick: Z)  (PreH1 : (j < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : ((i + 1 ) <= j)) (PreH7 : (j <= n)) (PreH8 : (i <= pick)) (PreH9 : (pick < j)) (PreH10 : (((@Zlength Z) (left0)) = n)) (PreH11 : (((@Zlength Z) (right0)) = n)) (PreH12 : (MinisterPermutation left0 right0 l r )) (PreH13 : (increasing ((@sublist Z) (0) (i) ((hand_products (l) (r)))) )) (PreH14 : forall (k : Z), forall (h : Z), (((((0 <= k) /\ (k < i)) /\ (i <= h)) /\ (h < n)) -> ((((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ) <= (((@Znth Z) (h) (l) (0)) * ((@Znth Z) (h) (r) (0)) )))) (PreH15 : forall (k : Z), (((i <= k) /\ (k < j)) -> ((((@Znth Z) (pick) (l) (0)) * ((@Znth Z) (pick) (r) (0)) ) <= (((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) )))) (PreH16 : (MinisterHandsBounded n l r )),
  (IntArray.full right n r )
  **  (IntArray.full left n l )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pick" ) )) # Int  |-> pick)
|--
  “ ((INT_MIN) <= ((Znth j l 0) * (Znth j r 0) )) ”
.

Definition sort_ministers_safety_wit_6 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (left: Z) (right: Z) (l: (@list Z)) (r: (@list Z)) (i: Z) (j: Z) (pick: Z)  (PreH1 : (((Znth j l 0) * (Znth j r 0) ) < ((Znth pick l 0) * (Znth pick r 0) ))) (PreH2 : (j < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : ((i + 1 ) <= j)) (PreH8 : (j <= n)) (PreH9 : (i <= pick)) (PreH10 : (pick < j)) (PreH11 : (((@Zlength Z) (left0)) = n)) (PreH12 : (((@Zlength Z) (right0)) = n)) (PreH13 : (MinisterPermutation left0 right0 l r )) (PreH14 : (increasing ((@sublist Z) (0) (i) ((hand_products (l) (r)))) )) (PreH15 : forall (k : Z), forall (h : Z), (((((0 <= k) /\ (k < i)) /\ (i <= h)) /\ (h < n)) -> ((((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ) <= (((@Znth Z) (h) (l) (0)) * ((@Znth Z) (h) (r) (0)) )))) (PreH16 : forall (k : Z), (((i <= k) /\ (k < j)) -> ((((@Znth Z) (pick) (l) (0)) * ((@Znth Z) (pick) (r) (0)) ) <= (((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) )))) (PreH17 : (MinisterHandsBounded n l r )),
  (IntArray.full right n r )
  **  (IntArray.full left n l )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pick" ) )) # Int  |-> j)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition sort_ministers_safety_wit_7 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (left: Z) (right: Z) (l: (@list Z)) (r: (@list Z)) (i: Z) (j: Z) (pick: Z)  (PreH1 : (((Znth j l 0) * (Znth j r 0) ) < ((Znth pick l 0) * (Znth pick r 0) ))) (PreH2 : (j < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : ((i + 1 ) <= j)) (PreH8 : (j <= n)) (PreH9 : (i <= pick)) (PreH10 : (pick < j)) (PreH11 : (((@Zlength Z) (left0)) = n)) (PreH12 : (((@Zlength Z) (right0)) = n)) (PreH13 : (MinisterPermutation left0 right0 l r )) (PreH14 : (increasing ((@sublist Z) (0) (i) ((hand_products (l) (r)))) )) (PreH15 : forall (k : Z), forall (h : Z), (((((0 <= k) /\ (k < i)) /\ (i <= h)) /\ (h < n)) -> ((((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ) <= (((@Znth Z) (h) (l) (0)) * ((@Znth Z) (h) (r) (0)) )))) (PreH16 : forall (k : Z), (((i <= k) /\ (k < j)) -> ((((@Znth Z) (pick) (l) (0)) * ((@Znth Z) (pick) (r) (0)) ) <= (((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) )))) (PreH17 : (MinisterHandsBounded n l r )),
  (IntArray.full right n r )
  **  (IntArray.full left n l )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pick" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_ministers_safety_wit_8 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (left: Z) (right: Z) (l: (@list Z)) (r: (@list Z)) (i: Z) (j: Z) (pick: Z)  (PreH1 : (((Znth j l 0) * (Znth j r 0) ) >= ((Znth pick l 0) * (Znth pick r 0) ))) (PreH2 : (j < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : ((i + 1 ) <= j)) (PreH8 : (j <= n)) (PreH9 : (i <= pick)) (PreH10 : (pick < j)) (PreH11 : (((@Zlength Z) (left0)) = n)) (PreH12 : (((@Zlength Z) (right0)) = n)) (PreH13 : (MinisterPermutation left0 right0 l r )) (PreH14 : (increasing ((@sublist Z) (0) (i) ((hand_products (l) (r)))) )) (PreH15 : forall (k : Z), forall (h : Z), (((((0 <= k) /\ (k < i)) /\ (i <= h)) /\ (h < n)) -> ((((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ) <= (((@Znth Z) (h) (l) (0)) * ((@Znth Z) (h) (r) (0)) )))) (PreH16 : forall (k : Z), (((i <= k) /\ (k < j)) -> ((((@Znth Z) (pick) (l) (0)) * ((@Znth Z) (pick) (r) (0)) ) <= (((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) )))) (PreH17 : (MinisterHandsBounded n l r )),
  (IntArray.full right n r )
  **  (IntArray.full left n l )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pick" ) )) # Int  |-> pick)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition sort_ministers_safety_wit_9 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (left: Z) (right: Z) (l: (@list Z)) (r: (@list Z)) (i: Z) (j: Z) (pick: Z)  (PreH1 : (((Znth j l 0) * (Znth j r 0) ) >= ((Znth pick l 0) * (Znth pick r 0) ))) (PreH2 : (j < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : ((i + 1 ) <= j)) (PreH8 : (j <= n)) (PreH9 : (i <= pick)) (PreH10 : (pick < j)) (PreH11 : (((@Zlength Z) (left0)) = n)) (PreH12 : (((@Zlength Z) (right0)) = n)) (PreH13 : (MinisterPermutation left0 right0 l r )) (PreH14 : (increasing ((@sublist Z) (0) (i) ((hand_products (l) (r)))) )) (PreH15 : forall (k : Z), forall (h : Z), (((((0 <= k) /\ (k < i)) /\ (i <= h)) /\ (h < n)) -> ((((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ) <= (((@Znth Z) (h) (l) (0)) * ((@Znth Z) (h) (r) (0)) )))) (PreH16 : forall (k : Z), (((i <= k) /\ (k < j)) -> ((((@Znth Z) (pick) (l) (0)) * ((@Znth Z) (pick) (r) (0)) ) <= (((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) )))) (PreH17 : (MinisterHandsBounded n l r )),
  (IntArray.full right n r )
  **  (IntArray.full left n l )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pick" ) )) # Int  |-> pick)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_ministers_safety_wit_10 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (left: Z) (right: Z) (l: (@list Z)) (r: (@list Z)) (i: Z) (j: Z) (pick: Z)  (PreH1 : (j >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : ((i + 1 ) <= j)) (PreH7 : (j <= n)) (PreH8 : (i <= pick)) (PreH9 : (pick < j)) (PreH10 : (((@Zlength Z) (left0)) = n)) (PreH11 : (((@Zlength Z) (right0)) = n)) (PreH12 : (MinisterPermutation left0 right0 l r )) (PreH13 : (increasing ((@sublist Z) (0) (i) ((hand_products (l) (r)))) )) (PreH14 : forall (k : Z), forall (h : Z), (((((0 <= k) /\ (k < i)) /\ (i <= h)) /\ (h < n)) -> ((((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ) <= (((@Znth Z) (h) (l) (0)) * ((@Znth Z) (h) (r) (0)) )))) (PreH15 : forall (k : Z), (((i <= k) /\ (k < j)) -> ((((@Znth Z) (pick) (l) (0)) * ((@Znth Z) (pick) (r) (0)) ) <= (((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) )))) (PreH16 : (MinisterHandsBounded n l r )),
  (IntArray.full right n ((@replace_Znth Z) (pick) ((Znth i r 0)) (((@replace_Znth Z) (i) ((Znth pick r 0)) (r)))) )
  **  (IntArray.full left n ((@replace_Znth Z) (pick) ((Znth i l 0)) (((@replace_Znth Z) (i) ((Znth pick l 0)) (l)))) )
  **  ((( &( "b" ) )) # Int  |-> (Znth i r 0))
  **  ((( &( "a" ) )) # Int  |-> (Znth i l 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pick" ) )) # Int  |-> pick)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition sort_ministers_safety_wit_11 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (left: Z) (right: Z) (l: (@list Z)) (r: (@list Z)) (i: Z) (j: Z) (pick: Z)  (PreH1 : (j >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : ((i + 1 ) <= j)) (PreH7 : (j <= n)) (PreH8 : (i <= pick)) (PreH9 : (pick < j)) (PreH10 : (((@Zlength Z) (left0)) = n)) (PreH11 : (((@Zlength Z) (right0)) = n)) (PreH12 : (MinisterPermutation left0 right0 l r )) (PreH13 : (increasing ((@sublist Z) (0) (i) ((hand_products (l) (r)))) )) (PreH14 : forall (k : Z), forall (h : Z), (((((0 <= k) /\ (k < i)) /\ (i <= h)) /\ (h < n)) -> ((((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ) <= (((@Znth Z) (h) (l) (0)) * ((@Znth Z) (h) (r) (0)) )))) (PreH15 : forall (k : Z), (((i <= k) /\ (k < j)) -> ((((@Znth Z) (pick) (l) (0)) * ((@Znth Z) (pick) (r) (0)) ) <= (((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) )))) (PreH16 : (MinisterHandsBounded n l r )),
  (IntArray.full right n ((@replace_Znth Z) (pick) ((Znth i r 0)) (((@replace_Znth Z) (i) ((Znth pick r 0)) (r)))) )
  **  (IntArray.full left n ((@replace_Znth Z) (pick) ((Znth i l 0)) (((@replace_Znth Z) (i) ((Znth pick l 0)) (l)))) )
  **  ((( &( "b" ) )) # Int  |-> (Znth i r 0))
  **  ((( &( "a" ) )) # Int  |-> (Znth i l 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pick" ) )) # Int  |-> pick)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_ministers_entail_wit_1 :=
(
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (left: Z) (right: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (((@Zlength Z) (left0)) = n)) (PreH4 : (((@Zlength Z) (right0)) = n)) (PreH5 : (MinisterHandsBounded n left0 right0 )),
  (IntArray.full left n left0 )
  **  (IntArray.full right n right0 )
|--
  EX (l: (@list Z))  (r: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (((@Zlength Z) (left0)) = n) ”
  &&  “ (((@Zlength Z) (right0)) = n) ”
  &&  “ (MinisterPermutation left0 right0 l r ) ”
  &&  “ (increasing ((@sublist Z) (0) (0) ((hand_products (l) (r)))) ) ”
  &&  “ forall (k : Z), forall (h : Z), (((((0 <= k) /\ (k < 0)) /\ (0 <= h)) /\ (h < n)) -> ((((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ) <= (((@Znth Z) (h) (l) (0)) * ((@Znth Z) (h) (r) (0)) ))) ”
  &&  “ (MinisterHandsBounded n l r ) ”
  &&  (IntArray.full left n l )
  **  (IntArray.full right n r )
) \/
(
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (((@Zlength Z) (left0)) = n)) (PreH4 : (((@Zlength Z) (right0)) = n)) (PreH5 : (MinisterHandsBounded n left0 right0 )),
  TT && emp 
|--
  “ forall (k : Z), forall (h : Z), (((((0 <= k) /\ (k < 0)) /\ (0 <= h)) /\ (h < n)) -> ((((@Znth Z) (k) (left0) (0)) * ((@Znth Z) (k) (right0) (0)) ) <= (((@Znth Z) (h) (left0) (0)) * ((@Znth Z) (h) (right0) (0)) ))) ”
  &&  “ (increasing ((@sublist Z) (0) (0) ((hand_products (left0) (right0)))) ) ”
  &&  “ (MinisterPermutation left0 right0 left0 right0 ) ”
  &&  emp
).

Definition sort_ministers_entail_wit_1_split_goal_1 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (((@Zlength Z) (left0)) = n)) (PreH4 : (((@Zlength Z) (right0)) = n)) (PreH5 : (MinisterHandsBounded n left0 right0 )),
  forall (k : Z), forall (h : Z), (((((0 <= k) /\ (k < 0)) /\ (0 <= h)) /\ (h < n)) -> ((((@Znth Z) (k) (left0) (0)) * ((@Znth Z) (k) (right0) (0)) ) <= (((@Znth Z) (h) (left0) (0)) * ((@Znth Z) (h) (right0) (0)) )))
.

Definition sort_ministers_entail_wit_1_split_goal_2 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (((@Zlength Z) (left0)) = n)) (PreH4 : (((@Zlength Z) (right0)) = n)) (PreH5 : (MinisterHandsBounded n left0 right0 )),
  (increasing ((@sublist Z) (0) (0) ((hand_products (left0) (right0)))) )
.

Definition sort_ministers_entail_wit_1_split_goal_3 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (((@Zlength Z) (left0)) = n)) (PreH4 : (((@Zlength Z) (right0)) = n)) (PreH5 : (MinisterHandsBounded n left0 right0 )),
  (MinisterPermutation left0 right0 left0 right0 )
.

Definition sort_ministers_entail_wit_2 :=
(
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (left: Z) (right: Z) (l: (@list Z)) (r: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Z) (left0)) = n)) (PreH7 : (((@Zlength Z) (right0)) = n)) (PreH8 : (MinisterPermutation left0 right0 l r )) (PreH9 : (increasing ((@sublist Z) (0) (i) ((hand_products (l) (r)))) )) (PreH10 : forall (k : Z), forall (h : Z), (((((0 <= k) /\ (k < i)) /\ (i <= h)) /\ (h < n)) -> ((((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ) <= (((@Znth Z) (h) (l) (0)) * ((@Znth Z) (h) (r) (0)) )))) (PreH11 : (MinisterHandsBounded n l r )),
  (IntArray.full left n l )
  **  (IntArray.full right n r )
|--
  EX (l_2: (@list Z))  (r_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (i <= i) ”
  &&  “ (i < (i + 1 )) ”
  &&  “ (((@Zlength Z) (left0)) = n) ”
  &&  “ (((@Zlength Z) (right0)) = n) ”
  &&  “ (MinisterPermutation left0 right0 l_2 r_2 ) ”
  &&  “ (increasing ((@sublist Z) (0) (i) ((hand_products (l_2) (r_2)))) ) ”
  &&  “ forall (k : Z), forall (h : Z), (((((0 <= k) /\ (k < i)) /\ (i <= h)) /\ (h < n)) -> ((((@Znth Z) (k) (l_2) (0)) * ((@Znth Z) (k) (r_2) (0)) ) <= (((@Znth Z) (h) (l_2) (0)) * ((@Znth Z) (h) (r_2) (0)) ))) ”
  &&  “ forall (k : Z), (((i <= k) /\ (k < (i + 1 ))) -> ((((@Znth Z) (i) (l_2) (0)) * ((@Znth Z) (i) (r_2) (0)) ) <= (((@Znth Z) (k) (l_2) (0)) * ((@Znth Z) (k) (r_2) (0)) ))) ”
  &&  “ (MinisterHandsBounded n l_2 r_2 ) ”
  &&  (IntArray.full left n l_2 )
  **  (IntArray.full right n r_2 )
) \/
(
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (l: (@list Z)) (r: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Z) (left0)) = n)) (PreH7 : (((@Zlength Z) (right0)) = n)) (PreH8 : (MinisterPermutation left0 right0 l r )) (PreH9 : (increasing ((@sublist Z) (0) (i) ((hand_products (l) (r)))) )) (PreH10 : forall (k : Z), forall (h : Z), (((((0 <= k) /\ (k < i)) /\ (i <= h)) /\ (h < n)) -> ((((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ) <= (((@Znth Z) (h) (l) (0)) * ((@Znth Z) (h) (r) (0)) )))) (PreH11 : (MinisterHandsBounded n l r )),
  TT && emp 
|--
  “ forall (k : Z), (((i <= k) /\ (k < (i + 1 ))) -> ((((@Znth Z) (i) (l) (0)) * ((@Znth Z) (i) (r) (0)) ) <= (((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ))) ”
  &&  emp
).

Definition sort_ministers_entail_wit_2_split_goal_1 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (l: (@list Z)) (r: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Z) (left0)) = n)) (PreH7 : (((@Zlength Z) (right0)) = n)) (PreH8 : (MinisterPermutation left0 right0 l r )) (PreH9 : (increasing ((@sublist Z) (0) (i) ((hand_products (l) (r)))) )) (PreH10 : forall (k : Z), forall (h : Z), (((((0 <= k) /\ (k < i)) /\ (i <= h)) /\ (h < n)) -> ((((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ) <= (((@Znth Z) (h) (l) (0)) * ((@Znth Z) (h) (r) (0)) )))) (PreH11 : (MinisterHandsBounded n l r )),
  forall (k : Z), (((i <= k) /\ (k < (i + 1 ))) -> ((((@Znth Z) (i) (l) (0)) * ((@Znth Z) (i) (r) (0)) ) <= (((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) )))
.

Definition sort_ministers_entail_wit_3_1 :=
(
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (left: Z) (right: Z) (l: (@list Z)) (r: (@list Z)) (i: Z) (j: Z) (pick: Z)  (PreH1 : (((Znth j l 0) * (Znth j r 0) ) < ((Znth pick l 0) * (Znth pick r 0) ))) (PreH2 : (j < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : ((i + 1 ) <= j)) (PreH8 : (j <= n)) (PreH9 : (i <= pick)) (PreH10 : (pick < j)) (PreH11 : (((@Zlength Z) (left0)) = n)) (PreH12 : (((@Zlength Z) (right0)) = n)) (PreH13 : (MinisterPermutation left0 right0 l r )) (PreH14 : (increasing ((@sublist Z) (0) (i) ((hand_products (l) (r)))) )) (PreH15 : forall (k : Z), forall (h : Z), (((((0 <= k) /\ (k < i)) /\ (i <= h)) /\ (h < n)) -> ((((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ) <= (((@Znth Z) (h) (l) (0)) * ((@Znth Z) (h) (r) (0)) )))) (PreH16 : forall (k : Z), (((i <= k) /\ (k < j)) -> ((((@Znth Z) (pick) (l) (0)) * ((@Znth Z) (pick) (r) (0)) ) <= (((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) )))) (PreH17 : (MinisterHandsBounded n l r )),
  (IntArray.full right n r )
  **  (IntArray.full left n l )
|--
  EX (l_2: (@list Z))  (r_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ (i <= j) ”
  &&  “ (j < (j + 1 )) ”
  &&  “ (((@Zlength Z) (left0)) = n) ”
  &&  “ (((@Zlength Z) (right0)) = n) ”
  &&  “ (MinisterPermutation left0 right0 l_2 r_2 ) ”
  &&  “ (increasing ((@sublist Z) (0) (i) ((hand_products (l_2) (r_2)))) ) ”
  &&  “ forall (k : Z), forall (h : Z), (((((0 <= k) /\ (k < i)) /\ (i <= h)) /\ (h < n)) -> ((((@Znth Z) (k) (l_2) (0)) * ((@Znth Z) (k) (r_2) (0)) ) <= (((@Znth Z) (h) (l_2) (0)) * ((@Znth Z) (h) (r_2) (0)) ))) ”
  &&  “ forall (k : Z), (((i <= k) /\ (k < (j + 1 ))) -> ((((@Znth Z) (j) (l_2) (0)) * ((@Znth Z) (j) (r_2) (0)) ) <= (((@Znth Z) (k) (l_2) (0)) * ((@Znth Z) (k) (r_2) (0)) ))) ”
  &&  “ (MinisterHandsBounded n l_2 r_2 ) ”
  &&  (IntArray.full left n l_2 )
  **  (IntArray.full right n r_2 )
) \/
(
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (l: (@list Z)) (r: (@list Z)) (i: Z) (j: Z) (pick: Z)  (PreH1 : (((Znth j l 0) * (Znth j r 0) ) < ((Znth pick l 0) * (Znth pick r 0) ))) (PreH2 : (j < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : ((i + 1 ) <= j)) (PreH8 : (j <= n)) (PreH9 : (i <= pick)) (PreH10 : (pick < j)) (PreH11 : (((@Zlength Z) (left0)) = n)) (PreH12 : (((@Zlength Z) (right0)) = n)) (PreH13 : (MinisterPermutation left0 right0 l r )) (PreH14 : (increasing ((@sublist Z) (0) (i) ((hand_products (l) (r)))) )) (PreH15 : forall (k : Z), forall (h : Z), (((((0 <= k) /\ (k < i)) /\ (i <= h)) /\ (h < n)) -> ((((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ) <= (((@Znth Z) (h) (l) (0)) * ((@Znth Z) (h) (r) (0)) )))) (PreH16 : forall (k : Z), (((i <= k) /\ (k < j)) -> ((((@Znth Z) (pick) (l) (0)) * ((@Znth Z) (pick) (r) (0)) ) <= (((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) )))) (PreH17 : (MinisterHandsBounded n l r )),
  TT && emp 
|--
  “ forall (k : Z), (((i <= k) /\ (k < (j + 1 ))) -> ((((@Znth Z) (j) (l) (0)) * ((@Znth Z) (j) (r) (0)) ) <= (((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ))) ”
  &&  emp
).

Definition sort_ministers_entail_wit_3_1_split_goal_1 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (l: (@list Z)) (r: (@list Z)) (i: Z) (j: Z) (pick: Z)  (PreH1 : (((Znth j l 0) * (Znth j r 0) ) < ((Znth pick l 0) * (Znth pick r 0) ))) (PreH2 : (j < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : ((i + 1 ) <= j)) (PreH8 : (j <= n)) (PreH9 : (i <= pick)) (PreH10 : (pick < j)) (PreH11 : (((@Zlength Z) (left0)) = n)) (PreH12 : (((@Zlength Z) (right0)) = n)) (PreH13 : (MinisterPermutation left0 right0 l r )) (PreH14 : (increasing ((@sublist Z) (0) (i) ((hand_products (l) (r)))) )) (PreH15 : forall (k : Z), forall (h : Z), (((((0 <= k) /\ (k < i)) /\ (i <= h)) /\ (h < n)) -> ((((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ) <= (((@Znth Z) (h) (l) (0)) * ((@Znth Z) (h) (r) (0)) )))) (PreH16 : forall (k : Z), (((i <= k) /\ (k < j)) -> ((((@Znth Z) (pick) (l) (0)) * ((@Znth Z) (pick) (r) (0)) ) <= (((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) )))) (PreH17 : (MinisterHandsBounded n l r )),
  forall (k : Z), (((i <= k) /\ (k < (j + 1 ))) -> ((((@Znth Z) (j) (l) (0)) * ((@Znth Z) (j) (r) (0)) ) <= (((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) )))
.

Definition sort_ministers_entail_wit_3_2 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (left: Z) (right: Z) (l: (@list Z)) (r: (@list Z)) (i: Z) (j: Z) (pick: Z)  (PreH1 : (((Znth j l 0) * (Znth j r 0) ) >= ((Znth pick l 0) * (Znth pick r 0) ))) (PreH2 : (j < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : ((i + 1 ) <= j)) (PreH8 : (j <= n)) (PreH9 : (i <= pick)) (PreH10 : (pick < j)) (PreH11 : (((@Zlength Z) (left0)) = n)) (PreH12 : (((@Zlength Z) (right0)) = n)) (PreH13 : (MinisterPermutation left0 right0 l r )) (PreH14 : (increasing ((@sublist Z) (0) (i) ((hand_products (l) (r)))) )) (PreH15 : forall (k : Z), forall (h : Z), (((((0 <= k) /\ (k < i)) /\ (i <= h)) /\ (h < n)) -> ((((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ) <= (((@Znth Z) (h) (l) (0)) * ((@Znth Z) (h) (r) (0)) )))) (PreH16 : forall (k : Z), (((i <= k) /\ (k < j)) -> ((((@Znth Z) (pick) (l) (0)) * ((@Znth Z) (pick) (r) (0)) ) <= (((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) )))) (PreH17 : (MinisterHandsBounded n l r )),
  (IntArray.full right n r )
  **  (IntArray.full left n l )
|--
  EX (l_2: (@list Z))  (r_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ (i <= pick) ”
  &&  “ (pick < (j + 1 )) ”
  &&  “ (((@Zlength Z) (left0)) = n) ”
  &&  “ (((@Zlength Z) (right0)) = n) ”
  &&  “ (MinisterPermutation left0 right0 l_2 r_2 ) ”
  &&  “ (increasing ((@sublist Z) (0) (i) ((hand_products (l_2) (r_2)))) ) ”
  &&  “ forall (k : Z), forall (h : Z), (((((0 <= k) /\ (k < i)) /\ (i <= h)) /\ (h < n)) -> ((((@Znth Z) (k) (l_2) (0)) * ((@Znth Z) (k) (r_2) (0)) ) <= (((@Znth Z) (h) (l_2) (0)) * ((@Znth Z) (h) (r_2) (0)) ))) ”
  &&  “ forall (k : Z), (((i <= k) /\ (k < (j + 1 ))) -> ((((@Znth Z) (pick) (l_2) (0)) * ((@Znth Z) (pick) (r_2) (0)) ) <= (((@Znth Z) (k) (l_2) (0)) * ((@Znth Z) (k) (r_2) (0)) ))) ”
  &&  “ (MinisterHandsBounded n l_2 r_2 ) ”
  &&  (IntArray.full left n l_2 )
  **  (IntArray.full right n r_2 )
.

Definition sort_ministers_entail_wit_4 :=
(
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (left: Z) (right: Z) (l: (@list Z)) (r: (@list Z)) (i: Z) (j: Z) (pick: Z)  (PreH1 : (j >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : ((i + 1 ) <= j)) (PreH7 : (j <= n)) (PreH8 : (i <= pick)) (PreH9 : (pick < j)) (PreH10 : (((@Zlength Z) (left0)) = n)) (PreH11 : (((@Zlength Z) (right0)) = n)) (PreH12 : (MinisterPermutation left0 right0 l r )) (PreH13 : (increasing ((@sublist Z) (0) (i) ((hand_products (l) (r)))) )) (PreH14 : forall (k : Z), forall (h : Z), (((((0 <= k) /\ (k < i)) /\ (i <= h)) /\ (h < n)) -> ((((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ) <= (((@Znth Z) (h) (l) (0)) * ((@Znth Z) (h) (r) (0)) )))) (PreH15 : forall (k : Z), (((i <= k) /\ (k < j)) -> ((((@Znth Z) (pick) (l) (0)) * ((@Znth Z) (pick) (r) (0)) ) <= (((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) )))) (PreH16 : (MinisterHandsBounded n l r )),
  (IntArray.full right n ((@replace_Znth Z) (pick) ((Znth i r 0)) (((@replace_Znth Z) (i) ((Znth pick r 0)) (r)))) )
  **  (IntArray.full left n ((@replace_Znth Z) (pick) ((Znth i l 0)) (((@replace_Znth Z) (i) ((Znth pick l 0)) (l)))) )
|--
  EX (l_2: (@list Z))  (r_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (left0)) = n) ”
  &&  “ (((@Zlength Z) (right0)) = n) ”
  &&  “ (MinisterPermutation left0 right0 l_2 r_2 ) ”
  &&  “ (increasing ((@sublist Z) (0) ((i + 1 )) ((hand_products (l_2) (r_2)))) ) ”
  &&  “ forall (k : Z), forall (h : Z), (((((0 <= k) /\ (k < (i + 1 ))) /\ ((i + 1 ) <= h)) /\ (h < n)) -> ((((@Znth Z) (k) (l_2) (0)) * ((@Znth Z) (k) (r_2) (0)) ) <= (((@Znth Z) (h) (l_2) (0)) * ((@Znth Z) (h) (r_2) (0)) ))) ”
  &&  “ (MinisterHandsBounded n l_2 r_2 ) ”
  &&  (IntArray.full left n l_2 )
  **  (IntArray.full right n r_2 )
) \/
(
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (l: (@list Z)) (r: (@list Z)) (i: Z) (j: Z) (pick: Z)  (PreH1 : (j >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : ((i + 1 ) <= j)) (PreH7 : (j <= n)) (PreH8 : (i <= pick)) (PreH9 : (pick < j)) (PreH10 : (((@Zlength Z) (left0)) = n)) (PreH11 : (((@Zlength Z) (right0)) = n)) (PreH12 : (MinisterPermutation left0 right0 l r )) (PreH13 : (increasing ((@sublist Z) (0) (i) ((hand_products (l) (r)))) )) (PreH14 : forall (k : Z), forall (h : Z), (((((0 <= k) /\ (k < i)) /\ (i <= h)) /\ (h < n)) -> ((((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ) <= (((@Znth Z) (h) (l) (0)) * ((@Znth Z) (h) (r) (0)) )))) (PreH15 : forall (k : Z), (((i <= k) /\ (k < j)) -> ((((@Znth Z) (pick) (l) (0)) * ((@Znth Z) (pick) (r) (0)) ) <= (((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) )))) (PreH16 : (MinisterHandsBounded n l r )),
  TT && emp 
|--
  “ (MinisterHandsBounded n ((@replace_Znth Z) (pick) ((Znth i l 0)) (((@replace_Znth Z) (i) ((Znth pick l 0)) (l)))) ((@replace_Znth Z) (pick) ((Znth i r 0)) (((@replace_Znth Z) (i) ((Znth pick r 0)) (r)))) ) ”
  &&  “ forall (k : Z), forall (h : Z), (((((0 <= k) /\ (k < (i + 1 ))) /\ ((i + 1 ) <= h)) /\ (h < n)) -> ((((@Znth Z) (k) (((@replace_Znth Z) (pick) ((Znth i l 0)) (((@replace_Znth Z) (i) ((Znth pick l 0)) (l))))) (0)) * ((@Znth Z) (k) (((@replace_Znth Z) (pick) ((Znth i r 0)) (((@replace_Znth Z) (i) ((Znth pick r 0)) (r))))) (0)) ) <= (((@Znth Z) (h) (((@replace_Znth Z) (pick) ((Znth i l 0)) (((@replace_Znth Z) (i) ((Znth pick l 0)) (l))))) (0)) * ((@Znth Z) (h) (((@replace_Znth Z) (pick) ((Znth i r 0)) (((@replace_Znth Z) (i) ((Znth pick r 0)) (r))))) (0)) ))) ”
  &&  “ (increasing ((@sublist Z) (0) ((i + 1 )) ((hand_products (((@replace_Znth Z) (pick) ((Znth i l 0)) (((@replace_Znth Z) (i) ((Znth pick l 0)) (l))))) (((@replace_Znth Z) (pick) ((Znth i r 0)) (((@replace_Znth Z) (i) ((Znth pick r 0)) (r)))))))) ) ”
  &&  “ (MinisterPermutation left0 right0 ((@replace_Znth Z) (pick) ((Znth i l 0)) (((@replace_Znth Z) (i) ((Znth pick l 0)) (l)))) ((@replace_Znth Z) (pick) ((Znth i r 0)) (((@replace_Znth Z) (i) ((Znth pick r 0)) (r)))) ) ”
  &&  emp
).

Definition sort_ministers_entail_wit_4_split_goal_1 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (l: (@list Z)) (r: (@list Z)) (i: Z) (j: Z) (pick: Z)  (PreH1 : (j >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : ((i + 1 ) <= j)) (PreH7 : (j <= n)) (PreH8 : (i <= pick)) (PreH9 : (pick < j)) (PreH10 : (((@Zlength Z) (left0)) = n)) (PreH11 : (((@Zlength Z) (right0)) = n)) (PreH12 : (MinisterPermutation left0 right0 l r )) (PreH13 : (increasing ((@sublist Z) (0) (i) ((hand_products (l) (r)))) )) (PreH14 : forall (k : Z), forall (h : Z), (((((0 <= k) /\ (k < i)) /\ (i <= h)) /\ (h < n)) -> ((((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ) <= (((@Znth Z) (h) (l) (0)) * ((@Znth Z) (h) (r) (0)) )))) (PreH15 : forall (k : Z), (((i <= k) /\ (k < j)) -> ((((@Znth Z) (pick) (l) (0)) * ((@Znth Z) (pick) (r) (0)) ) <= (((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) )))) (PreH16 : (MinisterHandsBounded n l r )),
  (MinisterHandsBounded n ((@replace_Znth Z) (pick) ((Znth i l 0)) (((@replace_Znth Z) (i) ((Znth pick l 0)) (l)))) ((@replace_Znth Z) (pick) ((Znth i r 0)) (((@replace_Znth Z) (i) ((Znth pick r 0)) (r)))) )
.

Definition sort_ministers_entail_wit_4_split_goal_2 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (l: (@list Z)) (r: (@list Z)) (i: Z) (j: Z) (pick: Z)  (PreH1 : (j >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : ((i + 1 ) <= j)) (PreH7 : (j <= n)) (PreH8 : (i <= pick)) (PreH9 : (pick < j)) (PreH10 : (((@Zlength Z) (left0)) = n)) (PreH11 : (((@Zlength Z) (right0)) = n)) (PreH12 : (MinisterPermutation left0 right0 l r )) (PreH13 : (increasing ((@sublist Z) (0) (i) ((hand_products (l) (r)))) )) (PreH14 : forall (k : Z), forall (h : Z), (((((0 <= k) /\ (k < i)) /\ (i <= h)) /\ (h < n)) -> ((((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ) <= (((@Znth Z) (h) (l) (0)) * ((@Znth Z) (h) (r) (0)) )))) (PreH15 : forall (k : Z), (((i <= k) /\ (k < j)) -> ((((@Znth Z) (pick) (l) (0)) * ((@Znth Z) (pick) (r) (0)) ) <= (((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) )))) (PreH16 : (MinisterHandsBounded n l r )),
  forall (k : Z), forall (h : Z), (((((0 <= k) /\ (k < (i + 1 ))) /\ ((i + 1 ) <= h)) /\ (h < n)) -> ((((@Znth Z) (k) (((@replace_Znth Z) (pick) ((Znth i l 0)) (((@replace_Znth Z) (i) ((Znth pick l 0)) (l))))) (0)) * ((@Znth Z) (k) (((@replace_Znth Z) (pick) ((Znth i r 0)) (((@replace_Znth Z) (i) ((Znth pick r 0)) (r))))) (0)) ) <= (((@Znth Z) (h) (((@replace_Znth Z) (pick) ((Znth i l 0)) (((@replace_Znth Z) (i) ((Znth pick l 0)) (l))))) (0)) * ((@Znth Z) (h) (((@replace_Znth Z) (pick) ((Znth i r 0)) (((@replace_Znth Z) (i) ((Znth pick r 0)) (r))))) (0)) )))
.

Definition sort_ministers_entail_wit_4_split_goal_3 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (l: (@list Z)) (r: (@list Z)) (i: Z) (j: Z) (pick: Z)  (PreH1 : (j >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : ((i + 1 ) <= j)) (PreH7 : (j <= n)) (PreH8 : (i <= pick)) (PreH9 : (pick < j)) (PreH10 : (((@Zlength Z) (left0)) = n)) (PreH11 : (((@Zlength Z) (right0)) = n)) (PreH12 : (MinisterPermutation left0 right0 l r )) (PreH13 : (increasing ((@sublist Z) (0) (i) ((hand_products (l) (r)))) )) (PreH14 : forall (k : Z), forall (h : Z), (((((0 <= k) /\ (k < i)) /\ (i <= h)) /\ (h < n)) -> ((((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ) <= (((@Znth Z) (h) (l) (0)) * ((@Znth Z) (h) (r) (0)) )))) (PreH15 : forall (k : Z), (((i <= k) /\ (k < j)) -> ((((@Znth Z) (pick) (l) (0)) * ((@Znth Z) (pick) (r) (0)) ) <= (((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) )))) (PreH16 : (MinisterHandsBounded n l r )),
  (increasing ((@sublist Z) (0) ((i + 1 )) ((hand_products (((@replace_Znth Z) (pick) ((Znth i l 0)) (((@replace_Znth Z) (i) ((Znth pick l 0)) (l))))) (((@replace_Znth Z) (pick) ((Znth i r 0)) (((@replace_Znth Z) (i) ((Znth pick r 0)) (r)))))))) )
.

Definition sort_ministers_entail_wit_4_split_goal_4 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (l: (@list Z)) (r: (@list Z)) (i: Z) (j: Z) (pick: Z)  (PreH1 : (j >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : ((i + 1 ) <= j)) (PreH7 : (j <= n)) (PreH8 : (i <= pick)) (PreH9 : (pick < j)) (PreH10 : (((@Zlength Z) (left0)) = n)) (PreH11 : (((@Zlength Z) (right0)) = n)) (PreH12 : (MinisterPermutation left0 right0 l r )) (PreH13 : (increasing ((@sublist Z) (0) (i) ((hand_products (l) (r)))) )) (PreH14 : forall (k : Z), forall (h : Z), (((((0 <= k) /\ (k < i)) /\ (i <= h)) /\ (h < n)) -> ((((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ) <= (((@Znth Z) (h) (l) (0)) * ((@Znth Z) (h) (r) (0)) )))) (PreH15 : forall (k : Z), (((i <= k) /\ (k < j)) -> ((((@Znth Z) (pick) (l) (0)) * ((@Znth Z) (pick) (r) (0)) ) <= (((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) )))) (PreH16 : (MinisterHandsBounded n l r )),
  (MinisterPermutation left0 right0 ((@replace_Znth Z) (pick) ((Znth i l 0)) (((@replace_Znth Z) (i) ((Znth pick l 0)) (l)))) ((@replace_Znth Z) (pick) ((Znth i r 0)) (((@replace_Znth Z) (i) ((Znth pick r 0)) (r)))) )
.

Definition sort_ministers_return_wit_1 :=
(
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (left: Z) (right: Z) (l: (@list Z)) (r: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Z) (left0)) = n)) (PreH7 : (((@Zlength Z) (right0)) = n)) (PreH8 : (MinisterPermutation left0 right0 l r )) (PreH9 : (increasing ((@sublist Z) (0) (i) ((hand_products (l) (r)))) )) (PreH10 : forall (k : Z), forall (h : Z), (((((0 <= k) /\ (k < i)) /\ (i <= h)) /\ (h < n)) -> ((((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ) <= (((@Znth Z) (h) (l) (0)) * ((@Znth Z) (h) (r) (0)) )))) (PreH11 : (MinisterHandsBounded n l r )),
  (IntArray.full left n l )
  **  (IntArray.full right n r )
|--
  EX (l_2: (@list Z))  (r_2: (@list Z)) ,
  “ (((@Zlength Z) (left0)) = n) ”
  &&  “ (((@Zlength Z) (right0)) = n) ”
  &&  “ (MinisterPermutation left0 right0 l_2 r_2 ) ”
  &&  “ (increasing (hand_products (l_2) (r_2)) ) ”
  &&  “ (MinisterHandsBounded n l_2 r_2 ) ”
  &&  (IntArray.full left n l_2 )
  **  (IntArray.full right n r_2 )
) \/
(
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (l: (@list Z)) (r: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Z) (left0)) = n)) (PreH7 : (((@Zlength Z) (right0)) = n)) (PreH8 : (MinisterPermutation left0 right0 l r )) (PreH9 : (increasing ((@sublist Z) (0) (i) ((hand_products (l) (r)))) )) (PreH10 : forall (k : Z), forall (h : Z), (((((0 <= k) /\ (k < i)) /\ (i <= h)) /\ (h < n)) -> ((((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ) <= (((@Znth Z) (h) (l) (0)) * ((@Znth Z) (h) (r) (0)) )))) (PreH11 : (MinisterHandsBounded n l r )),
  TT && emp 
|--
  “ (increasing (hand_products (l) (r)) ) ”
  &&  emp
).

Definition sort_ministers_return_wit_1_split_goal_1 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (l: (@list Z)) (r: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Z) (left0)) = n)) (PreH7 : (((@Zlength Z) (right0)) = n)) (PreH8 : (MinisterPermutation left0 right0 l r )) (PreH9 : (increasing ((@sublist Z) (0) (i) ((hand_products (l) (r)))) )) (PreH10 : forall (k : Z), forall (h : Z), (((((0 <= k) /\ (k < i)) /\ (i <= h)) /\ (h < n)) -> ((((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ) <= (((@Znth Z) (h) (l) (0)) * ((@Znth Z) (h) (r) (0)) )))) (PreH11 : (MinisterHandsBounded n l r )),
  (increasing (hand_products (l) (r)) )
.

Definition sort_ministers_partial_solve_wit_1 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (left: Z) (right: Z) (l: (@list Z)) (r: (@list Z)) (i: Z) (j: Z) (pick: Z)  (PreH1 : (j < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : ((i + 1 ) <= j)) (PreH7 : (j <= n)) (PreH8 : (i <= pick)) (PreH9 : (pick < j)) (PreH10 : (((@Zlength Z) (left0)) = n)) (PreH11 : (((@Zlength Z) (right0)) = n)) (PreH12 : (MinisterPermutation left0 right0 l r )) (PreH13 : (increasing ((@sublist Z) (0) (i) ((hand_products (l) (r)))) )) (PreH14 : forall (k : Z), forall (h : Z), (((((0 <= k) /\ (k < i)) /\ (i <= h)) /\ (h < n)) -> ((((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ) <= (((@Znth Z) (h) (l) (0)) * ((@Znth Z) (h) (r) (0)) )))) (PreH15 : forall (k : Z), (((i <= k) /\ (k < j)) -> ((((@Znth Z) (pick) (l) (0)) * ((@Znth Z) (pick) (r) (0)) ) <= (((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) )))) (PreH16 : (MinisterHandsBounded n l r )),
  (IntArray.full left n l )
  **  (IntArray.full right n r )
|--
  “ (j < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= n) ”
  &&  “ (i <= pick) ”
  &&  “ (pick < j) ”
  &&  “ (((@Zlength Z) (left0)) = n) ”
  &&  “ (((@Zlength Z) (right0)) = n) ”
  &&  “ (MinisterPermutation left0 right0 l r ) ”
  &&  “ (increasing ((@sublist Z) (0) (i) ((hand_products (l) (r)))) ) ”
  &&  “ forall (k : Z), forall (h : Z), (((((0 <= k) /\ (k < i)) /\ (i <= h)) /\ (h < n)) -> ((((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ) <= (((@Znth Z) (h) (l) (0)) * ((@Znth Z) (h) (r) (0)) ))) ”
  &&  “ forall (k : Z), (((i <= k) /\ (k < j)) -> ((((@Znth Z) (pick) (l) (0)) * ((@Znth Z) (pick) (r) (0)) ) <= (((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ))) ”
  &&  “ (MinisterHandsBounded n l r ) ”
  &&  (((left + (j * sizeof(INT)))) # Int  |-> (Znth j l 0))
  **  (IntArray.missing_i left j 0 n l )
  **  (IntArray.full right n r )
.

Definition sort_ministers_partial_solve_wit_2 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (left: Z) (right: Z) (l: (@list Z)) (r: (@list Z)) (i: Z) (j: Z) (pick: Z)  (PreH1 : (j < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : ((i + 1 ) <= j)) (PreH7 : (j <= n)) (PreH8 : (i <= pick)) (PreH9 : (pick < j)) (PreH10 : (((@Zlength Z) (left0)) = n)) (PreH11 : (((@Zlength Z) (right0)) = n)) (PreH12 : (MinisterPermutation left0 right0 l r )) (PreH13 : (increasing ((@sublist Z) (0) (i) ((hand_products (l) (r)))) )) (PreH14 : forall (k : Z), forall (h : Z), (((((0 <= k) /\ (k < i)) /\ (i <= h)) /\ (h < n)) -> ((((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ) <= (((@Znth Z) (h) (l) (0)) * ((@Znth Z) (h) (r) (0)) )))) (PreH15 : forall (k : Z), (((i <= k) /\ (k < j)) -> ((((@Znth Z) (pick) (l) (0)) * ((@Znth Z) (pick) (r) (0)) ) <= (((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) )))) (PreH16 : (MinisterHandsBounded n l r )),
  (IntArray.full left n l )
  **  (IntArray.full right n r )
|--
  “ (j < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= n) ”
  &&  “ (i <= pick) ”
  &&  “ (pick < j) ”
  &&  “ (((@Zlength Z) (left0)) = n) ”
  &&  “ (((@Zlength Z) (right0)) = n) ”
  &&  “ (MinisterPermutation left0 right0 l r ) ”
  &&  “ (increasing ((@sublist Z) (0) (i) ((hand_products (l) (r)))) ) ”
  &&  “ forall (k : Z), forall (h : Z), (((((0 <= k) /\ (k < i)) /\ (i <= h)) /\ (h < n)) -> ((((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ) <= (((@Znth Z) (h) (l) (0)) * ((@Znth Z) (h) (r) (0)) ))) ”
  &&  “ forall (k : Z), (((i <= k) /\ (k < j)) -> ((((@Znth Z) (pick) (l) (0)) * ((@Znth Z) (pick) (r) (0)) ) <= (((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ))) ”
  &&  “ (MinisterHandsBounded n l r ) ”
  &&  (((right + (j * sizeof(INT)))) # Int  |-> (Znth j r 0))
  **  (IntArray.missing_i right j 0 n r )
  **  (IntArray.full left n l )
.

Definition sort_ministers_partial_solve_wit_3 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (left: Z) (right: Z) (l: (@list Z)) (r: (@list Z)) (i: Z) (j: Z) (pick: Z)  (PreH1 : (j < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : ((i + 1 ) <= j)) (PreH7 : (j <= n)) (PreH8 : (i <= pick)) (PreH9 : (pick < j)) (PreH10 : (((@Zlength Z) (left0)) = n)) (PreH11 : (((@Zlength Z) (right0)) = n)) (PreH12 : (MinisterPermutation left0 right0 l r )) (PreH13 : (increasing ((@sublist Z) (0) (i) ((hand_products (l) (r)))) )) (PreH14 : forall (k : Z), forall (h : Z), (((((0 <= k) /\ (k < i)) /\ (i <= h)) /\ (h < n)) -> ((((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ) <= (((@Znth Z) (h) (l) (0)) * ((@Znth Z) (h) (r) (0)) )))) (PreH15 : forall (k : Z), (((i <= k) /\ (k < j)) -> ((((@Znth Z) (pick) (l) (0)) * ((@Znth Z) (pick) (r) (0)) ) <= (((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) )))) (PreH16 : (MinisterHandsBounded n l r )),
  (IntArray.full right n r )
  **  (IntArray.full left n l )
|--
  “ (j < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= n) ”
  &&  “ (i <= pick) ”
  &&  “ (pick < j) ”
  &&  “ (((@Zlength Z) (left0)) = n) ”
  &&  “ (((@Zlength Z) (right0)) = n) ”
  &&  “ (MinisterPermutation left0 right0 l r ) ”
  &&  “ (increasing ((@sublist Z) (0) (i) ((hand_products (l) (r)))) ) ”
  &&  “ forall (k : Z), forall (h : Z), (((((0 <= k) /\ (k < i)) /\ (i <= h)) /\ (h < n)) -> ((((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ) <= (((@Znth Z) (h) (l) (0)) * ((@Znth Z) (h) (r) (0)) ))) ”
  &&  “ forall (k : Z), (((i <= k) /\ (k < j)) -> ((((@Znth Z) (pick) (l) (0)) * ((@Znth Z) (pick) (r) (0)) ) <= (((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ))) ”
  &&  “ (MinisterHandsBounded n l r ) ”
  &&  (((left + (pick * sizeof(INT)))) # Int  |-> (Znth pick l 0))
  **  (IntArray.missing_i left pick 0 n l )
  **  (IntArray.full right n r )
.

Definition sort_ministers_partial_solve_wit_4 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (left: Z) (right: Z) (l: (@list Z)) (r: (@list Z)) (i: Z) (j: Z) (pick: Z)  (PreH1 : (j < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : ((i + 1 ) <= j)) (PreH7 : (j <= n)) (PreH8 : (i <= pick)) (PreH9 : (pick < j)) (PreH10 : (((@Zlength Z) (left0)) = n)) (PreH11 : (((@Zlength Z) (right0)) = n)) (PreH12 : (MinisterPermutation left0 right0 l r )) (PreH13 : (increasing ((@sublist Z) (0) (i) ((hand_products (l) (r)))) )) (PreH14 : forall (k : Z), forall (h : Z), (((((0 <= k) /\ (k < i)) /\ (i <= h)) /\ (h < n)) -> ((((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ) <= (((@Znth Z) (h) (l) (0)) * ((@Znth Z) (h) (r) (0)) )))) (PreH15 : forall (k : Z), (((i <= k) /\ (k < j)) -> ((((@Znth Z) (pick) (l) (0)) * ((@Znth Z) (pick) (r) (0)) ) <= (((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) )))) (PreH16 : (MinisterHandsBounded n l r )),
  (IntArray.full left n l )
  **  (IntArray.full right n r )
|--
  “ (j < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= n) ”
  &&  “ (i <= pick) ”
  &&  “ (pick < j) ”
  &&  “ (((@Zlength Z) (left0)) = n) ”
  &&  “ (((@Zlength Z) (right0)) = n) ”
  &&  “ (MinisterPermutation left0 right0 l r ) ”
  &&  “ (increasing ((@sublist Z) (0) (i) ((hand_products (l) (r)))) ) ”
  &&  “ forall (k : Z), forall (h : Z), (((((0 <= k) /\ (k < i)) /\ (i <= h)) /\ (h < n)) -> ((((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ) <= (((@Znth Z) (h) (l) (0)) * ((@Znth Z) (h) (r) (0)) ))) ”
  &&  “ forall (k : Z), (((i <= k) /\ (k < j)) -> ((((@Znth Z) (pick) (l) (0)) * ((@Znth Z) (pick) (r) (0)) ) <= (((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ))) ”
  &&  “ (MinisterHandsBounded n l r ) ”
  &&  (((right + (pick * sizeof(INT)))) # Int  |-> (Znth pick r 0))
  **  (IntArray.missing_i right pick 0 n r )
  **  (IntArray.full left n l )
.

Definition sort_ministers_partial_solve_wit_5 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (left: Z) (right: Z) (l: (@list Z)) (r: (@list Z)) (i: Z) (j: Z) (pick: Z)  (PreH1 : (j >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : ((i + 1 ) <= j)) (PreH7 : (j <= n)) (PreH8 : (i <= pick)) (PreH9 : (pick < j)) (PreH10 : (((@Zlength Z) (left0)) = n)) (PreH11 : (((@Zlength Z) (right0)) = n)) (PreH12 : (MinisterPermutation left0 right0 l r )) (PreH13 : (increasing ((@sublist Z) (0) (i) ((hand_products (l) (r)))) )) (PreH14 : forall (k : Z), forall (h : Z), (((((0 <= k) /\ (k < i)) /\ (i <= h)) /\ (h < n)) -> ((((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ) <= (((@Znth Z) (h) (l) (0)) * ((@Znth Z) (h) (r) (0)) )))) (PreH15 : forall (k : Z), (((i <= k) /\ (k < j)) -> ((((@Znth Z) (pick) (l) (0)) * ((@Znth Z) (pick) (r) (0)) ) <= (((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) )))) (PreH16 : (MinisterHandsBounded n l r )),
  (IntArray.full left n l )
  **  (IntArray.full right n r )
|--
  “ (j >= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= n) ”
  &&  “ (i <= pick) ”
  &&  “ (pick < j) ”
  &&  “ (((@Zlength Z) (left0)) = n) ”
  &&  “ (((@Zlength Z) (right0)) = n) ”
  &&  “ (MinisterPermutation left0 right0 l r ) ”
  &&  “ (increasing ((@sublist Z) (0) (i) ((hand_products (l) (r)))) ) ”
  &&  “ forall (k : Z), forall (h : Z), (((((0 <= k) /\ (k < i)) /\ (i <= h)) /\ (h < n)) -> ((((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ) <= (((@Znth Z) (h) (l) (0)) * ((@Znth Z) (h) (r) (0)) ))) ”
  &&  “ forall (k : Z), (((i <= k) /\ (k < j)) -> ((((@Znth Z) (pick) (l) (0)) * ((@Znth Z) (pick) (r) (0)) ) <= (((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ))) ”
  &&  “ (MinisterHandsBounded n l r ) ”
  &&  (((left + (i * sizeof(INT)))) # Int  |-> (Znth i l 0))
  **  (IntArray.missing_i left i 0 n l )
  **  (IntArray.full right n r )
.

Definition sort_ministers_partial_solve_wit_6 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (left: Z) (right: Z) (l: (@list Z)) (r: (@list Z)) (i: Z) (j: Z) (pick: Z)  (PreH1 : (j >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : ((i + 1 ) <= j)) (PreH7 : (j <= n)) (PreH8 : (i <= pick)) (PreH9 : (pick < j)) (PreH10 : (((@Zlength Z) (left0)) = n)) (PreH11 : (((@Zlength Z) (right0)) = n)) (PreH12 : (MinisterPermutation left0 right0 l r )) (PreH13 : (increasing ((@sublist Z) (0) (i) ((hand_products (l) (r)))) )) (PreH14 : forall (k : Z), forall (h : Z), (((((0 <= k) /\ (k < i)) /\ (i <= h)) /\ (h < n)) -> ((((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ) <= (((@Znth Z) (h) (l) (0)) * ((@Znth Z) (h) (r) (0)) )))) (PreH15 : forall (k : Z), (((i <= k) /\ (k < j)) -> ((((@Znth Z) (pick) (l) (0)) * ((@Znth Z) (pick) (r) (0)) ) <= (((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) )))) (PreH16 : (MinisterHandsBounded n l r )),
  (IntArray.full left n l )
  **  (IntArray.full right n r )
|--
  “ (j >= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= n) ”
  &&  “ (i <= pick) ”
  &&  “ (pick < j) ”
  &&  “ (((@Zlength Z) (left0)) = n) ”
  &&  “ (((@Zlength Z) (right0)) = n) ”
  &&  “ (MinisterPermutation left0 right0 l r ) ”
  &&  “ (increasing ((@sublist Z) (0) (i) ((hand_products (l) (r)))) ) ”
  &&  “ forall (k : Z), forall (h : Z), (((((0 <= k) /\ (k < i)) /\ (i <= h)) /\ (h < n)) -> ((((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ) <= (((@Znth Z) (h) (l) (0)) * ((@Znth Z) (h) (r) (0)) ))) ”
  &&  “ forall (k : Z), (((i <= k) /\ (k < j)) -> ((((@Znth Z) (pick) (l) (0)) * ((@Znth Z) (pick) (r) (0)) ) <= (((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ))) ”
  &&  “ (MinisterHandsBounded n l r ) ”
  &&  (((right + (i * sizeof(INT)))) # Int  |-> (Znth i r 0))
  **  (IntArray.missing_i right i 0 n r )
  **  (IntArray.full left n l )
.

Definition sort_ministers_partial_solve_wit_7 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (left: Z) (right: Z) (l: (@list Z)) (r: (@list Z)) (i: Z) (j: Z) (pick: Z)  (PreH1 : (j >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : ((i + 1 ) <= j)) (PreH7 : (j <= n)) (PreH8 : (i <= pick)) (PreH9 : (pick < j)) (PreH10 : (((@Zlength Z) (left0)) = n)) (PreH11 : (((@Zlength Z) (right0)) = n)) (PreH12 : (MinisterPermutation left0 right0 l r )) (PreH13 : (increasing ((@sublist Z) (0) (i) ((hand_products (l) (r)))) )) (PreH14 : forall (k : Z), forall (h : Z), (((((0 <= k) /\ (k < i)) /\ (i <= h)) /\ (h < n)) -> ((((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ) <= (((@Znth Z) (h) (l) (0)) * ((@Znth Z) (h) (r) (0)) )))) (PreH15 : forall (k : Z), (((i <= k) /\ (k < j)) -> ((((@Znth Z) (pick) (l) (0)) * ((@Znth Z) (pick) (r) (0)) ) <= (((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) )))) (PreH16 : (MinisterHandsBounded n l r )),
  (IntArray.full right n r )
  **  (IntArray.full left n l )
|--
  “ (j >= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= n) ”
  &&  “ (i <= pick) ”
  &&  “ (pick < j) ”
  &&  “ (((@Zlength Z) (left0)) = n) ”
  &&  “ (((@Zlength Z) (right0)) = n) ”
  &&  “ (MinisterPermutation left0 right0 l r ) ”
  &&  “ (increasing ((@sublist Z) (0) (i) ((hand_products (l) (r)))) ) ”
  &&  “ forall (k : Z), forall (h : Z), (((((0 <= k) /\ (k < i)) /\ (i <= h)) /\ (h < n)) -> ((((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ) <= (((@Znth Z) (h) (l) (0)) * ((@Znth Z) (h) (r) (0)) ))) ”
  &&  “ forall (k : Z), (((i <= k) /\ (k < j)) -> ((((@Znth Z) (pick) (l) (0)) * ((@Znth Z) (pick) (r) (0)) ) <= (((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ))) ”
  &&  “ (MinisterHandsBounded n l r ) ”
  &&  (((left + (pick * sizeof(INT)))) # Int  |-> (Znth pick l 0))
  **  (IntArray.missing_i left pick 0 n l )
  **  (IntArray.full right n r )
.

Definition sort_ministers_partial_solve_wit_8 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (left: Z) (right: Z) (l: (@list Z)) (r: (@list Z)) (i: Z) (j: Z) (pick: Z)  (PreH1 : (j >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : ((i + 1 ) <= j)) (PreH7 : (j <= n)) (PreH8 : (i <= pick)) (PreH9 : (pick < j)) (PreH10 : (((@Zlength Z) (left0)) = n)) (PreH11 : (((@Zlength Z) (right0)) = n)) (PreH12 : (MinisterPermutation left0 right0 l r )) (PreH13 : (increasing ((@sublist Z) (0) (i) ((hand_products (l) (r)))) )) (PreH14 : forall (k : Z), forall (h : Z), (((((0 <= k) /\ (k < i)) /\ (i <= h)) /\ (h < n)) -> ((((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ) <= (((@Znth Z) (h) (l) (0)) * ((@Znth Z) (h) (r) (0)) )))) (PreH15 : forall (k : Z), (((i <= k) /\ (k < j)) -> ((((@Znth Z) (pick) (l) (0)) * ((@Znth Z) (pick) (r) (0)) ) <= (((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) )))) (PreH16 : (MinisterHandsBounded n l r )),
  (IntArray.full left n l )
  **  (IntArray.full right n r )
|--
  “ (j >= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= n) ”
  &&  “ (i <= pick) ”
  &&  “ (pick < j) ”
  &&  “ (((@Zlength Z) (left0)) = n) ”
  &&  “ (((@Zlength Z) (right0)) = n) ”
  &&  “ (MinisterPermutation left0 right0 l r ) ”
  &&  “ (increasing ((@sublist Z) (0) (i) ((hand_products (l) (r)))) ) ”
  &&  “ forall (k : Z), forall (h : Z), (((((0 <= k) /\ (k < i)) /\ (i <= h)) /\ (h < n)) -> ((((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ) <= (((@Znth Z) (h) (l) (0)) * ((@Znth Z) (h) (r) (0)) ))) ”
  &&  “ forall (k : Z), (((i <= k) /\ (k < j)) -> ((((@Znth Z) (pick) (l) (0)) * ((@Znth Z) (pick) (r) (0)) ) <= (((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ))) ”
  &&  “ (MinisterHandsBounded n l r ) ”
  &&  (((left + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i left i 0 n l )
  **  (IntArray.full right n r )
.

Definition sort_ministers_partial_solve_wit_9 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (left: Z) (right: Z) (l: (@list Z)) (r: (@list Z)) (i: Z) (j: Z) (pick: Z)  (PreH1 : (j >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : ((i + 1 ) <= j)) (PreH7 : (j <= n)) (PreH8 : (i <= pick)) (PreH9 : (pick < j)) (PreH10 : (((@Zlength Z) (left0)) = n)) (PreH11 : (((@Zlength Z) (right0)) = n)) (PreH12 : (MinisterPermutation left0 right0 l r )) (PreH13 : (increasing ((@sublist Z) (0) (i) ((hand_products (l) (r)))) )) (PreH14 : forall (k : Z), forall (h : Z), (((((0 <= k) /\ (k < i)) /\ (i <= h)) /\ (h < n)) -> ((((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ) <= (((@Znth Z) (h) (l) (0)) * ((@Znth Z) (h) (r) (0)) )))) (PreH15 : forall (k : Z), (((i <= k) /\ (k < j)) -> ((((@Znth Z) (pick) (l) (0)) * ((@Znth Z) (pick) (r) (0)) ) <= (((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) )))) (PreH16 : (MinisterHandsBounded n l r )),
  (IntArray.full left n ((@replace_Znth Z) (i) ((Znth pick l 0)) (l)) )
  **  (IntArray.full right n r )
|--
  “ (j >= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= n) ”
  &&  “ (i <= pick) ”
  &&  “ (pick < j) ”
  &&  “ (((@Zlength Z) (left0)) = n) ”
  &&  “ (((@Zlength Z) (right0)) = n) ”
  &&  “ (MinisterPermutation left0 right0 l r ) ”
  &&  “ (increasing ((@sublist Z) (0) (i) ((hand_products (l) (r)))) ) ”
  &&  “ forall (k : Z), forall (h : Z), (((((0 <= k) /\ (k < i)) /\ (i <= h)) /\ (h < n)) -> ((((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ) <= (((@Znth Z) (h) (l) (0)) * ((@Znth Z) (h) (r) (0)) ))) ”
  &&  “ forall (k : Z), (((i <= k) /\ (k < j)) -> ((((@Znth Z) (pick) (l) (0)) * ((@Znth Z) (pick) (r) (0)) ) <= (((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ))) ”
  &&  “ (MinisterHandsBounded n l r ) ”
  &&  (((right + (pick * sizeof(INT)))) # Int  |-> (Znth pick r 0))
  **  (IntArray.missing_i right pick 0 n r )
  **  (IntArray.full left n ((@replace_Znth Z) (i) ((Znth pick l 0)) (l)) )
.

Definition sort_ministers_partial_solve_wit_10 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (left: Z) (right: Z) (l: (@list Z)) (r: (@list Z)) (i: Z) (j: Z) (pick: Z)  (PreH1 : (j >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : ((i + 1 ) <= j)) (PreH7 : (j <= n)) (PreH8 : (i <= pick)) (PreH9 : (pick < j)) (PreH10 : (((@Zlength Z) (left0)) = n)) (PreH11 : (((@Zlength Z) (right0)) = n)) (PreH12 : (MinisterPermutation left0 right0 l r )) (PreH13 : (increasing ((@sublist Z) (0) (i) ((hand_products (l) (r)))) )) (PreH14 : forall (k : Z), forall (h : Z), (((((0 <= k) /\ (k < i)) /\ (i <= h)) /\ (h < n)) -> ((((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ) <= (((@Znth Z) (h) (l) (0)) * ((@Znth Z) (h) (r) (0)) )))) (PreH15 : forall (k : Z), (((i <= k) /\ (k < j)) -> ((((@Znth Z) (pick) (l) (0)) * ((@Znth Z) (pick) (r) (0)) ) <= (((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) )))) (PreH16 : (MinisterHandsBounded n l r )),
  (IntArray.full right n r )
  **  (IntArray.full left n ((@replace_Znth Z) (i) ((Znth pick l 0)) (l)) )
|--
  “ (j >= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= n) ”
  &&  “ (i <= pick) ”
  &&  “ (pick < j) ”
  &&  “ (((@Zlength Z) (left0)) = n) ”
  &&  “ (((@Zlength Z) (right0)) = n) ”
  &&  “ (MinisterPermutation left0 right0 l r ) ”
  &&  “ (increasing ((@sublist Z) (0) (i) ((hand_products (l) (r)))) ) ”
  &&  “ forall (k : Z), forall (h : Z), (((((0 <= k) /\ (k < i)) /\ (i <= h)) /\ (h < n)) -> ((((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ) <= (((@Znth Z) (h) (l) (0)) * ((@Znth Z) (h) (r) (0)) ))) ”
  &&  “ forall (k : Z), (((i <= k) /\ (k < j)) -> ((((@Znth Z) (pick) (l) (0)) * ((@Znth Z) (pick) (r) (0)) ) <= (((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ))) ”
  &&  “ (MinisterHandsBounded n l r ) ”
  &&  (((right + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i right i 0 n r )
  **  (IntArray.full left n ((@replace_Znth Z) (i) ((Znth pick l 0)) (l)) )
.

Definition sort_ministers_partial_solve_wit_11 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (left: Z) (right: Z) (l: (@list Z)) (r: (@list Z)) (i: Z) (j: Z) (pick: Z)  (PreH1 : (j >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : ((i + 1 ) <= j)) (PreH7 : (j <= n)) (PreH8 : (i <= pick)) (PreH9 : (pick < j)) (PreH10 : (((@Zlength Z) (left0)) = n)) (PreH11 : (((@Zlength Z) (right0)) = n)) (PreH12 : (MinisterPermutation left0 right0 l r )) (PreH13 : (increasing ((@sublist Z) (0) (i) ((hand_products (l) (r)))) )) (PreH14 : forall (k : Z), forall (h : Z), (((((0 <= k) /\ (k < i)) /\ (i <= h)) /\ (h < n)) -> ((((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ) <= (((@Znth Z) (h) (l) (0)) * ((@Znth Z) (h) (r) (0)) )))) (PreH15 : forall (k : Z), (((i <= k) /\ (k < j)) -> ((((@Znth Z) (pick) (l) (0)) * ((@Znth Z) (pick) (r) (0)) ) <= (((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) )))) (PreH16 : (MinisterHandsBounded n l r )),
  (IntArray.full right n ((@replace_Znth Z) (i) ((Znth pick r 0)) (r)) )
  **  (IntArray.full left n ((@replace_Znth Z) (i) ((Znth pick l 0)) (l)) )
|--
  “ (j >= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= n) ”
  &&  “ (i <= pick) ”
  &&  “ (pick < j) ”
  &&  “ (((@Zlength Z) (left0)) = n) ”
  &&  “ (((@Zlength Z) (right0)) = n) ”
  &&  “ (MinisterPermutation left0 right0 l r ) ”
  &&  “ (increasing ((@sublist Z) (0) (i) ((hand_products (l) (r)))) ) ”
  &&  “ forall (k : Z), forall (h : Z), (((((0 <= k) /\ (k < i)) /\ (i <= h)) /\ (h < n)) -> ((((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ) <= (((@Znth Z) (h) (l) (0)) * ((@Znth Z) (h) (r) (0)) ))) ”
  &&  “ forall (k : Z), (((i <= k) /\ (k < j)) -> ((((@Znth Z) (pick) (l) (0)) * ((@Znth Z) (pick) (r) (0)) ) <= (((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ))) ”
  &&  “ (MinisterHandsBounded n l r ) ”
  &&  (((left + (pick * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i left pick 0 n ((@replace_Znth Z) (i) ((Znth pick l 0)) (l)) )
  **  (IntArray.full right n ((@replace_Znth Z) (i) ((Znth pick r 0)) (r)) )
.

Definition sort_ministers_partial_solve_wit_12 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (left: Z) (right: Z) (l: (@list Z)) (r: (@list Z)) (i: Z) (j: Z) (pick: Z)  (PreH1 : (j >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : ((i + 1 ) <= j)) (PreH7 : (j <= n)) (PreH8 : (i <= pick)) (PreH9 : (pick < j)) (PreH10 : (((@Zlength Z) (left0)) = n)) (PreH11 : (((@Zlength Z) (right0)) = n)) (PreH12 : (MinisterPermutation left0 right0 l r )) (PreH13 : (increasing ((@sublist Z) (0) (i) ((hand_products (l) (r)))) )) (PreH14 : forall (k : Z), forall (h : Z), (((((0 <= k) /\ (k < i)) /\ (i <= h)) /\ (h < n)) -> ((((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ) <= (((@Znth Z) (h) (l) (0)) * ((@Znth Z) (h) (r) (0)) )))) (PreH15 : forall (k : Z), (((i <= k) /\ (k < j)) -> ((((@Znth Z) (pick) (l) (0)) * ((@Znth Z) (pick) (r) (0)) ) <= (((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) )))) (PreH16 : (MinisterHandsBounded n l r )),
  (IntArray.full left n ((@replace_Znth Z) (pick) ((Znth i l 0)) (((@replace_Znth Z) (i) ((Znth pick l 0)) (l)))) )
  **  (IntArray.full right n ((@replace_Znth Z) (i) ((Znth pick r 0)) (r)) )
|--
  “ (j >= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= n) ”
  &&  “ (i <= pick) ”
  &&  “ (pick < j) ”
  &&  “ (((@Zlength Z) (left0)) = n) ”
  &&  “ (((@Zlength Z) (right0)) = n) ”
  &&  “ (MinisterPermutation left0 right0 l r ) ”
  &&  “ (increasing ((@sublist Z) (0) (i) ((hand_products (l) (r)))) ) ”
  &&  “ forall (k : Z), forall (h : Z), (((((0 <= k) /\ (k < i)) /\ (i <= h)) /\ (h < n)) -> ((((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ) <= (((@Znth Z) (h) (l) (0)) * ((@Znth Z) (h) (r) (0)) ))) ”
  &&  “ forall (k : Z), (((i <= k) /\ (k < j)) -> ((((@Znth Z) (pick) (l) (0)) * ((@Znth Z) (pick) (r) (0)) ) <= (((@Znth Z) (k) (l) (0)) * ((@Znth Z) (k) (r) (0)) ))) ”
  &&  “ (MinisterHandsBounded n l r ) ”
  &&  (((right + (pick * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i right pick 0 n ((@replace_Znth Z) (i) ((Znth pick r 0)) (r)) )
  **  (IntArray.full left n ((@replace_Znth Z) (pick) ((Znth i l 0)) (((@replace_Znth Z) (i) ((Znth pick l 0)) (l)))) )
.

(*----- Function big_multiply -----*)

Definition big_multiply_safety_wit_1 :=
forall (input: (@list Z)) (digits: Z) (value: Z) (factor: Z)  (PreH1 : (1 <= digits)) (PreH2 : (digits <= 4004)) (PreH3 : (1 <= factor)) (PreH4 : (factor <= 9999)) (PreH5 : (DecimalRep digits input (decimal_value (input)) )) (PreH6 : (((decimal_value (input)) * factor ) < (Z.pow (10) (digits)))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "value" ) )) # Ptr  |-> value)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  (IntArray.full value digits input )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition big_multiply_safety_wit_2 :=
forall (input: (@list Z)) (digits: Z) (value: Z) (factor: Z)  (PreH1 : (1 <= digits)) (PreH2 : (digits <= 4004)) (PreH3 : (1 <= factor)) (PreH4 : (factor <= 9999)) (PreH5 : (DecimalRep digits input (decimal_value (input)) )) (PreH6 : (((decimal_value (input)) * factor ) < (Z.pow (10) (digits)))),
  ((( &( "carry" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "value" ) )) # Ptr  |-> value)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  (IntArray.full value digits input )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition big_multiply_safety_wit_3 :=
(
forall (input: (@list Z)) (digits: Z) (value: Z) (factor: Z) (output: (@list Z)) (v: Z) (i: Z) (carry: Z)  (PreH1 : (i < digits)) (PreH2 : (1 <= digits)) (PreH3 : (digits <= 4004)) (PreH4 : (1 <= factor)) (PreH5 : (factor <= 9999)) (PreH6 : (0 <= i)) (PreH7 : (i <= digits)) (PreH8 : (0 <= carry)) (PreH9 : (carry < factor)) (PreH10 : (DecimalRep digits input (decimal_value (input)) )) (PreH11 : (((decimal_value (input)) * factor ) < (Z.pow (10) (digits)))) (PreH12 : (DecimalRep digits output v )) (PreH13 : (((@sublist Z) (i) (digits) (output)) = ((@sublist Z) (i) (digits) (input)))) (PreH14 : (((decimal_value (((@sublist Z) (0) (i) (output)))) + ((Z.pow (10) (i)) * carry ) ) = (factor * (decimal_value (((@sublist Z) (0) (i) (input)))) ))),
  (IntArray.full value digits output )
  **  ((( &( "current" ) )) # Int  |->_)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "value" ) )) # Ptr  |-> value)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ ((((Znth i output 0) * factor ) + carry ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((Znth i output 0) * factor ) + carry )) ”
) \/
(
forall (input: (@list Z)) (digits: Z) (value: Z) (factor: Z) (output: (@list Z)) (v: Z) (i: Z) (carry: Z)  (PreH1 : (i < digits)) (PreH2 : (1 <= digits)) (PreH3 : (digits <= 4004)) (PreH4 : (1 <= factor)) (PreH5 : (factor <= 9999)) (PreH6 : (0 <= i)) (PreH7 : (i <= digits)) (PreH8 : (0 <= carry)) (PreH9 : (carry < factor)) (PreH10 : (DecimalRep digits input (decimal_value (input)) )) (PreH11 : (((decimal_value (input)) * factor ) < (Z.pow (10) (digits)))) (PreH12 : (DecimalRep digits output v )) (PreH13 : (((@sublist Z) (i) (digits) (output)) = ((@sublist Z) (i) (digits) (input)))) (PreH14 : (((decimal_value (((@sublist Z) (0) (i) (output)))) + ((Z.pow (10) (i)) * carry ) ) = (factor * (decimal_value (((@sublist Z) (0) (i) (input)))) ))),
  (IntArray.full value digits output )
  **  ((( &( "current" ) )) # Int  |->_)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "value" ) )) # Ptr  |-> value)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ ((((Znth i output 0) * factor ) + carry ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((Znth i output 0) * factor ) + carry )) ”
).

Definition big_multiply_safety_wit_3_split_goal_1 :=
forall (input: (@list Z)) (digits: Z) (value: Z) (factor: Z) (output: (@list Z)) (v: Z) (i: Z) (carry: Z)  (PreH1 : (i < digits)) (PreH2 : (1 <= digits)) (PreH3 : (digits <= 4004)) (PreH4 : (1 <= factor)) (PreH5 : (factor <= 9999)) (PreH6 : (0 <= i)) (PreH7 : (i <= digits)) (PreH8 : (0 <= carry)) (PreH9 : (carry < factor)) (PreH10 : (DecimalRep digits input (decimal_value (input)) )) (PreH11 : (((decimal_value (input)) * factor ) < (Z.pow (10) (digits)))) (PreH12 : (DecimalRep digits output v )) (PreH13 : (((@sublist Z) (i) (digits) (output)) = ((@sublist Z) (i) (digits) (input)))) (PreH14 : (((decimal_value (((@sublist Z) (0) (i) (output)))) + ((Z.pow (10) (i)) * carry ) ) = (factor * (decimal_value (((@sublist Z) (0) (i) (input)))) ))),
  (IntArray.full value digits output )
  **  ((( &( "current" ) )) # Int  |->_)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "value" ) )) # Ptr  |-> value)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ ((((Znth i output 0) * factor ) + carry ) <= INT_MAX) ”
.

Definition big_multiply_safety_wit_3_split_goal_2 :=
forall (input: (@list Z)) (digits: Z) (value: Z) (factor: Z) (output: (@list Z)) (v: Z) (i: Z) (carry: Z)  (PreH1 : (i < digits)) (PreH2 : (1 <= digits)) (PreH3 : (digits <= 4004)) (PreH4 : (1 <= factor)) (PreH5 : (factor <= 9999)) (PreH6 : (0 <= i)) (PreH7 : (i <= digits)) (PreH8 : (0 <= carry)) (PreH9 : (carry < factor)) (PreH10 : (DecimalRep digits input (decimal_value (input)) )) (PreH11 : (((decimal_value (input)) * factor ) < (Z.pow (10) (digits)))) (PreH12 : (DecimalRep digits output v )) (PreH13 : (((@sublist Z) (i) (digits) (output)) = ((@sublist Z) (i) (digits) (input)))) (PreH14 : (((decimal_value (((@sublist Z) (0) (i) (output)))) + ((Z.pow (10) (i)) * carry ) ) = (factor * (decimal_value (((@sublist Z) (0) (i) (input)))) ))),
  (IntArray.full value digits output )
  **  ((( &( "current" ) )) # Int  |->_)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "value" ) )) # Ptr  |-> value)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ ((INT_MIN) <= (((Znth i output 0) * factor ) + carry )) ”
.

Definition big_multiply_safety_wit_4 :=
(
forall (input: (@list Z)) (digits: Z) (value: Z) (factor: Z) (output: (@list Z)) (v: Z) (i: Z) (carry: Z)  (PreH1 : (i < digits)) (PreH2 : (1 <= digits)) (PreH3 : (digits <= 4004)) (PreH4 : (1 <= factor)) (PreH5 : (factor <= 9999)) (PreH6 : (0 <= i)) (PreH7 : (i <= digits)) (PreH8 : (0 <= carry)) (PreH9 : (carry < factor)) (PreH10 : (DecimalRep digits input (decimal_value (input)) )) (PreH11 : (((decimal_value (input)) * factor ) < (Z.pow (10) (digits)))) (PreH12 : (DecimalRep digits output v )) (PreH13 : (((@sublist Z) (i) (digits) (output)) = ((@sublist Z) (i) (digits) (input)))) (PreH14 : (((decimal_value (((@sublist Z) (0) (i) (output)))) + ((Z.pow (10) (i)) * carry ) ) = (factor * (decimal_value (((@sublist Z) (0) (i) (input)))) ))),
  (IntArray.full value digits output )
  **  ((( &( "current" ) )) # Int  |->_)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "value" ) )) # Ptr  |-> value)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ (((Znth i output 0) * factor ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i output 0) * factor )) ”
) \/
(
forall (input: (@list Z)) (digits: Z) (value: Z) (factor: Z) (output: (@list Z)) (v: Z) (i: Z) (carry: Z)  (PreH1 : (i < digits)) (PreH2 : (1 <= digits)) (PreH3 : (digits <= 4004)) (PreH4 : (1 <= factor)) (PreH5 : (factor <= 9999)) (PreH6 : (0 <= i)) (PreH7 : (i <= digits)) (PreH8 : (0 <= carry)) (PreH9 : (carry < factor)) (PreH10 : (DecimalRep digits input (decimal_value (input)) )) (PreH11 : (((decimal_value (input)) * factor ) < (Z.pow (10) (digits)))) (PreH12 : (DecimalRep digits output v )) (PreH13 : (((@sublist Z) (i) (digits) (output)) = ((@sublist Z) (i) (digits) (input)))) (PreH14 : (((decimal_value (((@sublist Z) (0) (i) (output)))) + ((Z.pow (10) (i)) * carry ) ) = (factor * (decimal_value (((@sublist Z) (0) (i) (input)))) ))),
  (IntArray.full value digits output )
  **  ((( &( "current" ) )) # Int  |->_)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "value" ) )) # Ptr  |-> value)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ (((Znth i output 0) * factor ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i output 0) * factor )) ”
).

Definition big_multiply_safety_wit_4_split_goal_1 :=
forall (input: (@list Z)) (digits: Z) (value: Z) (factor: Z) (output: (@list Z)) (v: Z) (i: Z) (carry: Z)  (PreH1 : (i < digits)) (PreH2 : (1 <= digits)) (PreH3 : (digits <= 4004)) (PreH4 : (1 <= factor)) (PreH5 : (factor <= 9999)) (PreH6 : (0 <= i)) (PreH7 : (i <= digits)) (PreH8 : (0 <= carry)) (PreH9 : (carry < factor)) (PreH10 : (DecimalRep digits input (decimal_value (input)) )) (PreH11 : (((decimal_value (input)) * factor ) < (Z.pow (10) (digits)))) (PreH12 : (DecimalRep digits output v )) (PreH13 : (((@sublist Z) (i) (digits) (output)) = ((@sublist Z) (i) (digits) (input)))) (PreH14 : (((decimal_value (((@sublist Z) (0) (i) (output)))) + ((Z.pow (10) (i)) * carry ) ) = (factor * (decimal_value (((@sublist Z) (0) (i) (input)))) ))),
  (IntArray.full value digits output )
  **  ((( &( "current" ) )) # Int  |->_)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "value" ) )) # Ptr  |-> value)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ (((Znth i output 0) * factor ) <= INT_MAX) ”
.

Definition big_multiply_safety_wit_4_split_goal_2 :=
forall (input: (@list Z)) (digits: Z) (value: Z) (factor: Z) (output: (@list Z)) (v: Z) (i: Z) (carry: Z)  (PreH1 : (i < digits)) (PreH2 : (1 <= digits)) (PreH3 : (digits <= 4004)) (PreH4 : (1 <= factor)) (PreH5 : (factor <= 9999)) (PreH6 : (0 <= i)) (PreH7 : (i <= digits)) (PreH8 : (0 <= carry)) (PreH9 : (carry < factor)) (PreH10 : (DecimalRep digits input (decimal_value (input)) )) (PreH11 : (((decimal_value (input)) * factor ) < (Z.pow (10) (digits)))) (PreH12 : (DecimalRep digits output v )) (PreH13 : (((@sublist Z) (i) (digits) (output)) = ((@sublist Z) (i) (digits) (input)))) (PreH14 : (((decimal_value (((@sublist Z) (0) (i) (output)))) + ((Z.pow (10) (i)) * carry ) ) = (factor * (decimal_value (((@sublist Z) (0) (i) (input)))) ))),
  (IntArray.full value digits output )
  **  ((( &( "current" ) )) # Int  |->_)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "value" ) )) # Ptr  |-> value)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ ((INT_MIN) <= ((Znth i output 0) * factor )) ”
.

Definition big_multiply_safety_wit_5 :=
forall (input: (@list Z)) (digits: Z) (value: Z) (factor: Z) (output: (@list Z)) (v: Z) (i: Z) (carry: Z)  (PreH1 : (i < digits)) (PreH2 : (1 <= digits)) (PreH3 : (digits <= 4004)) (PreH4 : (1 <= factor)) (PreH5 : (factor <= 9999)) (PreH6 : (0 <= i)) (PreH7 : (i <= digits)) (PreH8 : (0 <= carry)) (PreH9 : (carry < factor)) (PreH10 : (DecimalRep digits input (decimal_value (input)) )) (PreH11 : (((decimal_value (input)) * factor ) < (Z.pow (10) (digits)))) (PreH12 : (DecimalRep digits output v )) (PreH13 : (((@sublist Z) (i) (digits) (output)) = ((@sublist Z) (i) (digits) (input)))) (PreH14 : (((decimal_value (((@sublist Z) (0) (i) (output)))) + ((Z.pow (10) (i)) * carry ) ) = (factor * (decimal_value (((@sublist Z) (0) (i) (input)))) ))),
  (IntArray.full value digits output )
  **  ((( &( "current" ) )) # Int  |-> (((Znth i output 0) * factor ) + carry ))
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "value" ) )) # Ptr  |-> value)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ (((((Znth i output 0) * factor ) + carry ) <> (INT_MIN)) \/ (10 <> (-1))) ”
  &&  “ (10 <> 0) ”
.

Definition big_multiply_safety_wit_6 :=
forall (input: (@list Z)) (digits: Z) (value: Z) (factor: Z) (output: (@list Z)) (v: Z) (i: Z) (carry: Z)  (PreH1 : (i < digits)) (PreH2 : (1 <= digits)) (PreH3 : (digits <= 4004)) (PreH4 : (1 <= factor)) (PreH5 : (factor <= 9999)) (PreH6 : (0 <= i)) (PreH7 : (i <= digits)) (PreH8 : (0 <= carry)) (PreH9 : (carry < factor)) (PreH10 : (DecimalRep digits input (decimal_value (input)) )) (PreH11 : (((decimal_value (input)) * factor ) < (Z.pow (10) (digits)))) (PreH12 : (DecimalRep digits output v )) (PreH13 : (((@sublist Z) (i) (digits) (output)) = ((@sublist Z) (i) (digits) (input)))) (PreH14 : (((decimal_value (((@sublist Z) (0) (i) (output)))) + ((Z.pow (10) (i)) * carry ) ) = (factor * (decimal_value (((@sublist Z) (0) (i) (input)))) ))),
  (IntArray.full value digits output )
  **  ((( &( "current" ) )) # Int  |-> (((Znth i output 0) * factor ) + carry ))
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "value" ) )) # Ptr  |-> value)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ (10 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10) ”
.

Definition big_multiply_safety_wit_7 :=
forall (input: (@list Z)) (digits: Z) (value: Z) (factor: Z) (output: (@list Z)) (v: Z) (i: Z) (carry: Z)  (PreH1 : (i < digits)) (PreH2 : (1 <= digits)) (PreH3 : (digits <= 4004)) (PreH4 : (1 <= factor)) (PreH5 : (factor <= 9999)) (PreH6 : (0 <= i)) (PreH7 : (i <= digits)) (PreH8 : (0 <= carry)) (PreH9 : (carry < factor)) (PreH10 : (DecimalRep digits input (decimal_value (input)) )) (PreH11 : (((decimal_value (input)) * factor ) < (Z.pow (10) (digits)))) (PreH12 : (DecimalRep digits output v )) (PreH13 : (((@sublist Z) (i) (digits) (output)) = ((@sublist Z) (i) (digits) (input)))) (PreH14 : (((decimal_value (((@sublist Z) (0) (i) (output)))) + ((Z.pow (10) (i)) * carry ) ) = (factor * (decimal_value (((@sublist Z) (0) (i) (input)))) ))),
  (IntArray.full value digits ((@replace_Znth Z) (i) (((((Znth i output 0) * factor ) + carry ) % ( 10 ) )) (output)) )
  **  ((( &( "current" ) )) # Int  |-> (((Znth i output 0) * factor ) + carry ))
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "value" ) )) # Ptr  |-> value)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ (((((Znth i output 0) * factor ) + carry ) <> (INT_MIN)) \/ (10 <> (-1))) ”
  &&  “ (10 <> 0) ”
.

Definition big_multiply_safety_wit_8 :=
forall (input: (@list Z)) (digits: Z) (value: Z) (factor: Z) (output: (@list Z)) (v: Z) (i: Z) (carry: Z)  (PreH1 : (i < digits)) (PreH2 : (1 <= digits)) (PreH3 : (digits <= 4004)) (PreH4 : (1 <= factor)) (PreH5 : (factor <= 9999)) (PreH6 : (0 <= i)) (PreH7 : (i <= digits)) (PreH8 : (0 <= carry)) (PreH9 : (carry < factor)) (PreH10 : (DecimalRep digits input (decimal_value (input)) )) (PreH11 : (((decimal_value (input)) * factor ) < (Z.pow (10) (digits)))) (PreH12 : (DecimalRep digits output v )) (PreH13 : (((@sublist Z) (i) (digits) (output)) = ((@sublist Z) (i) (digits) (input)))) (PreH14 : (((decimal_value (((@sublist Z) (0) (i) (output)))) + ((Z.pow (10) (i)) * carry ) ) = (factor * (decimal_value (((@sublist Z) (0) (i) (input)))) ))),
  (IntArray.full value digits ((@replace_Znth Z) (i) (((((Znth i output 0) * factor ) + carry ) % ( 10 ) )) (output)) )
  **  ((( &( "current" ) )) # Int  |-> (((Znth i output 0) * factor ) + carry ))
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "value" ) )) # Ptr  |-> value)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ (10 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10) ”
.

Definition big_multiply_safety_wit_9 :=
forall (input: (@list Z)) (digits: Z) (value: Z) (factor: Z) (output: (@list Z)) (v: Z) (i: Z) (carry: Z)  (PreH1 : (i < digits)) (PreH2 : (1 <= digits)) (PreH3 : (digits <= 4004)) (PreH4 : (1 <= factor)) (PreH5 : (factor <= 9999)) (PreH6 : (0 <= i)) (PreH7 : (i <= digits)) (PreH8 : (0 <= carry)) (PreH9 : (carry < factor)) (PreH10 : (DecimalRep digits input (decimal_value (input)) )) (PreH11 : (((decimal_value (input)) * factor ) < (Z.pow (10) (digits)))) (PreH12 : (DecimalRep digits output v )) (PreH13 : (((@sublist Z) (i) (digits) (output)) = ((@sublist Z) (i) (digits) (input)))) (PreH14 : (((decimal_value (((@sublist Z) (0) (i) (output)))) + ((Z.pow (10) (i)) * carry ) ) = (factor * (decimal_value (((@sublist Z) (0) (i) (input)))) ))),
  (IntArray.full value digits ((@replace_Znth Z) (i) (((((Znth i output 0) * factor ) + carry ) % ( 10 ) )) (output)) )
  **  ((( &( "current" ) )) # Int  |-> (((Znth i output 0) * factor ) + carry ))
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "value" ) )) # Ptr  |-> value)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "carry" ) )) # Int  |-> ((((Znth i output 0) * factor ) + carry ) ÷ 10 ))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition big_multiply_safety_wit_10 :=
forall (input: (@list Z)) (digits: Z) (value: Z) (factor: Z) (output: (@list Z)) (v: Z) (i: Z) (carry: Z)  (PreH1 : (i < digits)) (PreH2 : (1 <= digits)) (PreH3 : (digits <= 4004)) (PreH4 : (1 <= factor)) (PreH5 : (factor <= 9999)) (PreH6 : (0 <= i)) (PreH7 : (i <= digits)) (PreH8 : (0 <= carry)) (PreH9 : (carry < factor)) (PreH10 : (DecimalRep digits input (decimal_value (input)) )) (PreH11 : (((decimal_value (input)) * factor ) < (Z.pow (10) (digits)))) (PreH12 : (DecimalRep digits output v )) (PreH13 : (((@sublist Z) (i) (digits) (output)) = ((@sublist Z) (i) (digits) (input)))) (PreH14 : (((decimal_value (((@sublist Z) (0) (i) (output)))) + ((Z.pow (10) (i)) * carry ) ) = (factor * (decimal_value (((@sublist Z) (0) (i) (input)))) ))),
  (IntArray.full value digits ((@replace_Znth Z) (i) (((((Znth i output 0) * factor ) + carry ) % ( 10 ) )) (output)) )
  **  ((( &( "current" ) )) # Int  |-> (((Znth i output 0) * factor ) + carry ))
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "value" ) )) # Ptr  |-> value)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "carry" ) )) # Int  |-> ((((Znth i output 0) * factor ) + carry ) ÷ 10 ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition big_multiply_entail_wit_1 :=
(
forall (input: (@list Z)) (digits: Z) (value: Z) (factor: Z)  (PreH1 : (1 <= digits)) (PreH2 : (digits <= 4004)) (PreH3 : (1 <= factor)) (PreH4 : (factor <= 9999)) (PreH5 : (DecimalRep digits input (decimal_value (input)) )) (PreH6 : (((decimal_value (input)) * factor ) < (Z.pow (10) (digits)))),
  (IntArray.full value digits input )
|--
  EX (output: (@list Z))  (v: Z) ,
  “ (1 <= digits) ”
  &&  “ (digits <= 4004) ”
  &&  “ (1 <= factor) ”
  &&  “ (factor <= 9999) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= digits) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < factor) ”
  &&  “ (DecimalRep digits input (decimal_value (input)) ) ”
  &&  “ (((decimal_value (input)) * factor ) < (Z.pow (10) (digits))) ”
  &&  “ (DecimalRep digits output v ) ”
  &&  “ (((@sublist Z) (0) (digits) (output)) = ((@sublist Z) (0) (digits) (input))) ”
  &&  “ (((decimal_value (((@sublist Z) (0) (0) (output)))) + ((Z.pow (10) (0)) * 0 ) ) = (factor * (decimal_value (((@sublist Z) (0) (0) (input)))) )) ”
  &&  (IntArray.full value digits output )
) \/
(
forall (input: (@list Z)) (digits: Z) (factor: Z)  (PreH1 : (1 <= digits)) (PreH2 : (digits <= 4004)) (PreH3 : (1 <= factor)) (PreH4 : (factor <= 9999)) (PreH5 : (DecimalRep digits input (decimal_value (input)) )) (PreH6 : (((decimal_value (input)) * factor ) < (Z.pow (10) (digits)))),
  TT && emp 
|--
  “ (((decimal_value (((@sublist Z) (0) (0) (input)))) + ((Z.pow (10) (0)) * 0 ) ) = (factor * (decimal_value (((@sublist Z) (0) (0) (input)))) )) ”
  &&  emp
).

Definition big_multiply_entail_wit_1_split_goal_1 :=
forall (input: (@list Z)) (digits: Z) (factor: Z)  (PreH1 : (1 <= digits)) (PreH2 : (digits <= 4004)) (PreH3 : (1 <= factor)) (PreH4 : (factor <= 9999)) (PreH5 : (DecimalRep digits input (decimal_value (input)) )) (PreH6 : (((decimal_value (input)) * factor ) < (Z.pow (10) (digits)))),
  (((decimal_value (((@sublist Z) (0) (0) (input)))) + ((Z.pow (10) (0)) * 0 ) ) = (factor * (decimal_value (((@sublist Z) (0) (0) (input)))) ))
.

Definition big_multiply_entail_wit_2 :=
(
forall (input: (@list Z)) (digits: Z) (value: Z) (factor: Z) (output: (@list Z)) (v: Z) (i: Z) (carry: Z)  (PreH1 : (i < digits)) (PreH2 : (1 <= digits)) (PreH3 : (digits <= 4004)) (PreH4 : (1 <= factor)) (PreH5 : (factor <= 9999)) (PreH6 : (0 <= i)) (PreH7 : (i <= digits)) (PreH8 : (0 <= carry)) (PreH9 : (carry < factor)) (PreH10 : (DecimalRep digits input (decimal_value (input)) )) (PreH11 : (((decimal_value (input)) * factor ) < (Z.pow (10) (digits)))) (PreH12 : (DecimalRep digits output v )) (PreH13 : (((@sublist Z) (i) (digits) (output)) = ((@sublist Z) (i) (digits) (input)))) (PreH14 : (((decimal_value (((@sublist Z) (0) (i) (output)))) + ((Z.pow (10) (i)) * carry ) ) = (factor * (decimal_value (((@sublist Z) (0) (i) (input)))) ))),
  (IntArray.full value digits ((@replace_Znth Z) (i) (((((Znth i output 0) * factor ) + carry ) % ( 10 ) )) (output)) )
|--
  EX (output_2: (@list Z))  (v_2: Z) ,
  “ (1 <= digits) ”
  &&  “ (digits <= 4004) ”
  &&  “ (1 <= factor) ”
  &&  “ (factor <= 9999) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= digits) ”
  &&  “ (0 <= ((((Znth i output 0) * factor ) + carry ) ÷ 10 )) ”
  &&  “ (((((Znth i output 0) * factor ) + carry ) ÷ 10 ) < factor) ”
  &&  “ (DecimalRep digits input (decimal_value (input)) ) ”
  &&  “ (((decimal_value (input)) * factor ) < (Z.pow (10) (digits))) ”
  &&  “ (DecimalRep digits output_2 v_2 ) ”
  &&  “ (((@sublist Z) ((i + 1 )) (digits) (output_2)) = ((@sublist Z) ((i + 1 )) (digits) (input))) ”
  &&  “ (((decimal_value (((@sublist Z) (0) ((i + 1 )) (output_2)))) + ((Z.pow (10) ((i + 1 ))) * ((((Znth i output 0) * factor ) + carry ) ÷ 10 ) ) ) = (factor * (decimal_value (((@sublist Z) (0) ((i + 1 )) (input)))) )) ”
  &&  (IntArray.full value digits output_2 )
) \/
(
forall (input: (@list Z)) (digits: Z) (factor: Z) (output: (@list Z)) (v: Z) (i: Z) (carry: Z)  (PreH1 : (i < digits)) (PreH2 : (1 <= digits)) (PreH3 : (digits <= 4004)) (PreH4 : (1 <= factor)) (PreH5 : (factor <= 9999)) (PreH6 : (0 <= i)) (PreH7 : (i <= digits)) (PreH8 : (0 <= carry)) (PreH9 : (carry < factor)) (PreH10 : (DecimalRep digits input (decimal_value (input)) )) (PreH11 : (((decimal_value (input)) * factor ) < (Z.pow (10) (digits)))) (PreH12 : (DecimalRep digits output v )) (PreH13 : (((@sublist Z) (i) (digits) (output)) = ((@sublist Z) (i) (digits) (input)))) (PreH14 : (((decimal_value (((@sublist Z) (0) (i) (output)))) + ((Z.pow (10) (i)) * carry ) ) = (factor * (decimal_value (((@sublist Z) (0) (i) (input)))) ))),
  TT && emp 
|--
  EX (v_2: Z) ,
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= digits) ”
  &&  “ (0 <= ((((Znth i output 0) * factor ) + carry ) ÷ 10 )) ”
  &&  “ (((((Znth i output 0) * factor ) + carry ) ÷ 10 ) < factor) ”
  &&  “ (DecimalRep digits ((@replace_Znth Z) (i) (((((Znth i output 0) * factor ) + carry ) % ( 10 ) )) (output)) v_2 ) ”
  &&  “ (((@sublist Z) ((i + 1 )) (digits) (((@replace_Znth Z) (i) (((((Znth i output 0) * factor ) + carry ) % ( 10 ) )) (output)))) = ((@sublist Z) ((i + 1 )) (digits) (input))) ”
  &&  “ (((decimal_value (((@sublist Z) (0) ((i + 1 )) (((@replace_Znth Z) (i) (((((Znth i output 0) * factor ) + carry ) % ( 10 ) )) (output)))))) + ((Z.pow (10) ((i + 1 ))) * ((((Znth i output 0) * factor ) + carry ) ÷ 10 ) ) ) = (factor * (decimal_value (((@sublist Z) (0) ((i + 1 )) (input)))) )) ”
  &&  emp
).

Definition big_multiply_return_wit_1 :=
(
forall (input: (@list Z)) (digits: Z) (value: Z) (factor: Z) (output: (@list Z)) (v: Z) (i: Z) (carry: Z)  (PreH1 : (i >= digits)) (PreH2 : (1 <= digits)) (PreH3 : (digits <= 4004)) (PreH4 : (1 <= factor)) (PreH5 : (factor <= 9999)) (PreH6 : (0 <= i)) (PreH7 : (i <= digits)) (PreH8 : (0 <= carry)) (PreH9 : (carry < factor)) (PreH10 : (DecimalRep digits input (decimal_value (input)) )) (PreH11 : (((decimal_value (input)) * factor ) < (Z.pow (10) (digits)))) (PreH12 : (DecimalRep digits output v )) (PreH13 : (((@sublist Z) (i) (digits) (output)) = ((@sublist Z) (i) (digits) (input)))) (PreH14 : (((decimal_value (((@sublist Z) (0) (i) (output)))) + ((Z.pow (10) (i)) * carry ) ) = (factor * (decimal_value (((@sublist Z) (0) (i) (input)))) ))),
  (IntArray.full value digits output )
|--
  EX (output_2: (@list Z)) ,
  “ (DecimalRep digits input (decimal_value (input)) ) ”
  &&  “ (DecimalRep digits output_2 ((decimal_value (input)) * factor ) ) ”
  &&  (IntArray.full value digits output_2 )
) \/
(
forall (input: (@list Z)) (digits: Z) (factor: Z) (output: (@list Z)) (v: Z) (i: Z) (carry: Z)  (PreH1 : (i >= digits)) (PreH2 : (1 <= digits)) (PreH3 : (digits <= 4004)) (PreH4 : (1 <= factor)) (PreH5 : (factor <= 9999)) (PreH6 : (0 <= i)) (PreH7 : (i <= digits)) (PreH8 : (0 <= carry)) (PreH9 : (carry < factor)) (PreH10 : (DecimalRep digits input (decimal_value (input)) )) (PreH11 : (((decimal_value (input)) * factor ) < (Z.pow (10) (digits)))) (PreH12 : (DecimalRep digits output v )) (PreH13 : (((@sublist Z) (i) (digits) (output)) = ((@sublist Z) (i) (digits) (input)))) (PreH14 : (((decimal_value (((@sublist Z) (0) (i) (output)))) + ((Z.pow (10) (i)) * carry ) ) = (factor * (decimal_value (((@sublist Z) (0) (i) (input)))) ))),
  TT && emp 
|--
  “ (DecimalRep digits output ((decimal_value (input)) * factor ) ) ”
  &&  emp
).

Definition big_multiply_return_wit_1_split_goal_1 :=
forall (input: (@list Z)) (digits: Z) (factor: Z) (output: (@list Z)) (v: Z) (i: Z) (carry: Z)  (PreH1 : (i >= digits)) (PreH2 : (1 <= digits)) (PreH3 : (digits <= 4004)) (PreH4 : (1 <= factor)) (PreH5 : (factor <= 9999)) (PreH6 : (0 <= i)) (PreH7 : (i <= digits)) (PreH8 : (0 <= carry)) (PreH9 : (carry < factor)) (PreH10 : (DecimalRep digits input (decimal_value (input)) )) (PreH11 : (((decimal_value (input)) * factor ) < (Z.pow (10) (digits)))) (PreH12 : (DecimalRep digits output v )) (PreH13 : (((@sublist Z) (i) (digits) (output)) = ((@sublist Z) (i) (digits) (input)))) (PreH14 : (((decimal_value (((@sublist Z) (0) (i) (output)))) + ((Z.pow (10) (i)) * carry ) ) = (factor * (decimal_value (((@sublist Z) (0) (i) (input)))) ))),
  (DecimalRep digits output ((decimal_value (input)) * factor ) )
.

Definition big_multiply_partial_solve_wit_1 :=
forall (input: (@list Z)) (digits: Z) (value: Z) (factor: Z) (output: (@list Z)) (v: Z) (i: Z) (carry: Z)  (PreH1 : (i < digits)) (PreH2 : (1 <= digits)) (PreH3 : (digits <= 4004)) (PreH4 : (1 <= factor)) (PreH5 : (factor <= 9999)) (PreH6 : (0 <= i)) (PreH7 : (i <= digits)) (PreH8 : (0 <= carry)) (PreH9 : (carry < factor)) (PreH10 : (DecimalRep digits input (decimal_value (input)) )) (PreH11 : (((decimal_value (input)) * factor ) < (Z.pow (10) (digits)))) (PreH12 : (DecimalRep digits output v )) (PreH13 : (((@sublist Z) (i) (digits) (output)) = ((@sublist Z) (i) (digits) (input)))) (PreH14 : (((decimal_value (((@sublist Z) (0) (i) (output)))) + ((Z.pow (10) (i)) * carry ) ) = (factor * (decimal_value (((@sublist Z) (0) (i) (input)))) ))),
  (IntArray.full value digits output )
|--
  “ (i < digits) ”
  &&  “ (1 <= digits) ”
  &&  “ (digits <= 4004) ”
  &&  “ (1 <= factor) ”
  &&  “ (factor <= 9999) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= digits) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry < factor) ”
  &&  “ (DecimalRep digits input (decimal_value (input)) ) ”
  &&  “ (((decimal_value (input)) * factor ) < (Z.pow (10) (digits))) ”
  &&  “ (DecimalRep digits output v ) ”
  &&  “ (((@sublist Z) (i) (digits) (output)) = ((@sublist Z) (i) (digits) (input))) ”
  &&  “ (((decimal_value (((@sublist Z) (0) (i) (output)))) + ((Z.pow (10) (i)) * carry ) ) = (factor * (decimal_value (((@sublist Z) (0) (i) (input)))) )) ”
  &&  (((value + (i * sizeof(INT)))) # Int  |-> (Znth i output 0))
  **  (IntArray.missing_i value i 0 digits output )
.

Definition big_multiply_partial_solve_wit_2 :=
forall (input: (@list Z)) (digits: Z) (value: Z) (factor: Z) (output: (@list Z)) (v: Z) (i: Z) (carry: Z)  (PreH1 : (i < digits)) (PreH2 : (1 <= digits)) (PreH3 : (digits <= 4004)) (PreH4 : (1 <= factor)) (PreH5 : (factor <= 9999)) (PreH6 : (0 <= i)) (PreH7 : (i <= digits)) (PreH8 : (0 <= carry)) (PreH9 : (carry < factor)) (PreH10 : (DecimalRep digits input (decimal_value (input)) )) (PreH11 : (((decimal_value (input)) * factor ) < (Z.pow (10) (digits)))) (PreH12 : (DecimalRep digits output v )) (PreH13 : (((@sublist Z) (i) (digits) (output)) = ((@sublist Z) (i) (digits) (input)))) (PreH14 : (((decimal_value (((@sublist Z) (0) (i) (output)))) + ((Z.pow (10) (i)) * carry ) ) = (factor * (decimal_value (((@sublist Z) (0) (i) (input)))) ))),
  (IntArray.full value digits output )
|--
  “ (i < digits) ”
  &&  “ (1 <= digits) ”
  &&  “ (digits <= 4004) ”
  &&  “ (1 <= factor) ”
  &&  “ (factor <= 9999) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= digits) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry < factor) ”
  &&  “ (DecimalRep digits input (decimal_value (input)) ) ”
  &&  “ (((decimal_value (input)) * factor ) < (Z.pow (10) (digits))) ”
  &&  “ (DecimalRep digits output v ) ”
  &&  “ (((@sublist Z) (i) (digits) (output)) = ((@sublist Z) (i) (digits) (input))) ”
  &&  “ (((decimal_value (((@sublist Z) (0) (i) (output)))) + ((Z.pow (10) (i)) * carry ) ) = (factor * (decimal_value (((@sublist Z) (0) (i) (input)))) )) ”
  &&  (((value + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i value i 0 digits output )
.

(*----- Function big_divide -----*)

Definition big_divide_safety_wit_1 :=
forall (input: (@list Z)) (oldq: (@list Z)) (digits: Z) (value: Z) (divisor: Z) (quotient: Z)  (PreH1 : (1 <= digits)) (PreH2 : (digits <= 4004)) (PreH3 : (1 <= divisor)) (PreH4 : (divisor <= 9999)) (PreH5 : (DecimalRep digits input (decimal_value (input)) )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "value" ) )) # Ptr  |-> value)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
  **  ((( &( "quotient" ) )) # Ptr  |-> quotient)
  **  (IntArray.full value digits input )
  **  (IntArray.full quotient digits oldq )
|--
  “ ((digits - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (digits - 1 )) ”
.

Definition big_divide_safety_wit_2 :=
forall (input: (@list Z)) (oldq: (@list Z)) (digits: Z) (value: Z) (divisor: Z) (quotient: Z)  (PreH1 : (1 <= digits)) (PreH2 : (digits <= 4004)) (PreH3 : (1 <= divisor)) (PreH4 : (divisor <= 9999)) (PreH5 : (DecimalRep digits input (decimal_value (input)) )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "value" ) )) # Ptr  |-> value)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
  **  ((( &( "quotient" ) )) # Ptr  |-> quotient)
  **  (IntArray.full value digits input )
  **  (IntArray.full quotient digits oldq )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition big_divide_safety_wit_3 :=
forall (input: (@list Z)) (oldq: (@list Z)) (digits: Z) (value: Z) (divisor: Z) (quotient: Z)  (PreH1 : (1 <= digits)) (PreH2 : (digits <= 4004)) (PreH3 : (1 <= divisor)) (PreH4 : (divisor <= 9999)) (PreH5 : (DecimalRep digits input (decimal_value (input)) )),
  ((( &( "remainder" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> (digits - 1 ))
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "value" ) )) # Ptr  |-> value)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
  **  ((( &( "quotient" ) )) # Ptr  |-> quotient)
  **  (IntArray.full value digits input )
  **  (IntArray.full quotient digits oldq )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition big_divide_safety_wit_4 :=
forall (input: (@list Z)) (oldq: (@list Z)) (digits: Z) (value: Z) (divisor: Z) (quotient: Z) (high: (@list Z)) (q: Z) (i: Z) (remainder: Z)  (PreH1 : (1 <= digits)) (PreH2 : (digits <= 4004)) (PreH3 : (1 <= divisor)) (PreH4 : (divisor <= 9999)) (PreH5 : ((-1) <= i)) (PreH6 : (i < digits)) (PreH7 : (0 <= remainder)) (PreH8 : (remainder < divisor)) (PreH9 : (DecimalRep digits input (decimal_value (input)) )) (PreH10 : (DecimalRep ((digits - i ) - 1 ) high q )) (PreH11 : ((decimal_value (((@sublist Z) ((i + 1 )) (digits) (input)))) = ((divisor * q ) + remainder ))),
  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "value" ) )) # Ptr  |-> value)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
  **  ((( &( "quotient" ) )) # Ptr  |-> quotient)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "remainder" ) )) # Int  |-> remainder)
  **  (IntArray.full value digits input )
  **  (IntArray.seg quotient 0 (i + 1 ) ((@sublist Z) (0) ((i + 1 )) (oldq)) )
  **  (IntArray.seg quotient (i + 1 ) digits high )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition big_divide_safety_wit_5 :=
(
forall (input: (@list Z)) (oldq: (@list Z)) (digits: Z) (value: Z) (divisor: Z) (quotient: Z) (high: (@list Z)) (q: Z) (i: Z) (remainder: Z)  (PreH1 : (i >= 0)) (PreH2 : (1 <= digits)) (PreH3 : (digits <= 4004)) (PreH4 : (1 <= divisor)) (PreH5 : (divisor <= 9999)) (PreH6 : ((-1) <= i)) (PreH7 : (i < digits)) (PreH8 : (0 <= remainder)) (PreH9 : (remainder < divisor)) (PreH10 : (DecimalRep digits input (decimal_value (input)) )) (PreH11 : (DecimalRep ((digits - i ) - 1 ) high q )) (PreH12 : ((decimal_value (((@sublist Z) ((i + 1 )) (digits) (input)))) = ((divisor * q ) + remainder ))),
  (IntArray.full value digits input )
  **  ((( &( "current" ) )) # Int  |->_)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "value" ) )) # Ptr  |-> value)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
  **  ((( &( "quotient" ) )) # Ptr  |-> quotient)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "remainder" ) )) # Int  |-> remainder)
  **  (IntArray.seg quotient 0 (i + 1 ) ((@sublist Z) (0) ((i + 1 )) (oldq)) )
  **  (IntArray.seg quotient (i + 1 ) digits high )
|--
  “ (((remainder * 10 ) + (Znth i input 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((remainder * 10 ) + (Znth i input 0) )) ”
) \/
(
forall (input: (@list Z)) (oldq: (@list Z)) (digits: Z) (value: Z) (divisor: Z) (quotient: Z) (high: (@list Z)) (q: Z) (i: Z) (remainder: Z)  (PreH1 : (i >= 0)) (PreH2 : (1 <= digits)) (PreH3 : (digits <= 4004)) (PreH4 : (1 <= divisor)) (PreH5 : (divisor <= 9999)) (PreH6 : ((-1) <= i)) (PreH7 : (i < digits)) (PreH8 : (0 <= remainder)) (PreH9 : (remainder < divisor)) (PreH10 : (DecimalRep digits input (decimal_value (input)) )) (PreH11 : (DecimalRep ((digits - i ) - 1 ) high q )) (PreH12 : ((decimal_value (((@sublist Z) ((i + 1 )) (digits) (input)))) = ((divisor * q ) + remainder ))),
  (IntArray.full value digits input )
  **  ((( &( "current" ) )) # Int  |->_)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "value" ) )) # Ptr  |-> value)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
  **  ((( &( "quotient" ) )) # Ptr  |-> quotient)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "remainder" ) )) # Int  |-> remainder)
  **  (IntArray.seg quotient 0 (i + 1 ) ((@sublist Z) (0) ((i + 1 )) (oldq)) )
  **  (IntArray.seg quotient (i + 1 ) digits high )
|--
  “ (((remainder * 10 ) + (Znth i input 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((remainder * 10 ) + (Znth i input 0) )) ”
).

Definition big_divide_safety_wit_5_split_goal_1 :=
forall (input: (@list Z)) (oldq: (@list Z)) (digits: Z) (value: Z) (divisor: Z) (quotient: Z) (high: (@list Z)) (q: Z) (i: Z) (remainder: Z)  (PreH1 : (i >= 0)) (PreH2 : (1 <= digits)) (PreH3 : (digits <= 4004)) (PreH4 : (1 <= divisor)) (PreH5 : (divisor <= 9999)) (PreH6 : ((-1) <= i)) (PreH7 : (i < digits)) (PreH8 : (0 <= remainder)) (PreH9 : (remainder < divisor)) (PreH10 : (DecimalRep digits input (decimal_value (input)) )) (PreH11 : (DecimalRep ((digits - i ) - 1 ) high q )) (PreH12 : ((decimal_value (((@sublist Z) ((i + 1 )) (digits) (input)))) = ((divisor * q ) + remainder ))),
  (IntArray.full value digits input )
  **  ((( &( "current" ) )) # Int  |->_)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "value" ) )) # Ptr  |-> value)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
  **  ((( &( "quotient" ) )) # Ptr  |-> quotient)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "remainder" ) )) # Int  |-> remainder)
  **  (IntArray.seg quotient 0 (i + 1 ) ((@sublist Z) (0) ((i + 1 )) (oldq)) )
  **  (IntArray.seg quotient (i + 1 ) digits high )
|--
  “ (((remainder * 10 ) + (Znth i input 0) ) <= INT_MAX) ”
.

Definition big_divide_safety_wit_5_split_goal_2 :=
forall (input: (@list Z)) (oldq: (@list Z)) (digits: Z) (value: Z) (divisor: Z) (quotient: Z) (high: (@list Z)) (q: Z) (i: Z) (remainder: Z)  (PreH1 : (i >= 0)) (PreH2 : (1 <= digits)) (PreH3 : (digits <= 4004)) (PreH4 : (1 <= divisor)) (PreH5 : (divisor <= 9999)) (PreH6 : ((-1) <= i)) (PreH7 : (i < digits)) (PreH8 : (0 <= remainder)) (PreH9 : (remainder < divisor)) (PreH10 : (DecimalRep digits input (decimal_value (input)) )) (PreH11 : (DecimalRep ((digits - i ) - 1 ) high q )) (PreH12 : ((decimal_value (((@sublist Z) ((i + 1 )) (digits) (input)))) = ((divisor * q ) + remainder ))),
  (IntArray.full value digits input )
  **  ((( &( "current" ) )) # Int  |->_)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "value" ) )) # Ptr  |-> value)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
  **  ((( &( "quotient" ) )) # Ptr  |-> quotient)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "remainder" ) )) # Int  |-> remainder)
  **  (IntArray.seg quotient 0 (i + 1 ) ((@sublist Z) (0) ((i + 1 )) (oldq)) )
  **  (IntArray.seg quotient (i + 1 ) digits high )
|--
  “ ((INT_MIN) <= ((remainder * 10 ) + (Znth i input 0) )) ”
.

Definition big_divide_safety_wit_6 :=
forall (input: (@list Z)) (oldq: (@list Z)) (digits: Z) (value: Z) (divisor: Z) (quotient: Z) (high: (@list Z)) (q: Z) (i: Z) (remainder: Z)  (PreH1 : (i >= 0)) (PreH2 : (1 <= digits)) (PreH3 : (digits <= 4004)) (PreH4 : (1 <= divisor)) (PreH5 : (divisor <= 9999)) (PreH6 : ((-1) <= i)) (PreH7 : (i < digits)) (PreH8 : (0 <= remainder)) (PreH9 : (remainder < divisor)) (PreH10 : (DecimalRep digits input (decimal_value (input)) )) (PreH11 : (DecimalRep ((digits - i ) - 1 ) high q )) (PreH12 : ((decimal_value (((@sublist Z) ((i + 1 )) (digits) (input)))) = ((divisor * q ) + remainder ))),
  ((( &( "current" ) )) # Int  |->_)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "value" ) )) # Ptr  |-> value)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
  **  ((( &( "quotient" ) )) # Ptr  |-> quotient)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "remainder" ) )) # Int  |-> remainder)
  **  (IntArray.full value digits input )
  **  (IntArray.seg quotient 0 (i + 1 ) ((@sublist Z) (0) ((i + 1 )) (oldq)) )
  **  (IntArray.seg quotient (i + 1 ) digits high )
|--
  “ ((remainder * 10 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (remainder * 10 )) ”
.

Definition big_divide_safety_wit_7 :=
forall (input: (@list Z)) (oldq: (@list Z)) (digits: Z) (value: Z) (divisor: Z) (quotient: Z) (high: (@list Z)) (q: Z) (i: Z) (remainder: Z)  (PreH1 : (i >= 0)) (PreH2 : (1 <= digits)) (PreH3 : (digits <= 4004)) (PreH4 : (1 <= divisor)) (PreH5 : (divisor <= 9999)) (PreH6 : ((-1) <= i)) (PreH7 : (i < digits)) (PreH8 : (0 <= remainder)) (PreH9 : (remainder < divisor)) (PreH10 : (DecimalRep digits input (decimal_value (input)) )) (PreH11 : (DecimalRep ((digits - i ) - 1 ) high q )) (PreH12 : ((decimal_value (((@sublist Z) ((i + 1 )) (digits) (input)))) = ((divisor * q ) + remainder ))),
  ((( &( "current" ) )) # Int  |->_)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "value" ) )) # Ptr  |-> value)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
  **  ((( &( "quotient" ) )) # Ptr  |-> quotient)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "remainder" ) )) # Int  |-> remainder)
  **  (IntArray.full value digits input )
  **  (IntArray.seg quotient 0 (i + 1 ) ((@sublist Z) (0) ((i + 1 )) (oldq)) )
  **  (IntArray.seg quotient (i + 1 ) digits high )
|--
  “ (10 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10) ”
.

Definition big_divide_safety_wit_8 :=
forall (input: (@list Z)) (oldq: (@list Z)) (digits: Z) (value: Z) (divisor: Z) (quotient: Z) (high: (@list Z)) (q: Z) (i: Z) (remainder: Z)  (PreH1 : (i >= 0)) (PreH2 : (1 <= digits)) (PreH3 : (digits <= 4004)) (PreH4 : (1 <= divisor)) (PreH5 : (divisor <= 9999)) (PreH6 : ((-1) <= i)) (PreH7 : (i < digits)) (PreH8 : (0 <= remainder)) (PreH9 : (remainder < divisor)) (PreH10 : (DecimalRep digits input (decimal_value (input)) )) (PreH11 : (DecimalRep ((digits - i ) - 1 ) high q )) (PreH12 : ((decimal_value (((@sublist Z) ((i + 1 )) (digits) (input)))) = ((divisor * q ) + remainder ))),
  (IntArray.full value digits input )
  **  ((( &( "current" ) )) # Int  |-> ((remainder * 10 ) + (Znth i input 0) ))
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "value" ) )) # Ptr  |-> value)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
  **  ((( &( "quotient" ) )) # Ptr  |-> quotient)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "remainder" ) )) # Int  |-> remainder)
  **  (IntArray.seg quotient 0 (i + 1 ) ((@sublist Z) (0) ((i + 1 )) (oldq)) )
  **  (IntArray.seg quotient (i + 1 ) digits high )
|--
  “ ((((remainder * 10 ) + (Znth i input 0) ) <> (INT_MIN)) \/ (divisor <> (-1))) ”
  &&  “ (divisor <> 0) ”
.

Definition big_divide_safety_wit_9 :=
forall (input: (@list Z)) (oldq: (@list Z)) (digits: Z) (value: Z) (divisor: Z) (quotient: Z) (high: (@list Z)) (q: Z) (i: Z) (remainder: Z)  (PreH1 : (i >= 0)) (PreH2 : (1 <= digits)) (PreH3 : (digits <= 4004)) (PreH4 : (1 <= divisor)) (PreH5 : (divisor <= 9999)) (PreH6 : ((-1) <= i)) (PreH7 : (i < digits)) (PreH8 : (0 <= remainder)) (PreH9 : (remainder < divisor)) (PreH10 : (DecimalRep digits input (decimal_value (input)) )) (PreH11 : (DecimalRep ((digits - i ) - 1 ) high q )) (PreH12 : ((decimal_value (((@sublist Z) ((i + 1 )) (digits) (input)))) = ((divisor * q ) + remainder ))),
  (IntArray.full quotient (i + 1 ) ((@replace_Znth Z) (i) ((((remainder * 10 ) + (Znth i input 0) ) ÷ divisor )) (((@sublist Z) (0) ((i + 1 )) (oldq)))) )
  **  (IntArray.full value digits input )
  **  ((( &( "current" ) )) # Int  |-> ((remainder * 10 ) + (Znth i input 0) ))
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "value" ) )) # Ptr  |-> value)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
  **  ((( &( "quotient" ) )) # Ptr  |-> quotient)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "remainder" ) )) # Int  |-> remainder)
  **  (IntArray.seg quotient (i + 1 ) digits high )
|--
  “ ((((remainder * 10 ) + (Znth i input 0) ) <> (INT_MIN)) \/ (divisor <> (-1))) ”
  &&  “ (divisor <> 0) ”
.

Definition big_divide_safety_wit_10 :=
forall (input: (@list Z)) (oldq: (@list Z)) (digits: Z) (value: Z) (divisor: Z) (quotient: Z) (high: (@list Z)) (q: Z) (i: Z) (remainder: Z)  (PreH1 : (i >= 0)) (PreH2 : (1 <= digits)) (PreH3 : (digits <= 4004)) (PreH4 : (1 <= divisor)) (PreH5 : (divisor <= 9999)) (PreH6 : ((-1) <= i)) (PreH7 : (i < digits)) (PreH8 : (0 <= remainder)) (PreH9 : (remainder < divisor)) (PreH10 : (DecimalRep digits input (decimal_value (input)) )) (PreH11 : (DecimalRep ((digits - i ) - 1 ) high q )) (PreH12 : ((decimal_value (((@sublist Z) ((i + 1 )) (digits) (input)))) = ((divisor * q ) + remainder ))),
  (IntArray.full quotient (i + 1 ) ((@replace_Znth Z) (i) ((((remainder * 10 ) + (Znth i input 0) ) ÷ divisor )) (((@sublist Z) (0) ((i + 1 )) (oldq)))) )
  **  (IntArray.full value digits input )
  **  ((( &( "current" ) )) # Int  |-> ((remainder * 10 ) + (Znth i input 0) ))
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "value" ) )) # Ptr  |-> value)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
  **  ((( &( "quotient" ) )) # Ptr  |-> quotient)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "remainder" ) )) # Int  |-> (((remainder * 10 ) + (Znth i input 0) ) % ( divisor ) ))
  **  (IntArray.seg quotient (i + 1 ) digits high )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition big_divide_safety_wit_11 :=
forall (input: (@list Z)) (oldq: (@list Z)) (digits: Z) (value: Z) (divisor: Z) (quotient: Z) (high: (@list Z)) (q: Z) (i: Z) (remainder: Z)  (PreH1 : (i >= 0)) (PreH2 : (1 <= digits)) (PreH3 : (digits <= 4004)) (PreH4 : (1 <= divisor)) (PreH5 : (divisor <= 9999)) (PreH6 : ((-1) <= i)) (PreH7 : (i < digits)) (PreH8 : (0 <= remainder)) (PreH9 : (remainder < divisor)) (PreH10 : (DecimalRep digits input (decimal_value (input)) )) (PreH11 : (DecimalRep ((digits - i ) - 1 ) high q )) (PreH12 : ((decimal_value (((@sublist Z) ((i + 1 )) (digits) (input)))) = ((divisor * q ) + remainder ))),
  (IntArray.full quotient (i + 1 ) ((@replace_Znth Z) (i) ((((remainder * 10 ) + (Znth i input 0) ) ÷ divisor )) (((@sublist Z) (0) ((i + 1 )) (oldq)))) )
  **  (IntArray.full value digits input )
  **  ((( &( "current" ) )) # Int  |-> ((remainder * 10 ) + (Znth i input 0) ))
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "value" ) )) # Ptr  |-> value)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
  **  ((( &( "quotient" ) )) # Ptr  |-> quotient)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "remainder" ) )) # Int  |-> (((remainder * 10 ) + (Znth i input 0) ) % ( divisor ) ))
  **  (IntArray.seg quotient (i + 1 ) digits high )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition big_divide_entail_wit_1 :=
(
forall (input: (@list Z)) (oldq: (@list Z)) (digits: Z) (value: Z) (divisor: Z) (quotient: Z)  (PreH1 : (1 <= digits)) (PreH2 : (digits <= 4004)) (PreH3 : (1 <= divisor)) (PreH4 : (divisor <= 9999)) (PreH5 : (DecimalRep digits input (decimal_value (input)) )),
  (IntArray.full value digits input )
  **  (IntArray.full quotient digits oldq )
|--
  EX (high: (@list Z))  (q: Z) ,
  “ (1 <= digits) ”
  &&  “ (digits <= 4004) ”
  &&  “ (1 <= divisor) ”
  &&  “ (divisor <= 9999) ”
  &&  “ ((-1) <= (digits - 1 )) ”
  &&  “ ((digits - 1 ) < digits) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < divisor) ”
  &&  “ (DecimalRep digits input (decimal_value (input)) ) ”
  &&  “ (DecimalRep ((digits - (digits - 1 ) ) - 1 ) high q ) ”
  &&  “ ((decimal_value (((@sublist Z) (((digits - 1 ) + 1 )) (digits) (input)))) = ((divisor * q ) + 0 )) ”
  &&  (IntArray.full value digits input )
  **  (IntArray.seg quotient 0 ((digits - 1 ) + 1 ) ((@sublist Z) (0) (((digits - 1 ) + 1 )) (oldq)) )
  **  (IntArray.seg quotient ((digits - 1 ) + 1 ) digits high )
) \/
(
forall (input: (@list Z)) (oldq: (@list Z)) (digits: Z) (divisor: Z) (quotient: Z)  (PreH1 : (1 <= digits)) (PreH2 : (digits <= 4004)) (PreH3 : (1 <= divisor)) (PreH4 : (divisor <= 9999)) (PreH5 : (DecimalRep digits input (decimal_value (input)) )),
  (IntArray.full quotient digits oldq )
|--
  EX (high: (@list Z))  (q: Z) ,
  “ (1 <= digits) ”
  &&  “ (digits <= 4004) ”
  &&  “ (1 <= divisor) ”
  &&  “ (divisor <= 9999) ”
  &&  “ ((-1) <= (digits - 1 )) ”
  &&  “ ((digits - 1 ) < digits) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < divisor) ”
  &&  “ (DecimalRep digits input (decimal_value (input)) ) ”
  &&  “ (DecimalRep ((digits - (digits - 1 ) ) - 1 ) high q ) ”
  &&  “ ((decimal_value (((@sublist Z) (((digits - 1 ) + 1 )) (digits) (input)))) = ((divisor * q ) + 0 )) ”
  &&  (IntArray.seg quotient 0 ((digits - 1 ) + 1 ) ((@sublist Z) (0) (((digits - 1 ) + 1 )) (oldq)) )
  **  (IntArray.seg quotient ((digits - 1 ) + 1 ) digits high )
).

Definition big_divide_entail_wit_2 :=
(
forall (input: (@list Z)) (oldq: (@list Z)) (digits: Z) (value: Z) (divisor: Z) (quotient: Z) (high: (@list Z)) (q: Z) (i: Z) (remainder: Z)  (PreH1 : (i >= 0)) (PreH2 : (1 <= digits)) (PreH3 : (digits <= 4004)) (PreH4 : (1 <= divisor)) (PreH5 : (divisor <= 9999)) (PreH6 : ((-1) <= i)) (PreH7 : (i < digits)) (PreH8 : (0 <= remainder)) (PreH9 : (remainder < divisor)) (PreH10 : (DecimalRep digits input (decimal_value (input)) )) (PreH11 : (DecimalRep ((digits - i ) - 1 ) high q )) (PreH12 : ((decimal_value (((@sublist Z) ((i + 1 )) (digits) (input)))) = ((divisor * q ) + remainder ))),
  (IntArray.full quotient (i + 1 ) ((@replace_Znth Z) (i) ((((remainder * 10 ) + (Znth i input 0) ) ÷ divisor )) (((@sublist Z) (0) ((i + 1 )) (oldq)))) )
  **  (IntArray.full value digits input )
  **  (IntArray.seg quotient (i + 1 ) digits high )
|--
  EX (high_2: (@list Z))  (q_2: Z) ,
  “ (1 <= digits) ”
  &&  “ (digits <= 4004) ”
  &&  “ (1 <= divisor) ”
  &&  “ (divisor <= 9999) ”
  &&  “ ((-1) <= (i - 1 )) ”
  &&  “ ((i - 1 ) < digits) ”
  &&  “ (0 <= (((remainder * 10 ) + (Znth i input 0) ) % ( divisor ) )) ”
  &&  “ ((((remainder * 10 ) + (Znth i input 0) ) % ( divisor ) ) < divisor) ”
  &&  “ (DecimalRep digits input (decimal_value (input)) ) ”
  &&  “ (DecimalRep ((digits - (i - 1 ) ) - 1 ) high_2 q_2 ) ”
  &&  “ ((decimal_value (((@sublist Z) (((i - 1 ) + 1 )) (digits) (input)))) = ((divisor * q_2 ) + (((remainder * 10 ) + (Znth i input 0) ) % ( divisor ) ) )) ”
  &&  (IntArray.full value digits input )
  **  (IntArray.seg quotient 0 ((i - 1 ) + 1 ) ((@sublist Z) (0) (((i - 1 ) + 1 )) (oldq)) )
  **  (IntArray.seg quotient ((i - 1 ) + 1 ) digits high_2 )
) \/
(
forall (input: (@list Z)) (oldq: (@list Z)) (digits: Z) (divisor: Z) (quotient: Z) (high: (@list Z)) (q: Z) (i: Z) (remainder: Z)  (PreH1 : (i >= 0)) (PreH2 : (1 <= digits)) (PreH3 : (digits <= 4004)) (PreH4 : (1 <= divisor)) (PreH5 : (divisor <= 9999)) (PreH6 : ((-1) <= i)) (PreH7 : (i < digits)) (PreH8 : (0 <= remainder)) (PreH9 : (remainder < divisor)) (PreH10 : (DecimalRep digits input (decimal_value (input)) )) (PreH11 : (DecimalRep ((digits - i ) - 1 ) high q )) (PreH12 : ((decimal_value (((@sublist Z) ((i + 1 )) (digits) (input)))) = ((divisor * q ) + remainder ))),
  (IntArray.full quotient (i + 1 ) ((@replace_Znth Z) (i) ((((remainder * 10 ) + (Znth i input 0) ) ÷ divisor )) (((@sublist Z) (0) ((i + 1 )) (oldq)))) )
  **  (IntArray.seg quotient (i + 1 ) digits high )
|--
  EX (high_2: (@list Z))  (q_2: Z) ,
  “ (1 <= digits) ”
  &&  “ (digits <= 4004) ”
  &&  “ (1 <= divisor) ”
  &&  “ (divisor <= 9999) ”
  &&  “ ((-1) <= (i - 1 )) ”
  &&  “ ((i - 1 ) < digits) ”
  &&  “ (0 <= (((remainder * 10 ) + (Znth i input 0) ) % ( divisor ) )) ”
  &&  “ ((((remainder * 10 ) + (Znth i input 0) ) % ( divisor ) ) < divisor) ”
  &&  “ (DecimalRep digits input (decimal_value (input)) ) ”
  &&  “ (DecimalRep ((digits - (i - 1 ) ) - 1 ) high_2 q_2 ) ”
  &&  “ ((decimal_value (((@sublist Z) (((i - 1 ) + 1 )) (digits) (input)))) = ((divisor * q_2 ) + (((remainder * 10 ) + (Znth i input 0) ) % ( divisor ) ) )) ”
  &&  (IntArray.seg quotient 0 ((i - 1 ) + 1 ) ((@sublist Z) (0) (((i - 1 ) + 1 )) (oldq)) )
  **  (IntArray.seg quotient ((i - 1 ) + 1 ) digits high_2 )
).

Definition big_divide_return_wit_1 :=
(
forall (input: (@list Z)) (oldq: (@list Z)) (digits: Z) (value: Z) (divisor: Z) (quotient: Z) (high: (@list Z)) (q: Z) (i: Z) (remainder: Z)  (PreH1 : (i < 0)) (PreH2 : (1 <= digits)) (PreH3 : (digits <= 4004)) (PreH4 : (1 <= divisor)) (PreH5 : (divisor <= 9999)) (PreH6 : ((-1) <= i)) (PreH7 : (i < digits)) (PreH8 : (0 <= remainder)) (PreH9 : (remainder < divisor)) (PreH10 : (DecimalRep digits input (decimal_value (input)) )) (PreH11 : (DecimalRep ((digits - i ) - 1 ) high q )) (PreH12 : ((decimal_value (((@sublist Z) ((i + 1 )) (digits) (input)))) = ((divisor * q ) + remainder ))),
  (IntArray.full value digits input )
  **  (IntArray.seg quotient 0 (i + 1 ) ((@sublist Z) (0) ((i + 1 )) (oldq)) )
  **  (IntArray.seg quotient (i + 1 ) digits high )
|--
  EX (output: (@list Z)) ,
  “ (DecimalRep digits input (decimal_value (input)) ) ”
  &&  “ (DecimalRep digits output ((decimal_value (input)) ÷ divisor ) ) ”
  &&  (IntArray.full value digits input )
  **  (IntArray.full quotient digits output )
) \/
(
forall (input: (@list Z)) (oldq: (@list Z)) (digits: Z) (divisor: Z) (quotient: Z) (high: (@list Z)) (q: Z) (i: Z) (remainder: Z)  (PreH1 : (i < 0)) (PreH2 : (1 <= digits)) (PreH3 : (digits <= 4004)) (PreH4 : (1 <= divisor)) (PreH5 : (divisor <= 9999)) (PreH6 : ((-1) <= i)) (PreH7 : (i < digits)) (PreH8 : (0 <= remainder)) (PreH9 : (remainder < divisor)) (PreH10 : (DecimalRep digits input (decimal_value (input)) )) (PreH11 : (DecimalRep ((digits - i ) - 1 ) high q )) (PreH12 : ((decimal_value (((@sublist Z) ((i + 1 )) (digits) (input)))) = ((divisor * q ) + remainder ))),
  (IntArray.seg quotient 0 (i + 1 ) ((@sublist Z) (0) ((i + 1 )) (oldq)) )
  **  (IntArray.seg quotient (i + 1 ) digits high )
|--
  EX (output: (@list Z)) ,
  “ (DecimalRep digits input (decimal_value (input)) ) ”
  &&  “ (DecimalRep digits output ((decimal_value (input)) ÷ divisor ) ) ”
  &&  (IntArray.full quotient digits output )
).

Definition big_divide_partial_solve_wit_1 :=
forall (input: (@list Z)) (oldq: (@list Z)) (digits: Z) (value: Z) (divisor: Z) (quotient: Z) (high: (@list Z)) (q: Z) (i: Z) (remainder: Z)  (PreH1 : (i >= 0)) (PreH2 : (1 <= digits)) (PreH3 : (digits <= 4004)) (PreH4 : (1 <= divisor)) (PreH5 : (divisor <= 9999)) (PreH6 : ((-1) <= i)) (PreH7 : (i < digits)) (PreH8 : (0 <= remainder)) (PreH9 : (remainder < divisor)) (PreH10 : (DecimalRep digits input (decimal_value (input)) )) (PreH11 : (DecimalRep ((digits - i ) - 1 ) high q )) (PreH12 : ((decimal_value (((@sublist Z) ((i + 1 )) (digits) (input)))) = ((divisor * q ) + remainder ))),
  (IntArray.full value digits input )
  **  (IntArray.seg quotient 0 (i + 1 ) ((@sublist Z) (0) ((i + 1 )) (oldq)) )
  **  (IntArray.seg quotient (i + 1 ) digits high )
|--
  “ (i >= 0) ”
  &&  “ (1 <= digits) ”
  &&  “ (digits <= 4004) ”
  &&  “ (1 <= divisor) ”
  &&  “ (divisor <= 9999) ”
  &&  “ ((-1) <= i) ”
  &&  “ (i < digits) ”
  &&  “ (0 <= remainder) ”
  &&  “ (remainder < divisor) ”
  &&  “ (DecimalRep digits input (decimal_value (input)) ) ”
  &&  “ (DecimalRep ((digits - i ) - 1 ) high q ) ”
  &&  “ ((decimal_value (((@sublist Z) ((i + 1 )) (digits) (input)))) = ((divisor * q ) + remainder )) ”
  &&  (((value + (i * sizeof(INT)))) # Int  |-> (Znth i input 0))
  **  (IntArray.missing_i value i 0 digits input )
  **  (IntArray.seg quotient 0 (i + 1 ) ((@sublist Z) (0) ((i + 1 )) (oldq)) )
  **  (IntArray.seg quotient (i + 1 ) digits high )
.

Definition big_divide_partial_solve_wit_2 :=
forall (input: (@list Z)) (oldq: (@list Z)) (digits: Z) (value: Z) (divisor: Z) (quotient: Z) (high: (@list Z)) (q: Z) (i: Z) (remainder: Z)  (PreH1 : (i >= 0)) (PreH2 : (1 <= digits)) (PreH3 : (digits <= 4004)) (PreH4 : (1 <= divisor)) (PreH5 : (divisor <= 9999)) (PreH6 : ((-1) <= i)) (PreH7 : (i < digits)) (PreH8 : (0 <= remainder)) (PreH9 : (remainder < divisor)) (PreH10 : (DecimalRep digits input (decimal_value (input)) )) (PreH11 : (DecimalRep ((digits - i ) - 1 ) high q )) (PreH12 : ((decimal_value (((@sublist Z) ((i + 1 )) (digits) (input)))) = ((divisor * q ) + remainder ))),
  (IntArray.full value digits input )
  **  (IntArray.seg quotient 0 (i + 1 ) ((@sublist Z) (0) ((i + 1 )) (oldq)) )
  **  (IntArray.seg quotient (i + 1 ) digits high )
|--
  “ (i >= 0) ”
  &&  “ (1 <= digits) ”
  &&  “ (digits <= 4004) ”
  &&  “ (1 <= divisor) ”
  &&  “ (divisor <= 9999) ”
  &&  “ ((-1) <= i) ”
  &&  “ (i < digits) ”
  &&  “ (0 <= remainder) ”
  &&  “ (remainder < divisor) ”
  &&  “ (DecimalRep digits input (decimal_value (input)) ) ”
  &&  “ (DecimalRep ((digits - i ) - 1 ) high q ) ”
  &&  “ ((decimal_value (((@sublist Z) ((i + 1 )) (digits) (input)))) = ((divisor * q ) + remainder )) ”
  &&  (((quotient + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i quotient i 0 (i + 1 ) ((@sublist Z) (0) ((i + 1 )) (oldq)) )
  **  (IntArray.full value digits input )
  **  (IntArray.seg quotient (i + 1 ) digits high )
.

(*----- Function big_update_max -----*)

Definition big_update_max_safety_wit_1 :=
forall (c: (@list Z)) (b: (@list Z)) (digits: Z) (candidate: Z) (best: Z)  (PreH1 : (1 <= digits)) (PreH2 : (digits <= 4004)) (PreH3 : (DecimalRep digits c (decimal_value (c)) )) (PreH4 : (DecimalRep digits b (decimal_value (b)) )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  (IntArray.full candidate digits c )
  **  (IntArray.full best digits b )
|--
  “ ((digits - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (digits - 1 )) ”
.

Definition big_update_max_safety_wit_2 :=
forall (c: (@list Z)) (b: (@list Z)) (digits: Z) (candidate: Z) (best: Z)  (PreH1 : (1 <= digits)) (PreH2 : (digits <= 4004)) (PreH3 : (DecimalRep digits c (decimal_value (c)) )) (PreH4 : (DecimalRep digits b (decimal_value (b)) )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  (IntArray.full candidate digits c )
  **  (IntArray.full best digits b )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition big_update_max_safety_wit_3 :=
forall (c: (@list Z)) (b: (@list Z)) (digits: Z) (candidate: Z) (best: Z) (i: Z)  (PreH1 : (1 <= digits)) (PreH2 : (digits <= 4004)) (PreH3 : ((-1) <= i)) (PreH4 : (i < digits)) (PreH5 : (DecimalRep digits c (decimal_value (c)) )) (PreH6 : (DecimalRep digits b (decimal_value (b)) )) (PreH7 : (((@sublist Z) ((i + 1 )) (digits) (c)) = ((@sublist Z) ((i + 1 )) (digits) (b)))),
  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full candidate digits c )
  **  (IntArray.full best digits b )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition big_update_max_safety_wit_4 :=
forall (c: (@list Z)) (b: (@list Z)) (digits: Z) (candidate: Z) (best: Z) (i: Z)  (PreH1 : ((Znth i c 0) = (Znth i b 0))) (PreH2 : (i >= 0)) (PreH3 : (1 <= digits)) (PreH4 : (digits <= 4004)) (PreH5 : ((-1) <= i)) (PreH6 : (i < digits)) (PreH7 : (DecimalRep digits c (decimal_value (c)) )) (PreH8 : (DecimalRep digits b (decimal_value (b)) )) (PreH9 : (((@sublist Z) ((i + 1 )) (digits) (c)) = ((@sublist Z) ((i + 1 )) (digits) (b)))),
  (IntArray.full best digits b )
  **  (IntArray.full candidate digits c )
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition big_update_max_safety_wit_5 :=
forall (c: (@list Z)) (b: (@list Z)) (digits: Z) (candidate: Z) (best: Z) (i: Z)  (PreH1 : ((Znth i c 0) = (Znth i b 0))) (PreH2 : (i >= 0)) (PreH3 : (1 <= digits)) (PreH4 : (digits <= 4004)) (PreH5 : ((-1) <= i)) (PreH6 : (i < digits)) (PreH7 : (DecimalRep digits c (decimal_value (c)) )) (PreH8 : (DecimalRep digits b (decimal_value (b)) )) (PreH9 : (((@sublist Z) ((i + 1 )) (digits) (c)) = ((@sublist Z) ((i + 1 )) (digits) (b)))),
  (IntArray.full best digits b )
  **  (IntArray.full candidate digits c )
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition big_update_max_safety_wit_6 :=
forall (c: (@list Z)) (b: (@list Z)) (digits: Z) (candidate: Z) (best: Z) (i: Z)  (PreH1 : (i < 0)) (PreH2 : (1 <= digits)) (PreH3 : (digits <= 4004)) (PreH4 : ((-1) <= i)) (PreH5 : (i < digits)) (PreH6 : (DecimalRep digits c (decimal_value (c)) )) (PreH7 : (DecimalRep digits b (decimal_value (b)) )) (PreH8 : (((@sublist Z) ((i + 1 )) (digits) (c)) = ((@sublist Z) ((i + 1 )) (digits) (b)))),
  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full candidate digits c )
  **  (IntArray.full best digits b )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition big_update_max_safety_wit_7 :=
forall (c: (@list Z)) (b: (@list Z)) (digits: Z) (candidate: Z) (best: Z) (i: Z)  (PreH1 : ((Znth i c 0) <> (Znth i b 0))) (PreH2 : (i >= 0)) (PreH3 : (1 <= digits)) (PreH4 : (digits <= 4004)) (PreH5 : ((-1) <= i)) (PreH6 : (i < digits)) (PreH7 : (DecimalRep digits c (decimal_value (c)) )) (PreH8 : (DecimalRep digits b (decimal_value (b)) )) (PreH9 : (((@sublist Z) ((i + 1 )) (digits) (c)) = ((@sublist Z) ((i + 1 )) (digits) (b)))),
  (IntArray.full best digits b )
  **  (IntArray.full candidate digits c )
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition big_update_max_safety_wit_8 :=
forall (c: (@list Z)) (b: (@list Z)) (digits: Z) (candidate: Z) (best: Z) (i: Z)  (PreH1 : (i >= 0)) (PreH2 : (i < 0)) (PreH3 : (1 <= digits)) (PreH4 : (digits <= 4004)) (PreH5 : ((-1) <= i)) (PreH6 : (i < digits)) (PreH7 : (DecimalRep digits c (decimal_value (c)) )) (PreH8 : (DecimalRep digits b (decimal_value (b)) )) (PreH9 : (((@sublist Z) ((i + 1 )) (digits) (c)) = ((@sublist Z) ((i + 1 )) (digits) (b)))),
  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full candidate digits c )
  **  (IntArray.full best digits b )
|--
  “ False ”
.

Definition big_update_max_safety_wit_9 :=
forall (c: (@list Z)) (b: (@list Z)) (digits: Z) (candidate: Z) (best: Z) (i: Z)  (PreH1 : (i < 0)) (PreH2 : ((Znth i c 0) <> (Znth i b 0))) (PreH3 : (i >= 0)) (PreH4 : (1 <= digits)) (PreH5 : (digits <= 4004)) (PreH6 : ((-1) <= i)) (PreH7 : (i < digits)) (PreH8 : (DecimalRep digits c (decimal_value (c)) )) (PreH9 : (DecimalRep digits b (decimal_value (b)) )) (PreH10 : (((@sublist Z) ((i + 1 )) (digits) (c)) = ((@sublist Z) ((i + 1 )) (digits) (b)))),
  (IntArray.full best digits b )
  **  (IntArray.full candidate digits c )
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ False ”
.

Definition big_update_max_safety_wit_10 :=
forall (c: (@list Z)) (b: (@list Z)) (digits: Z) (candidate: Z) (best: Z) (i: Z)  (PreH1 : ((Znth i c 0) > (Znth i b 0))) (PreH2 : (i >= 0)) (PreH3 : ((Znth i c 0) <> (Znth i b 0))) (PreH4 : (i >= 0)) (PreH5 : (1 <= digits)) (PreH6 : (digits <= 4004)) (PreH7 : ((-1) <= i)) (PreH8 : (i < digits)) (PreH9 : (DecimalRep digits c (decimal_value (c)) )) (PreH10 : (DecimalRep digits b (decimal_value (b)) )) (PreH11 : (((@sublist Z) ((i + 1 )) (digits) (c)) = ((@sublist Z) ((i + 1 )) (digits) (b)))),
  ((( &( "j" ) )) # Int  |->_)
  **  (IntArray.full best digits b )
  **  (IntArray.full candidate digits c )
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition big_update_max_safety_wit_11 :=
forall (c: (@list Z)) (b: (@list Z)) (digits: Z) (candidate: Z) (best: Z) (i: Z) (j: Z)  (PreH1 : (j < digits)) (PreH2 : (1 <= digits)) (PreH3 : (digits <= 4004)) (PreH4 : (0 <= i)) (PreH5 : (i < digits)) (PreH6 : (0 <= j)) (PreH7 : (j <= digits)) (PreH8 : (DecimalRep digits c (decimal_value (c)) )) (PreH9 : (DecimalRep digits b (decimal_value (b)) )) (PreH10 : (((@sublist Z) ((i + 1 )) (digits) (c)) = ((@sublist Z) ((i + 1 )) (digits) (b)))) (PreH11 : (((@Znth Z) (i) (c) (0)) > ((@Znth Z) (i) (b) (0)))),
  (IntArray.full best digits ((@replace_Znth Z) (j) ((Znth j c 0)) (((@app Z) (((@sublist Z) (0) (j) (c))) (((@sublist Z) (j) (digits) (b)))))) )
  **  (IntArray.full candidate digits c )
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition big_update_max_safety_wit_12 :=
forall (c: (@list Z)) (b: (@list Z)) (digits: Z) (candidate: Z) (best: Z) (i: Z) (j: Z)  (PreH1 : (j < digits)) (PreH2 : (1 <= digits)) (PreH3 : (digits <= 4004)) (PreH4 : (0 <= i)) (PreH5 : (i < digits)) (PreH6 : (0 <= j)) (PreH7 : (j <= digits)) (PreH8 : (DecimalRep digits c (decimal_value (c)) )) (PreH9 : (DecimalRep digits b (decimal_value (b)) )) (PreH10 : (((@sublist Z) ((i + 1 )) (digits) (c)) = ((@sublist Z) ((i + 1 )) (digits) (b)))) (PreH11 : (((@Znth Z) (i) (c) (0)) > ((@Znth Z) (i) (b) (0)))),
  (IntArray.full best digits ((@replace_Znth Z) (j) ((Znth j c 0)) (((@app Z) (((@sublist Z) (0) (j) (c))) (((@sublist Z) (j) (digits) (b)))))) )
  **  (IntArray.full candidate digits c )
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "candidate" ) )) # Ptr  |-> candidate)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition big_update_max_entail_wit_1 :=
(
forall (c: (@list Z)) (b: (@list Z)) (digits: Z) (candidate: Z) (best: Z)  (PreH1 : (1 <= digits)) (PreH2 : (digits <= 4004)) (PreH3 : (DecimalRep digits c (decimal_value (c)) )) (PreH4 : (DecimalRep digits b (decimal_value (b)) )),
  (IntArray.full candidate digits c )
  **  (IntArray.full best digits b )
|--
  “ (1 <= digits) ”
  &&  “ (digits <= 4004) ”
  &&  “ ((-1) <= (digits - 1 )) ”
  &&  “ ((digits - 1 ) < digits) ”
  &&  “ (DecimalRep digits c (decimal_value (c)) ) ”
  &&  “ (DecimalRep digits b (decimal_value (b)) ) ”
  &&  “ (((@sublist Z) (((digits - 1 ) + 1 )) (digits) (c)) = ((@sublist Z) (((digits - 1 ) + 1 )) (digits) (b))) ”
  &&  (IntArray.full candidate digits c )
  **  (IntArray.full best digits b )
) \/
(
forall (c: (@list Z)) (b: (@list Z)) (digits: Z)  (PreH1 : (1 <= digits)) (PreH2 : (digits <= 4004)) (PreH3 : (DecimalRep digits c (decimal_value (c)) )) (PreH4 : (DecimalRep digits b (decimal_value (b)) )),
  TT && emp 
|--
  “ (((@sublist Z) (((digits - 1 ) + 1 )) (digits) (c)) = ((@sublist Z) (((digits - 1 ) + 1 )) (digits) (b))) ”
  &&  emp
).

Definition big_update_max_entail_wit_1_split_goal_1 :=
forall (c: (@list Z)) (b: (@list Z)) (digits: Z)  (PreH1 : (1 <= digits)) (PreH2 : (digits <= 4004)) (PreH3 : (DecimalRep digits c (decimal_value (c)) )) (PreH4 : (DecimalRep digits b (decimal_value (b)) )),
  (((@sublist Z) (((digits - 1 ) + 1 )) (digits) (c)) = ((@sublist Z) (((digits - 1 ) + 1 )) (digits) (b)))
.

Definition big_update_max_entail_wit_2 :=
(
forall (c: (@list Z)) (b: (@list Z)) (digits: Z) (candidate: Z) (best: Z) (i: Z)  (PreH1 : ((Znth i c 0) = (Znth i b 0))) (PreH2 : (i >= 0)) (PreH3 : (1 <= digits)) (PreH4 : (digits <= 4004)) (PreH5 : ((-1) <= i)) (PreH6 : (i < digits)) (PreH7 : (DecimalRep digits c (decimal_value (c)) )) (PreH8 : (DecimalRep digits b (decimal_value (b)) )) (PreH9 : (((@sublist Z) ((i + 1 )) (digits) (c)) = ((@sublist Z) ((i + 1 )) (digits) (b)))),
  (IntArray.full best digits b )
  **  (IntArray.full candidate digits c )
|--
  “ (1 <= digits) ”
  &&  “ (digits <= 4004) ”
  &&  “ ((-1) <= (i - 1 )) ”
  &&  “ ((i - 1 ) < digits) ”
  &&  “ (DecimalRep digits c (decimal_value (c)) ) ”
  &&  “ (DecimalRep digits b (decimal_value (b)) ) ”
  &&  “ (((@sublist Z) (((i - 1 ) + 1 )) (digits) (c)) = ((@sublist Z) (((i - 1 ) + 1 )) (digits) (b))) ”
  &&  (IntArray.full candidate digits c )
  **  (IntArray.full best digits b )
) \/
(
forall (c: (@list Z)) (b: (@list Z)) (digits: Z) (i: Z)  (PreH1 : ((Znth i c 0) = (Znth i b 0))) (PreH2 : (i >= 0)) (PreH3 : (1 <= digits)) (PreH4 : (digits <= 4004)) (PreH5 : ((-1) <= i)) (PreH6 : (i < digits)) (PreH7 : (DecimalRep digits c (decimal_value (c)) )) (PreH8 : (DecimalRep digits b (decimal_value (b)) )) (PreH9 : (((@sublist Z) ((i + 1 )) (digits) (c)) = ((@sublist Z) ((i + 1 )) (digits) (b)))),
  TT && emp 
|--
  “ (((@sublist Z) (((i - 1 ) + 1 )) (digits) (c)) = ((@sublist Z) (((i - 1 ) + 1 )) (digits) (b))) ”
  &&  emp
).

Definition big_update_max_entail_wit_2_split_goal_1 :=
forall (c: (@list Z)) (b: (@list Z)) (digits: Z) (i: Z)  (PreH1 : ((Znth i c 0) = (Znth i b 0))) (PreH2 : (i >= 0)) (PreH3 : (1 <= digits)) (PreH4 : (digits <= 4004)) (PreH5 : ((-1) <= i)) (PreH6 : (i < digits)) (PreH7 : (DecimalRep digits c (decimal_value (c)) )) (PreH8 : (DecimalRep digits b (decimal_value (b)) )) (PreH9 : (((@sublist Z) ((i + 1 )) (digits) (c)) = ((@sublist Z) ((i + 1 )) (digits) (b)))),
  (((@sublist Z) (((i - 1 ) + 1 )) (digits) (c)) = ((@sublist Z) (((i - 1 ) + 1 )) (digits) (b)))
.

Definition big_update_max_entail_wit_3 :=
(
forall (c: (@list Z)) (b: (@list Z)) (digits: Z) (candidate: Z) (best: Z) (i: Z)  (PreH1 : ((Znth i c 0) > (Znth i b 0))) (PreH2 : (i >= 0)) (PreH3 : ((Znth i c 0) <> (Znth i b 0))) (PreH4 : (i >= 0)) (PreH5 : (1 <= digits)) (PreH6 : (digits <= 4004)) (PreH7 : ((-1) <= i)) (PreH8 : (i < digits)) (PreH9 : (DecimalRep digits c (decimal_value (c)) )) (PreH10 : (DecimalRep digits b (decimal_value (b)) )) (PreH11 : (((@sublist Z) ((i + 1 )) (digits) (c)) = ((@sublist Z) ((i + 1 )) (digits) (b)))),
  (IntArray.full best digits b )
  **  (IntArray.full candidate digits c )
|--
  “ (1 <= digits) ”
  &&  “ (digits <= 4004) ”
  &&  “ (0 <= i) ”
  &&  “ (i < digits) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= digits) ”
  &&  “ (DecimalRep digits c (decimal_value (c)) ) ”
  &&  “ (DecimalRep digits b (decimal_value (b)) ) ”
  &&  “ (((@sublist Z) ((i + 1 )) (digits) (c)) = ((@sublist Z) ((i + 1 )) (digits) (b))) ”
  &&  “ (((@Znth Z) (i) (c) (0)) > ((@Znth Z) (i) (b) (0))) ”
  &&  (IntArray.full candidate digits c )
  **  (IntArray.full best digits ((@app Z) (((@sublist Z) (0) (0) (c))) (((@sublist Z) (0) (digits) (b)))) )
) \/
(
forall (c: (@list Z)) (b: (@list Z)) (digits: Z) (i: Z)  (PreH1 : ((Znth i c 0) > (Znth i b 0))) (PreH2 : (i >= 0)) (PreH3 : ((Znth i c 0) <> (Znth i b 0))) (PreH4 : (i >= 0)) (PreH5 : (1 <= digits)) (PreH6 : (digits <= 4004)) (PreH7 : ((-1) <= i)) (PreH8 : (i < digits)) (PreH9 : (DecimalRep digits c (decimal_value (c)) )) (PreH10 : (DecimalRep digits b (decimal_value (b)) )) (PreH11 : (((@sublist Z) ((i + 1 )) (digits) (c)) = ((@sublist Z) ((i + 1 )) (digits) (b)))),
  TT && emp 
|--
  “ (b = ((@app Z) (((@sublist Z) (0) (0) (c))) (((@sublist Z) (0) (digits) (b))))) ”
  &&  emp
).

Definition big_update_max_entail_wit_3_split_goal_1 :=
forall (c: (@list Z)) (b: (@list Z)) (digits: Z) (i: Z)  (PreH1 : ((Znth i c 0) > (Znth i b 0))) (PreH2 : (i >= 0)) (PreH3 : ((Znth i c 0) <> (Znth i b 0))) (PreH4 : (i >= 0)) (PreH5 : (1 <= digits)) (PreH6 : (digits <= 4004)) (PreH7 : ((-1) <= i)) (PreH8 : (i < digits)) (PreH9 : (DecimalRep digits c (decimal_value (c)) )) (PreH10 : (DecimalRep digits b (decimal_value (b)) )) (PreH11 : (((@sublist Z) ((i + 1 )) (digits) (c)) = ((@sublist Z) ((i + 1 )) (digits) (b)))),
  (b = ((@app Z) (((@sublist Z) (0) (0) (c))) (((@sublist Z) (0) (digits) (b)))))
.

Definition big_update_max_entail_wit_4 :=
(
forall (c: (@list Z)) (b: (@list Z)) (digits: Z) (candidate: Z) (best: Z) (i: Z) (j: Z)  (PreH1 : (j < digits)) (PreH2 : (1 <= digits)) (PreH3 : (digits <= 4004)) (PreH4 : (0 <= i)) (PreH5 : (i < digits)) (PreH6 : (0 <= j)) (PreH7 : (j <= digits)) (PreH8 : (DecimalRep digits c (decimal_value (c)) )) (PreH9 : (DecimalRep digits b (decimal_value (b)) )) (PreH10 : (((@sublist Z) ((i + 1 )) (digits) (c)) = ((@sublist Z) ((i + 1 )) (digits) (b)))) (PreH11 : (((@Znth Z) (i) (c) (0)) > ((@Znth Z) (i) (b) (0)))),
  (IntArray.full best digits ((@replace_Znth Z) (j) ((Znth j c 0)) (((@app Z) (((@sublist Z) (0) (j) (c))) (((@sublist Z) (j) (digits) (b)))))) )
  **  (IntArray.full candidate digits c )
|--
  “ (1 <= digits) ”
  &&  “ (digits <= 4004) ”
  &&  “ (0 <= i) ”
  &&  “ (i < digits) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= digits) ”
  &&  “ (DecimalRep digits c (decimal_value (c)) ) ”
  &&  “ (DecimalRep digits b (decimal_value (b)) ) ”
  &&  “ (((@sublist Z) ((i + 1 )) (digits) (c)) = ((@sublist Z) ((i + 1 )) (digits) (b))) ”
  &&  “ (((@Znth Z) (i) (c) (0)) > ((@Znth Z) (i) (b) (0))) ”
  &&  (IntArray.full candidate digits c )
  **  (IntArray.full best digits ((@app Z) (((@sublist Z) (0) ((j + 1 )) (c))) (((@sublist Z) ((j + 1 )) (digits) (b)))) )
) \/
(
forall (c: (@list Z)) (b: (@list Z)) (digits: Z) (i: Z) (j: Z)  (PreH1 : (j < digits)) (PreH2 : (1 <= digits)) (PreH3 : (digits <= 4004)) (PreH4 : (0 <= i)) (PreH5 : (i < digits)) (PreH6 : (0 <= j)) (PreH7 : (j <= digits)) (PreH8 : (DecimalRep digits c (decimal_value (c)) )) (PreH9 : (DecimalRep digits b (decimal_value (b)) )) (PreH10 : (((@sublist Z) ((i + 1 )) (digits) (c)) = ((@sublist Z) ((i + 1 )) (digits) (b)))) (PreH11 : (((@Znth Z) (i) (c) (0)) > ((@Znth Z) (i) (b) (0)))),
  TT && emp 
|--
  “ (((@replace_Znth Z) (j) ((Znth j c 0)) (((@app Z) (((@sublist Z) (0) (j) (c))) (((@sublist Z) (j) (digits) (b)))))) = ((@app Z) (((@sublist Z) (0) ((j + 1 )) (c))) (((@sublist Z) ((j + 1 )) (digits) (b))))) ”
  &&  emp
).

Definition big_update_max_entail_wit_4_split_goal_1 :=
forall (c: (@list Z)) (b: (@list Z)) (digits: Z) (i: Z) (j: Z)  (PreH1 : (j < digits)) (PreH2 : (1 <= digits)) (PreH3 : (digits <= 4004)) (PreH4 : (0 <= i)) (PreH5 : (i < digits)) (PreH6 : (0 <= j)) (PreH7 : (j <= digits)) (PreH8 : (DecimalRep digits c (decimal_value (c)) )) (PreH9 : (DecimalRep digits b (decimal_value (b)) )) (PreH10 : (((@sublist Z) ((i + 1 )) (digits) (c)) = ((@sublist Z) ((i + 1 )) (digits) (b)))) (PreH11 : (((@Znth Z) (i) (c) (0)) > ((@Znth Z) (i) (b) (0)))),
  (((@replace_Znth Z) (j) ((Znth j c 0)) (((@app Z) (((@sublist Z) (0) (j) (c))) (((@sublist Z) (j) (digits) (b)))))) = ((@app Z) (((@sublist Z) (0) ((j + 1 )) (c))) (((@sublist Z) ((j + 1 )) (digits) (b)))))
.

Definition big_update_max_return_wit_1 :=
(
forall (c: (@list Z)) (b: (@list Z)) (digits: Z) (candidate: Z) (best: Z) (i: Z) (j: Z)  (PreH1 : (j >= digits)) (PreH2 : (1 <= digits)) (PreH3 : (digits <= 4004)) (PreH4 : (0 <= i)) (PreH5 : (i < digits)) (PreH6 : (0 <= j)) (PreH7 : (j <= digits)) (PreH8 : (DecimalRep digits c (decimal_value (c)) )) (PreH9 : (DecimalRep digits b (decimal_value (b)) )) (PreH10 : (((@sublist Z) ((i + 1 )) (digits) (c)) = ((@sublist Z) ((i + 1 )) (digits) (b)))) (PreH11 : (((@Znth Z) (i) (c) (0)) > ((@Znth Z) (i) (b) (0)))),
  (IntArray.full candidate digits c )
  **  (IntArray.full best digits ((@app Z) (((@sublist Z) (0) (j) (c))) (((@sublist Z) (j) (digits) (b)))) )
|--
  EX (output: (@list Z)) ,
  “ (DecimalRep digits c (decimal_value (c)) ) ”
  &&  “ (DecimalRep digits b (decimal_value (b)) ) ”
  &&  “ (DecimalRep digits output (Z.max ((decimal_value (c))) ((decimal_value (b)))) ) ”
  &&  (IntArray.full candidate digits c )
  **  (IntArray.full best digits output )
) \/
(
forall (c: (@list Z)) (b: (@list Z)) (digits: Z) (i: Z) (j: Z)  (PreH1 : (j >= digits)) (PreH2 : (1 <= digits)) (PreH3 : (digits <= 4004)) (PreH4 : (0 <= i)) (PreH5 : (i < digits)) (PreH6 : (0 <= j)) (PreH7 : (j <= digits)) (PreH8 : (DecimalRep digits c (decimal_value (c)) )) (PreH9 : (DecimalRep digits b (decimal_value (b)) )) (PreH10 : (((@sublist Z) ((i + 1 )) (digits) (c)) = ((@sublist Z) ((i + 1 )) (digits) (b)))) (PreH11 : (((@Znth Z) (i) (c) (0)) > ((@Znth Z) (i) (b) (0)))),
  TT && emp 
|--
  “ (DecimalRep digits ((@app Z) (((@sublist Z) (0) (j) (c))) (((@sublist Z) (j) (digits) (b)))) (Z.max ((decimal_value (c))) ((decimal_value (b)))) ) ”
  &&  emp
).

Definition big_update_max_return_wit_1_split_goal_1 :=
forall (c: (@list Z)) (b: (@list Z)) (digits: Z) (i: Z) (j: Z)  (PreH1 : (j >= digits)) (PreH2 : (1 <= digits)) (PreH3 : (digits <= 4004)) (PreH4 : (0 <= i)) (PreH5 : (i < digits)) (PreH6 : (0 <= j)) (PreH7 : (j <= digits)) (PreH8 : (DecimalRep digits c (decimal_value (c)) )) (PreH9 : (DecimalRep digits b (decimal_value (b)) )) (PreH10 : (((@sublist Z) ((i + 1 )) (digits) (c)) = ((@sublist Z) ((i + 1 )) (digits) (b)))) (PreH11 : (((@Znth Z) (i) (c) (0)) > ((@Znth Z) (i) (b) (0)))),
  (DecimalRep digits ((@app Z) (((@sublist Z) (0) (j) (c))) (((@sublist Z) (j) (digits) (b)))) (Z.max ((decimal_value (c))) ((decimal_value (b)))) )
.

Definition big_update_max_return_wit_2 :=
(
forall (c: (@list Z)) (b: (@list Z)) (digits: Z) (candidate: Z) (best: Z) (i: Z)  (PreH1 : ((Znth i c 0) <= (Znth i b 0))) (PreH2 : (i >= 0)) (PreH3 : ((Znth i c 0) <> (Znth i b 0))) (PreH4 : (i >= 0)) (PreH5 : (1 <= digits)) (PreH6 : (digits <= 4004)) (PreH7 : ((-1) <= i)) (PreH8 : (i < digits)) (PreH9 : (DecimalRep digits c (decimal_value (c)) )) (PreH10 : (DecimalRep digits b (decimal_value (b)) )) (PreH11 : (((@sublist Z) ((i + 1 )) (digits) (c)) = ((@sublist Z) ((i + 1 )) (digits) (b)))),
  (IntArray.full best digits b )
  **  (IntArray.full candidate digits c )
|--
  EX (output: (@list Z)) ,
  “ (DecimalRep digits c (decimal_value (c)) ) ”
  &&  “ (DecimalRep digits b (decimal_value (b)) ) ”
  &&  “ (DecimalRep digits output (Z.max ((decimal_value (c))) ((decimal_value (b)))) ) ”
  &&  (IntArray.full candidate digits c )
  **  (IntArray.full best digits output )
) \/
(
forall (c: (@list Z)) (b: (@list Z)) (digits: Z) (i: Z)  (PreH1 : ((Znth i c 0) <= (Znth i b 0))) (PreH2 : (i >= 0)) (PreH3 : ((Znth i c 0) <> (Znth i b 0))) (PreH4 : (i >= 0)) (PreH5 : (1 <= digits)) (PreH6 : (digits <= 4004)) (PreH7 : ((-1) <= i)) (PreH8 : (i < digits)) (PreH9 : (DecimalRep digits c (decimal_value (c)) )) (PreH10 : (DecimalRep digits b (decimal_value (b)) )) (PreH11 : (((@sublist Z) ((i + 1 )) (digits) (c)) = ((@sublist Z) ((i + 1 )) (digits) (b)))),
  TT && emp 
|--
  “ (DecimalRep digits b (Z.max ((decimal_value (c))) ((decimal_value (b)))) ) ”
  &&  emp
).

Definition big_update_max_return_wit_2_split_goal_1 :=
forall (c: (@list Z)) (b: (@list Z)) (digits: Z) (i: Z)  (PreH1 : ((Znth i c 0) <= (Znth i b 0))) (PreH2 : (i >= 0)) (PreH3 : ((Znth i c 0) <> (Znth i b 0))) (PreH4 : (i >= 0)) (PreH5 : (1 <= digits)) (PreH6 : (digits <= 4004)) (PreH7 : ((-1) <= i)) (PreH8 : (i < digits)) (PreH9 : (DecimalRep digits c (decimal_value (c)) )) (PreH10 : (DecimalRep digits b (decimal_value (b)) )) (PreH11 : (((@sublist Z) ((i + 1 )) (digits) (c)) = ((@sublist Z) ((i + 1 )) (digits) (b)))),
  (DecimalRep digits b (Z.max ((decimal_value (c))) ((decimal_value (b)))) )
.

Definition big_update_max_return_wit_3 :=
(
forall (c: (@list Z)) (b: (@list Z)) (digits: Z) (candidate: Z) (best: Z) (i: Z)  (PreH1 : (i < 0)) (PreH2 : (i < 0)) (PreH3 : (1 <= digits)) (PreH4 : (digits <= 4004)) (PreH5 : ((-1) <= i)) (PreH6 : (i < digits)) (PreH7 : (DecimalRep digits c (decimal_value (c)) )) (PreH8 : (DecimalRep digits b (decimal_value (b)) )) (PreH9 : (((@sublist Z) ((i + 1 )) (digits) (c)) = ((@sublist Z) ((i + 1 )) (digits) (b)))),
  (IntArray.full candidate digits c )
  **  (IntArray.full best digits b )
|--
  EX (output: (@list Z)) ,
  “ (DecimalRep digits c (decimal_value (c)) ) ”
  &&  “ (DecimalRep digits b (decimal_value (b)) ) ”
  &&  “ (DecimalRep digits output (Z.max ((decimal_value (c))) ((decimal_value (b)))) ) ”
  &&  (IntArray.full candidate digits c )
  **  (IntArray.full best digits output )
) \/
(
forall (c: (@list Z)) (b: (@list Z)) (digits: Z) (i: Z)  (PreH1 : (i < 0)) (PreH2 : (i < 0)) (PreH3 : (1 <= digits)) (PreH4 : (digits <= 4004)) (PreH5 : ((-1) <= i)) (PreH6 : (i < digits)) (PreH7 : (DecimalRep digits c (decimal_value (c)) )) (PreH8 : (DecimalRep digits b (decimal_value (b)) )) (PreH9 : (((@sublist Z) ((i + 1 )) (digits) (c)) = ((@sublist Z) ((i + 1 )) (digits) (b)))),
  TT && emp 
|--
  “ (DecimalRep digits b (Z.max ((decimal_value (c))) ((decimal_value (b)))) ) ”
  &&  emp
).

Definition big_update_max_return_wit_3_split_goal_1 :=
forall (c: (@list Z)) (b: (@list Z)) (digits: Z) (i: Z)  (PreH1 : (i < 0)) (PreH2 : (i < 0)) (PreH3 : (1 <= digits)) (PreH4 : (digits <= 4004)) (PreH5 : ((-1) <= i)) (PreH6 : (i < digits)) (PreH7 : (DecimalRep digits c (decimal_value (c)) )) (PreH8 : (DecimalRep digits b (decimal_value (b)) )) (PreH9 : (((@sublist Z) ((i + 1 )) (digits) (c)) = ((@sublist Z) ((i + 1 )) (digits) (b)))),
  (DecimalRep digits b (Z.max ((decimal_value (c))) ((decimal_value (b)))) )
.

Definition big_update_max_partial_solve_wit_1 :=
forall (c: (@list Z)) (b: (@list Z)) (digits: Z) (candidate: Z) (best: Z) (i: Z)  (PreH1 : (i >= 0)) (PreH2 : (1 <= digits)) (PreH3 : (digits <= 4004)) (PreH4 : ((-1) <= i)) (PreH5 : (i < digits)) (PreH6 : (DecimalRep digits c (decimal_value (c)) )) (PreH7 : (DecimalRep digits b (decimal_value (b)) )) (PreH8 : (((@sublist Z) ((i + 1 )) (digits) (c)) = ((@sublist Z) ((i + 1 )) (digits) (b)))),
  (IntArray.full candidate digits c )
  **  (IntArray.full best digits b )
|--
  “ (i >= 0) ”
  &&  “ (1 <= digits) ”
  &&  “ (digits <= 4004) ”
  &&  “ ((-1) <= i) ”
  &&  “ (i < digits) ”
  &&  “ (DecimalRep digits c (decimal_value (c)) ) ”
  &&  “ (DecimalRep digits b (decimal_value (b)) ) ”
  &&  “ (((@sublist Z) ((i + 1 )) (digits) (c)) = ((@sublist Z) ((i + 1 )) (digits) (b))) ”
  &&  (((candidate + (i * sizeof(INT)))) # Int  |-> (Znth i c 0))
  **  (IntArray.missing_i candidate i 0 digits c )
  **  (IntArray.full best digits b )
.

Definition big_update_max_partial_solve_wit_2 :=
forall (c: (@list Z)) (b: (@list Z)) (digits: Z) (candidate: Z) (best: Z) (i: Z)  (PreH1 : (i >= 0)) (PreH2 : (1 <= digits)) (PreH3 : (digits <= 4004)) (PreH4 : ((-1) <= i)) (PreH5 : (i < digits)) (PreH6 : (DecimalRep digits c (decimal_value (c)) )) (PreH7 : (DecimalRep digits b (decimal_value (b)) )) (PreH8 : (((@sublist Z) ((i + 1 )) (digits) (c)) = ((@sublist Z) ((i + 1 )) (digits) (b)))),
  (IntArray.full candidate digits c )
  **  (IntArray.full best digits b )
|--
  “ (i >= 0) ”
  &&  “ (1 <= digits) ”
  &&  “ (digits <= 4004) ”
  &&  “ ((-1) <= i) ”
  &&  “ (i < digits) ”
  &&  “ (DecimalRep digits c (decimal_value (c)) ) ”
  &&  “ (DecimalRep digits b (decimal_value (b)) ) ”
  &&  “ (((@sublist Z) ((i + 1 )) (digits) (c)) = ((@sublist Z) ((i + 1 )) (digits) (b))) ”
  &&  (((best + (i * sizeof(INT)))) # Int  |-> (Znth i b 0))
  **  (IntArray.missing_i best i 0 digits b )
  **  (IntArray.full candidate digits c )
.

Definition big_update_max_partial_solve_wit_3 :=
forall (c: (@list Z)) (b: (@list Z)) (digits: Z) (candidate: Z) (best: Z) (i: Z)  (PreH1 : (i >= 0)) (PreH2 : ((Znth i c 0) <> (Znth i b 0))) (PreH3 : (i >= 0)) (PreH4 : (1 <= digits)) (PreH5 : (digits <= 4004)) (PreH6 : ((-1) <= i)) (PreH7 : (i < digits)) (PreH8 : (DecimalRep digits c (decimal_value (c)) )) (PreH9 : (DecimalRep digits b (decimal_value (b)) )) (PreH10 : (((@sublist Z) ((i + 1 )) (digits) (c)) = ((@sublist Z) ((i + 1 )) (digits) (b)))),
  (IntArray.full best digits b )
  **  (IntArray.full candidate digits c )
|--
  “ (i >= 0) ”
  &&  “ ((Znth i c 0) <> (Znth i b 0)) ”
  &&  “ (i >= 0) ”
  &&  “ (1 <= digits) ”
  &&  “ (digits <= 4004) ”
  &&  “ ((-1) <= i) ”
  &&  “ (i < digits) ”
  &&  “ (DecimalRep digits c (decimal_value (c)) ) ”
  &&  “ (DecimalRep digits b (decimal_value (b)) ) ”
  &&  “ (((@sublist Z) ((i + 1 )) (digits) (c)) = ((@sublist Z) ((i + 1 )) (digits) (b))) ”
  &&  (((candidate + (i * sizeof(INT)))) # Int  |-> (Znth i c 0))
  **  (IntArray.missing_i candidate i 0 digits c )
  **  (IntArray.full best digits b )
.

Definition big_update_max_partial_solve_wit_4 :=
forall (c: (@list Z)) (b: (@list Z)) (digits: Z) (candidate: Z) (best: Z) (i: Z)  (PreH1 : (i >= 0)) (PreH2 : ((Znth i c 0) <> (Znth i b 0))) (PreH3 : (i >= 0)) (PreH4 : (1 <= digits)) (PreH5 : (digits <= 4004)) (PreH6 : ((-1) <= i)) (PreH7 : (i < digits)) (PreH8 : (DecimalRep digits c (decimal_value (c)) )) (PreH9 : (DecimalRep digits b (decimal_value (b)) )) (PreH10 : (((@sublist Z) ((i + 1 )) (digits) (c)) = ((@sublist Z) ((i + 1 )) (digits) (b)))),
  (IntArray.full candidate digits c )
  **  (IntArray.full best digits b )
|--
  “ (i >= 0) ”
  &&  “ ((Znth i c 0) <> (Znth i b 0)) ”
  &&  “ (i >= 0) ”
  &&  “ (1 <= digits) ”
  &&  “ (digits <= 4004) ”
  &&  “ ((-1) <= i) ”
  &&  “ (i < digits) ”
  &&  “ (DecimalRep digits c (decimal_value (c)) ) ”
  &&  “ (DecimalRep digits b (decimal_value (b)) ) ”
  &&  “ (((@sublist Z) ((i + 1 )) (digits) (c)) = ((@sublist Z) ((i + 1 )) (digits) (b))) ”
  &&  (((best + (i * sizeof(INT)))) # Int  |-> (Znth i b 0))
  **  (IntArray.missing_i best i 0 digits b )
  **  (IntArray.full candidate digits c )
.

Definition big_update_max_partial_solve_wit_5 :=
forall (c: (@list Z)) (b: (@list Z)) (digits: Z) (candidate: Z) (best: Z) (i: Z) (j: Z)  (PreH1 : (j < digits)) (PreH2 : (1 <= digits)) (PreH3 : (digits <= 4004)) (PreH4 : (0 <= i)) (PreH5 : (i < digits)) (PreH6 : (0 <= j)) (PreH7 : (j <= digits)) (PreH8 : (DecimalRep digits c (decimal_value (c)) )) (PreH9 : (DecimalRep digits b (decimal_value (b)) )) (PreH10 : (((@sublist Z) ((i + 1 )) (digits) (c)) = ((@sublist Z) ((i + 1 )) (digits) (b)))) (PreH11 : (((@Znth Z) (i) (c) (0)) > ((@Znth Z) (i) (b) (0)))),
  (IntArray.full candidate digits c )
  **  (IntArray.full best digits ((@app Z) (((@sublist Z) (0) (j) (c))) (((@sublist Z) (j) (digits) (b)))) )
|--
  “ (j < digits) ”
  &&  “ (1 <= digits) ”
  &&  “ (digits <= 4004) ”
  &&  “ (0 <= i) ”
  &&  “ (i < digits) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= digits) ”
  &&  “ (DecimalRep digits c (decimal_value (c)) ) ”
  &&  “ (DecimalRep digits b (decimal_value (b)) ) ”
  &&  “ (((@sublist Z) ((i + 1 )) (digits) (c)) = ((@sublist Z) ((i + 1 )) (digits) (b))) ”
  &&  “ (((@Znth Z) (i) (c) (0)) > ((@Znth Z) (i) (b) (0))) ”
  &&  (((candidate + (j * sizeof(INT)))) # Int  |-> (Znth j c 0))
  **  (IntArray.missing_i candidate j 0 digits c )
  **  (IntArray.full best digits ((@app Z) (((@sublist Z) (0) (j) (c))) (((@sublist Z) (j) (digits) (b)))) )
.

Definition big_update_max_partial_solve_wit_6 :=
forall (c: (@list Z)) (b: (@list Z)) (digits: Z) (candidate: Z) (best: Z) (i: Z) (j: Z)  (PreH1 : (j < digits)) (PreH2 : (1 <= digits)) (PreH3 : (digits <= 4004)) (PreH4 : (0 <= i)) (PreH5 : (i < digits)) (PreH6 : (0 <= j)) (PreH7 : (j <= digits)) (PreH8 : (DecimalRep digits c (decimal_value (c)) )) (PreH9 : (DecimalRep digits b (decimal_value (b)) )) (PreH10 : (((@sublist Z) ((i + 1 )) (digits) (c)) = ((@sublist Z) ((i + 1 )) (digits) (b)))) (PreH11 : (((@Znth Z) (i) (c) (0)) > ((@Znth Z) (i) (b) (0)))),
  (IntArray.full candidate digits c )
  **  (IntArray.full best digits ((@app Z) (((@sublist Z) (0) (j) (c))) (((@sublist Z) (j) (digits) (b)))) )
|--
  “ (j < digits) ”
  &&  “ (1 <= digits) ”
  &&  “ (digits <= 4004) ”
  &&  “ (0 <= i) ”
  &&  “ (i < digits) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= digits) ”
  &&  “ (DecimalRep digits c (decimal_value (c)) ) ”
  &&  “ (DecimalRep digits b (decimal_value (b)) ) ”
  &&  “ (((@sublist Z) ((i + 1 )) (digits) (c)) = ((@sublist Z) ((i + 1 )) (digits) (b))) ”
  &&  “ (((@Znth Z) (i) (c) (0)) > ((@Znth Z) (i) (b) (0))) ”
  &&  (((best + (j * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i best j 0 digits ((@app Z) (((@sublist Z) (0) (j) (c))) (((@sublist Z) (j) (digits) (b)))) )
  **  (IntArray.full candidate digits c )
.

(*----- Function kings_game -----*)

Definition kings_game_safety_wit_1 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (left: Z) (right: Z) (product: Z) (quotient: Z) (best: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (1 <= king)) (PreH4 : (king <= 9999)) (PreH5 : (((@Zlength Z) (left0)) = n)) (PreH6 : (((@Zlength Z) (right0)) = n)) (PreH7 : (MinisterHandsBounded n left0 right0 )),
  ((( &( "digits" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king" ) )) # Int  |-> king)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "product" ) )) # Ptr  |-> product)
  **  ((( &( "quotient" ) )) # Ptr  |-> quotient)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  (IntArray.full left n left0 )
  **  (IntArray.full right n right0 )
  **  (IntArray.undef_full product (4 * (n + 1 ) ) )
  **  (IntArray.undef_full quotient (4 * (n + 1 ) ) )
  **  (IntArray.undef_full best (4 * (n + 1 ) ) )
|--
  “ ((4 * (n + 1 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (4 * (n + 1 ) )) ”
.

Definition kings_game_safety_wit_2 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (left: Z) (right: Z) (product: Z) (quotient: Z) (best: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (1 <= king)) (PreH4 : (king <= 9999)) (PreH5 : (((@Zlength Z) (left0)) = n)) (PreH6 : (((@Zlength Z) (right0)) = n)) (PreH7 : (MinisterHandsBounded n left0 right0 )),
  ((( &( "digits" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king" ) )) # Int  |-> king)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "product" ) )) # Ptr  |-> product)
  **  ((( &( "quotient" ) )) # Ptr  |-> quotient)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  (IntArray.full left n left0 )
  **  (IntArray.full right n right0 )
  **  (IntArray.undef_full product (4 * (n + 1 ) ) )
  **  (IntArray.undef_full quotient (4 * (n + 1 ) ) )
  **  (IntArray.undef_full best (4 * (n + 1 ) ) )
|--
  “ ((n + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n + 1 )) ”
.

Definition kings_game_safety_wit_3 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (left: Z) (right: Z) (product: Z) (quotient: Z) (best: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (1 <= king)) (PreH4 : (king <= 9999)) (PreH5 : (((@Zlength Z) (left0)) = n)) (PreH6 : (((@Zlength Z) (right0)) = n)) (PreH7 : (MinisterHandsBounded n left0 right0 )),
  ((( &( "digits" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king" ) )) # Int  |-> king)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "product" ) )) # Ptr  |-> product)
  **  ((( &( "quotient" ) )) # Ptr  |-> quotient)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  (IntArray.full left n left0 )
  **  (IntArray.full right n right0 )
  **  (IntArray.undef_full product (4 * (n + 1 ) ) )
  **  (IntArray.undef_full quotient (4 * (n + 1 ) ) )
  **  (IntArray.undef_full best (4 * (n + 1 ) ) )
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition kings_game_safety_wit_4 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (left: Z) (right: Z) (product: Z) (quotient: Z) (best: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (1 <= king)) (PreH4 : (king <= 9999)) (PreH5 : (((@Zlength Z) (left0)) = n)) (PreH6 : (((@Zlength Z) (right0)) = n)) (PreH7 : (MinisterHandsBounded n left0 right0 )),
  ((( &( "digits" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king" ) )) # Int  |-> king)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "product" ) )) # Ptr  |-> product)
  **  ((( &( "quotient" ) )) # Ptr  |-> quotient)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  (IntArray.full left n left0 )
  **  (IntArray.full right n right0 )
  **  (IntArray.undef_full product (4 * (n + 1 ) ) )
  **  (IntArray.undef_full quotient (4 * (n + 1 ) ) )
  **  (IntArray.undef_full best (4 * (n + 1 ) ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition kings_game_safety_wit_5 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (left: Z) (right: Z) (product: Z) (quotient: Z) (best: Z) (l: (@list Z)) (r: (@list Z))  (PreH1 : (((@Zlength Z) (left0)) = n)) (PreH2 : (((@Zlength Z) (right0)) = n)) (PreH3 : (MinisterPermutation left0 right0 l r )) (PreH4 : (increasing (hand_products (l) (r)) )) (PreH5 : (MinisterHandsBounded n l r )) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= king)) (PreH9 : (king <= 9999)) (PreH10 : (((@Zlength Z) (left0)) = n)) (PreH11 : (((@Zlength Z) (right0)) = n)) (PreH12 : (MinisterHandsBounded n left0 right0 )),
  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.full left n l )
  **  (IntArray.full right n r )
  **  ((( &( "digits" ) )) # Int  |-> (4 * (n + 1 ) ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king" ) )) # Int  |-> king)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "product" ) )) # Ptr  |-> product)
  **  ((( &( "quotient" ) )) # Ptr  |-> quotient)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  (IntArray.undef_full product (4 * (n + 1 ) ) )
  **  (IntArray.undef_full quotient (4 * (n + 1 ) ) )
  **  (IntArray.undef_full best (4 * (n + 1 ) ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition kings_game_safety_wit_6 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (left: Z) (right: Z) (product: Z) (quotient: Z) (best: Z) (l: (@list Z)) (r: (@list Z)) (p: (@list Z)) (q: (@list Z)) (b: (@list Z)) (digits: Z) (i: Z)  (PreH1 : (i < digits)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= king)) (PreH5 : (king <= 9999)) (PreH6 : (digits = (4 * (n + 1 ) ))) (PreH7 : (0 <= i)) (PreH8 : (i <= digits)) (PreH9 : (((@Zlength Z) (left0)) = n)) (PreH10 : (((@Zlength Z) (right0)) = n)) (PreH11 : (MinisterPermutation left0 right0 l r )) (PreH12 : (increasing (hand_products (l) (r)) )) (PreH13 : (MinisterHandsBounded n l r )) (PreH14 : (DecimalRep i p 0 )) (PreH15 : (DecimalRep i q 0 )) (PreH16 : (DecimalRep i b 0 )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king" ) )) # Int  |-> king)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "product" ) )) # Ptr  |-> product)
  **  ((( &( "quotient" ) )) # Ptr  |-> quotient)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full left n l )
  **  (IntArray.full right n r )
  **  (IntArray.seg product 0 i p )
  **  (IntArray.undef_seg product i digits )
  **  (IntArray.seg quotient 0 i q )
  **  (IntArray.undef_seg quotient i digits )
  **  (IntArray.seg best 0 i b )
  **  (IntArray.undef_seg best i digits )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition kings_game_safety_wit_7 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (left: Z) (right: Z) (product: Z) (quotient: Z) (best: Z) (l: (@list Z)) (r: (@list Z)) (p: (@list Z)) (q: (@list Z)) (b: (@list Z)) (digits: Z) (i: Z)  (PreH1 : (i < digits)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= king)) (PreH5 : (king <= 9999)) (PreH6 : (digits = (4 * (n + 1 ) ))) (PreH7 : (0 <= i)) (PreH8 : (i <= digits)) (PreH9 : (((@Zlength Z) (left0)) = n)) (PreH10 : (((@Zlength Z) (right0)) = n)) (PreH11 : (MinisterPermutation left0 right0 l r )) (PreH12 : (increasing (hand_products (l) (r)) )) (PreH13 : (MinisterHandsBounded n l r )) (PreH14 : (DecimalRep i p 0 )) (PreH15 : (DecimalRep i q 0 )) (PreH16 : (DecimalRep i b 0 )),
  (IntArray.seg product 0 (i + 1 ) ((@app Z) (p) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg product (i + 1 ) digits )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king" ) )) # Int  |-> king)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "product" ) )) # Ptr  |-> product)
  **  ((( &( "quotient" ) )) # Ptr  |-> quotient)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full left n l )
  **  (IntArray.full right n r )
  **  (IntArray.seg quotient 0 i q )
  **  (IntArray.undef_seg quotient i digits )
  **  (IntArray.seg best 0 i b )
  **  (IntArray.undef_seg best i digits )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition kings_game_safety_wit_8 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (left: Z) (right: Z) (product: Z) (quotient: Z) (best: Z) (l: (@list Z)) (r: (@list Z)) (p: (@list Z)) (q: (@list Z)) (b: (@list Z)) (digits: Z) (i: Z)  (PreH1 : (i < digits)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= king)) (PreH5 : (king <= 9999)) (PreH6 : (digits = (4 * (n + 1 ) ))) (PreH7 : (0 <= i)) (PreH8 : (i <= digits)) (PreH9 : (((@Zlength Z) (left0)) = n)) (PreH10 : (((@Zlength Z) (right0)) = n)) (PreH11 : (MinisterPermutation left0 right0 l r )) (PreH12 : (increasing (hand_products (l) (r)) )) (PreH13 : (MinisterHandsBounded n l r )) (PreH14 : (DecimalRep i p 0 )) (PreH15 : (DecimalRep i q 0 )) (PreH16 : (DecimalRep i b 0 )),
  (IntArray.seg quotient 0 (i + 1 ) ((@app Z) (q) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg quotient (i + 1 ) digits )
  **  (IntArray.seg product 0 (i + 1 ) ((@app Z) (p) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg product (i + 1 ) digits )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king" ) )) # Int  |-> king)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "product" ) )) # Ptr  |-> product)
  **  ((( &( "quotient" ) )) # Ptr  |-> quotient)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full left n l )
  **  (IntArray.full right n r )
  **  (IntArray.seg best 0 i b )
  **  (IntArray.undef_seg best i digits )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition kings_game_safety_wit_9 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (left: Z) (right: Z) (product: Z) (quotient: Z) (best: Z) (l: (@list Z)) (r: (@list Z)) (p: (@list Z)) (q: (@list Z)) (b: (@list Z)) (digits: Z) (i: Z)  (PreH1 : (i < digits)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= king)) (PreH5 : (king <= 9999)) (PreH6 : (digits = (4 * (n + 1 ) ))) (PreH7 : (0 <= i)) (PreH8 : (i <= digits)) (PreH9 : (((@Zlength Z) (left0)) = n)) (PreH10 : (((@Zlength Z) (right0)) = n)) (PreH11 : (MinisterPermutation left0 right0 l r )) (PreH12 : (increasing (hand_products (l) (r)) )) (PreH13 : (MinisterHandsBounded n l r )) (PreH14 : (DecimalRep i p 0 )) (PreH15 : (DecimalRep i q 0 )) (PreH16 : (DecimalRep i b 0 )),
  (IntArray.seg best 0 (i + 1 ) ((@app Z) (b) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg best (i + 1 ) digits )
  **  (IntArray.seg quotient 0 (i + 1 ) ((@app Z) (q) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg quotient (i + 1 ) digits )
  **  (IntArray.seg product 0 (i + 1 ) ((@app Z) (p) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg product (i + 1 ) digits )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king" ) )) # Int  |-> king)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "product" ) )) # Ptr  |-> product)
  **  ((( &( "quotient" ) )) # Ptr  |-> quotient)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full left n l )
  **  (IntArray.full right n r )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition kings_game_safety_wit_10 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (left: Z) (right: Z) (product: Z) (quotient: Z) (best: Z) (l: (@list Z)) (r: (@list Z)) (p: (@list Z)) (q: (@list Z)) (b: (@list Z)) (digits: Z) (i: Z)  (PreH1 : (i < digits)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= king)) (PreH5 : (king <= 9999)) (PreH6 : (digits = (4 * (n + 1 ) ))) (PreH7 : (0 <= i)) (PreH8 : (i <= digits)) (PreH9 : (((@Zlength Z) (left0)) = n)) (PreH10 : (((@Zlength Z) (right0)) = n)) (PreH11 : (MinisterPermutation left0 right0 l r )) (PreH12 : (increasing (hand_products (l) (r)) )) (PreH13 : (MinisterHandsBounded n l r )) (PreH14 : (DecimalRep i p 0 )) (PreH15 : (DecimalRep i q 0 )) (PreH16 : (DecimalRep i b 0 )),
  (IntArray.seg best 0 (i + 1 ) ((@app Z) (b) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg best (i + 1 ) digits )
  **  (IntArray.seg quotient 0 (i + 1 ) ((@app Z) (q) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg quotient (i + 1 ) digits )
  **  (IntArray.seg product 0 (i + 1 ) ((@app Z) (p) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg product (i + 1 ) digits )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king" ) )) # Int  |-> king)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "product" ) )) # Ptr  |-> product)
  **  ((( &( "quotient" ) )) # Ptr  |-> quotient)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full left n l )
  **  (IntArray.full right n r )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition kings_game_safety_wit_11 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (left: Z) (right: Z) (product: Z) (quotient: Z) (best: Z) (l: (@list Z)) (r: (@list Z)) (p: (@list Z)) (q: (@list Z)) (b: (@list Z)) (digits: Z) (i: Z)  (PreH1 : (i >= digits)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= king)) (PreH5 : (king <= 9999)) (PreH6 : (digits = (4 * (n + 1 ) ))) (PreH7 : (0 <= i)) (PreH8 : (i <= digits)) (PreH9 : (((@Zlength Z) (left0)) = n)) (PreH10 : (((@Zlength Z) (right0)) = n)) (PreH11 : (MinisterPermutation left0 right0 l r )) (PreH12 : (increasing (hand_products (l) (r)) )) (PreH13 : (MinisterHandsBounded n l r )) (PreH14 : (DecimalRep i p 0 )) (PreH15 : (DecimalRep i q 0 )) (PreH16 : (DecimalRep i b 0 )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king" ) )) # Int  |-> king)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "product" ) )) # Ptr  |-> product)
  **  ((( &( "quotient" ) )) # Ptr  |-> quotient)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full left n l )
  **  (IntArray.full right n r )
  **  (IntArray.seg product 0 i p )
  **  (IntArray.undef_seg product i digits )
  **  (IntArray.seg quotient 0 i q )
  **  (IntArray.undef_seg quotient i digits )
  **  (IntArray.seg best 0 i b )
  **  (IntArray.undef_seg best i digits )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition kings_game_safety_wit_12 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (left: Z) (right: Z) (product: Z) (quotient: Z) (best: Z) (l: (@list Z)) (r: (@list Z)) (p: (@list Z)) (q: (@list Z)) (b: (@list Z)) (digits: Z) (i: Z)  (PreH1 : (i >= digits)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= king)) (PreH5 : (king <= 9999)) (PreH6 : (digits = (4 * (n + 1 ) ))) (PreH7 : (0 <= i)) (PreH8 : (i <= digits)) (PreH9 : (((@Zlength Z) (left0)) = n)) (PreH10 : (((@Zlength Z) (right0)) = n)) (PreH11 : (MinisterPermutation left0 right0 l r )) (PreH12 : (increasing (hand_products (l) (r)) )) (PreH13 : (MinisterHandsBounded n l r )) (PreH14 : (DecimalRep i p 0 )) (PreH15 : (DecimalRep i q 0 )) (PreH16 : (DecimalRep i b 0 )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king" ) )) # Int  |-> king)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "product" ) )) # Ptr  |-> product)
  **  ((( &( "quotient" ) )) # Ptr  |-> quotient)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full left n l )
  **  (IntArray.full right n r )
  **  (IntArray.seg product 0 i p )
  **  (IntArray.undef_seg product i digits )
  **  (IntArray.seg quotient 0 i q )
  **  (IntArray.undef_seg quotient i digits )
  **  (IntArray.seg best 0 i b )
  **  (IntArray.undef_seg best i digits )
|--
  “ ((king <> (INT_MIN)) \/ (10 <> (-1))) ”
  &&  “ (10 <> 0) ”
.

Definition kings_game_safety_wit_13 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (left: Z) (right: Z) (product: Z) (quotient: Z) (best: Z) (l: (@list Z)) (r: (@list Z)) (p: (@list Z)) (q: (@list Z)) (b: (@list Z)) (digits: Z) (i: Z)  (PreH1 : (i >= digits)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= king)) (PreH5 : (king <= 9999)) (PreH6 : (digits = (4 * (n + 1 ) ))) (PreH7 : (0 <= i)) (PreH8 : (i <= digits)) (PreH9 : (((@Zlength Z) (left0)) = n)) (PreH10 : (((@Zlength Z) (right0)) = n)) (PreH11 : (MinisterPermutation left0 right0 l r )) (PreH12 : (increasing (hand_products (l) (r)) )) (PreH13 : (MinisterHandsBounded n l r )) (PreH14 : (DecimalRep i p 0 )) (PreH15 : (DecimalRep i q 0 )) (PreH16 : (DecimalRep i b 0 )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king" ) )) # Int  |-> king)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "product" ) )) # Ptr  |-> product)
  **  ((( &( "quotient" ) )) # Ptr  |-> quotient)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full left n l )
  **  (IntArray.full right n r )
  **  (IntArray.seg product 0 i p )
  **  (IntArray.undef_seg product i digits )
  **  (IntArray.seg quotient 0 i q )
  **  (IntArray.undef_seg quotient i digits )
  **  (IntArray.seg best 0 i b )
  **  (IntArray.undef_seg best i digits )
|--
  “ (10 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10) ”
.

Definition kings_game_safety_wit_14 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (left: Z) (right: Z) (product: Z) (quotient: Z) (best: Z) (l: (@list Z)) (r: (@list Z)) (p: (@list Z)) (q: (@list Z)) (b: (@list Z)) (digits: Z) (i: Z)  (PreH1 : (i >= digits)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= king)) (PreH5 : (king <= 9999)) (PreH6 : (digits = (4 * (n + 1 ) ))) (PreH7 : (0 <= i)) (PreH8 : (i <= digits)) (PreH9 : (((@Zlength Z) (left0)) = n)) (PreH10 : (((@Zlength Z) (right0)) = n)) (PreH11 : (MinisterPermutation left0 right0 l r )) (PreH12 : (increasing (hand_products (l) (r)) )) (PreH13 : (MinisterHandsBounded n l r )) (PreH14 : (DecimalRep i p 0 )) (PreH15 : (DecimalRep i q 0 )) (PreH16 : (DecimalRep i b 0 )),
  (IntArray.full product i ((@replace_Znth Z) (0) ((king % ( 10 ) )) (p)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king" ) )) # Int  |-> king)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "product" ) )) # Ptr  |-> product)
  **  ((( &( "quotient" ) )) # Ptr  |-> quotient)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full left n l )
  **  (IntArray.full right n r )
  **  (IntArray.seg quotient 0 i q )
  **  (IntArray.seg best 0 i b )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition kings_game_safety_wit_15 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (left: Z) (right: Z) (product: Z) (quotient: Z) (best: Z) (l: (@list Z)) (r: (@list Z)) (p: (@list Z)) (q: (@list Z)) (b: (@list Z)) (digits: Z) (i: Z)  (PreH1 : (i >= digits)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= king)) (PreH5 : (king <= 9999)) (PreH6 : (digits = (4 * (n + 1 ) ))) (PreH7 : (0 <= i)) (PreH8 : (i <= digits)) (PreH9 : (((@Zlength Z) (left0)) = n)) (PreH10 : (((@Zlength Z) (right0)) = n)) (PreH11 : (MinisterPermutation left0 right0 l r )) (PreH12 : (increasing (hand_products (l) (r)) )) (PreH13 : (MinisterHandsBounded n l r )) (PreH14 : (DecimalRep i p 0 )) (PreH15 : (DecimalRep i q 0 )) (PreH16 : (DecimalRep i b 0 )),
  (IntArray.full product i ((@replace_Znth Z) (0) ((king % ( 10 ) )) (p)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king" ) )) # Int  |-> king)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "product" ) )) # Ptr  |-> product)
  **  ((( &( "quotient" ) )) # Ptr  |-> quotient)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full left n l )
  **  (IntArray.full right n r )
  **  (IntArray.seg quotient 0 i q )
  **  (IntArray.seg best 0 i b )
|--
  “ (((king ÷ 10 ) <> (INT_MIN)) \/ (10 <> (-1))) ”
  &&  “ (10 <> 0) ”
.

Definition kings_game_safety_wit_16 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (left: Z) (right: Z) (product: Z) (quotient: Z) (best: Z) (l: (@list Z)) (r: (@list Z)) (p: (@list Z)) (q: (@list Z)) (b: (@list Z)) (digits: Z) (i: Z)  (PreH1 : (i >= digits)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= king)) (PreH5 : (king <= 9999)) (PreH6 : (digits = (4 * (n + 1 ) ))) (PreH7 : (0 <= i)) (PreH8 : (i <= digits)) (PreH9 : (((@Zlength Z) (left0)) = n)) (PreH10 : (((@Zlength Z) (right0)) = n)) (PreH11 : (MinisterPermutation left0 right0 l r )) (PreH12 : (increasing (hand_products (l) (r)) )) (PreH13 : (MinisterHandsBounded n l r )) (PreH14 : (DecimalRep i p 0 )) (PreH15 : (DecimalRep i q 0 )) (PreH16 : (DecimalRep i b 0 )),
  (IntArray.full product i ((@replace_Znth Z) (0) ((king % ( 10 ) )) (p)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king" ) )) # Int  |-> king)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "product" ) )) # Ptr  |-> product)
  **  ((( &( "quotient" ) )) # Ptr  |-> quotient)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full left n l )
  **  (IntArray.full right n r )
  **  (IntArray.seg quotient 0 i q )
  **  (IntArray.seg best 0 i b )
|--
  “ ((king <> (INT_MIN)) \/ (10 <> (-1))) ”
  &&  “ (10 <> 0) ”
.

Definition kings_game_safety_wit_17 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (left: Z) (right: Z) (product: Z) (quotient: Z) (best: Z) (l: (@list Z)) (r: (@list Z)) (p: (@list Z)) (q: (@list Z)) (b: (@list Z)) (digits: Z) (i: Z)  (PreH1 : (i >= digits)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= king)) (PreH5 : (king <= 9999)) (PreH6 : (digits = (4 * (n + 1 ) ))) (PreH7 : (0 <= i)) (PreH8 : (i <= digits)) (PreH9 : (((@Zlength Z) (left0)) = n)) (PreH10 : (((@Zlength Z) (right0)) = n)) (PreH11 : (MinisterPermutation left0 right0 l r )) (PreH12 : (increasing (hand_products (l) (r)) )) (PreH13 : (MinisterHandsBounded n l r )) (PreH14 : (DecimalRep i p 0 )) (PreH15 : (DecimalRep i q 0 )) (PreH16 : (DecimalRep i b 0 )),
  (IntArray.full product i ((@replace_Znth Z) (0) ((king % ( 10 ) )) (p)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king" ) )) # Int  |-> king)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "product" ) )) # Ptr  |-> product)
  **  ((( &( "quotient" ) )) # Ptr  |-> quotient)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full left n l )
  **  (IntArray.full right n r )
  **  (IntArray.seg quotient 0 i q )
  **  (IntArray.seg best 0 i b )
|--
  “ (10 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10) ”
.

Definition kings_game_safety_wit_18 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (left: Z) (right: Z) (product: Z) (quotient: Z) (best: Z) (l: (@list Z)) (r: (@list Z)) (p: (@list Z)) (q: (@list Z)) (b: (@list Z)) (digits: Z) (i: Z)  (PreH1 : (i >= digits)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= king)) (PreH5 : (king <= 9999)) (PreH6 : (digits = (4 * (n + 1 ) ))) (PreH7 : (0 <= i)) (PreH8 : (i <= digits)) (PreH9 : (((@Zlength Z) (left0)) = n)) (PreH10 : (((@Zlength Z) (right0)) = n)) (PreH11 : (MinisterPermutation left0 right0 l r )) (PreH12 : (increasing (hand_products (l) (r)) )) (PreH13 : (MinisterHandsBounded n l r )) (PreH14 : (DecimalRep i p 0 )) (PreH15 : (DecimalRep i q 0 )) (PreH16 : (DecimalRep i b 0 )),
  (IntArray.full product i ((@replace_Znth Z) (0) ((king % ( 10 ) )) (p)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king" ) )) # Int  |-> king)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "product" ) )) # Ptr  |-> product)
  **  ((( &( "quotient" ) )) # Ptr  |-> quotient)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full left n l )
  **  (IntArray.full right n r )
  **  (IntArray.seg quotient 0 i q )
  **  (IntArray.seg best 0 i b )
|--
  “ (10 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10) ”
.

Definition kings_game_safety_wit_19 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (left: Z) (right: Z) (product: Z) (quotient: Z) (best: Z) (l: (@list Z)) (r: (@list Z)) (p: (@list Z)) (q: (@list Z)) (b: (@list Z)) (digits: Z) (i: Z)  (PreH1 : (i >= digits)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= king)) (PreH5 : (king <= 9999)) (PreH6 : (digits = (4 * (n + 1 ) ))) (PreH7 : (0 <= i)) (PreH8 : (i <= digits)) (PreH9 : (((@Zlength Z) (left0)) = n)) (PreH10 : (((@Zlength Z) (right0)) = n)) (PreH11 : (MinisterPermutation left0 right0 l r )) (PreH12 : (increasing (hand_products (l) (r)) )) (PreH13 : (MinisterHandsBounded n l r )) (PreH14 : (DecimalRep i p 0 )) (PreH15 : (DecimalRep i q 0 )) (PreH16 : (DecimalRep i b 0 )),
  (IntArray.full product i ((@replace_Znth Z) (1) (((king ÷ 10 ) % ( 10 ) )) (((@replace_Znth Z) (0) ((king % ( 10 ) )) (p)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king" ) )) # Int  |-> king)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "product" ) )) # Ptr  |-> product)
  **  ((( &( "quotient" ) )) # Ptr  |-> quotient)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full left n l )
  **  (IntArray.full right n r )
  **  (IntArray.seg quotient 0 i q )
  **  (IntArray.seg best 0 i b )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition kings_game_safety_wit_20 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (left: Z) (right: Z) (product: Z) (quotient: Z) (best: Z) (l: (@list Z)) (r: (@list Z)) (p: (@list Z)) (q: (@list Z)) (b: (@list Z)) (digits: Z) (i: Z)  (PreH1 : (i >= digits)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= king)) (PreH5 : (king <= 9999)) (PreH6 : (digits = (4 * (n + 1 ) ))) (PreH7 : (0 <= i)) (PreH8 : (i <= digits)) (PreH9 : (((@Zlength Z) (left0)) = n)) (PreH10 : (((@Zlength Z) (right0)) = n)) (PreH11 : (MinisterPermutation left0 right0 l r )) (PreH12 : (increasing (hand_products (l) (r)) )) (PreH13 : (MinisterHandsBounded n l r )) (PreH14 : (DecimalRep i p 0 )) (PreH15 : (DecimalRep i q 0 )) (PreH16 : (DecimalRep i b 0 )),
  (IntArray.full product i ((@replace_Znth Z) (1) (((king ÷ 10 ) % ( 10 ) )) (((@replace_Znth Z) (0) ((king % ( 10 ) )) (p)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king" ) )) # Int  |-> king)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "product" ) )) # Ptr  |-> product)
  **  ((( &( "quotient" ) )) # Ptr  |-> quotient)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full left n l )
  **  (IntArray.full right n r )
  **  (IntArray.seg quotient 0 i q )
  **  (IntArray.seg best 0 i b )
|--
  “ (((king ÷ 100 ) <> (INT_MIN)) \/ (10 <> (-1))) ”
  &&  “ (10 <> 0) ”
.

Definition kings_game_safety_wit_21 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (left: Z) (right: Z) (product: Z) (quotient: Z) (best: Z) (l: (@list Z)) (r: (@list Z)) (p: (@list Z)) (q: (@list Z)) (b: (@list Z)) (digits: Z) (i: Z)  (PreH1 : (i >= digits)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= king)) (PreH5 : (king <= 9999)) (PreH6 : (digits = (4 * (n + 1 ) ))) (PreH7 : (0 <= i)) (PreH8 : (i <= digits)) (PreH9 : (((@Zlength Z) (left0)) = n)) (PreH10 : (((@Zlength Z) (right0)) = n)) (PreH11 : (MinisterPermutation left0 right0 l r )) (PreH12 : (increasing (hand_products (l) (r)) )) (PreH13 : (MinisterHandsBounded n l r )) (PreH14 : (DecimalRep i p 0 )) (PreH15 : (DecimalRep i q 0 )) (PreH16 : (DecimalRep i b 0 )),
  (IntArray.full product i ((@replace_Znth Z) (1) (((king ÷ 10 ) % ( 10 ) )) (((@replace_Znth Z) (0) ((king % ( 10 ) )) (p)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king" ) )) # Int  |-> king)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "product" ) )) # Ptr  |-> product)
  **  ((( &( "quotient" ) )) # Ptr  |-> quotient)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full left n l )
  **  (IntArray.full right n r )
  **  (IntArray.seg quotient 0 i q )
  **  (IntArray.seg best 0 i b )
|--
  “ ((king <> (INT_MIN)) \/ (100 <> (-1))) ”
  &&  “ (100 <> 0) ”
.

Definition kings_game_safety_wit_22 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (left: Z) (right: Z) (product: Z) (quotient: Z) (best: Z) (l: (@list Z)) (r: (@list Z)) (p: (@list Z)) (q: (@list Z)) (b: (@list Z)) (digits: Z) (i: Z)  (PreH1 : (i >= digits)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= king)) (PreH5 : (king <= 9999)) (PreH6 : (digits = (4 * (n + 1 ) ))) (PreH7 : (0 <= i)) (PreH8 : (i <= digits)) (PreH9 : (((@Zlength Z) (left0)) = n)) (PreH10 : (((@Zlength Z) (right0)) = n)) (PreH11 : (MinisterPermutation left0 right0 l r )) (PreH12 : (increasing (hand_products (l) (r)) )) (PreH13 : (MinisterHandsBounded n l r )) (PreH14 : (DecimalRep i p 0 )) (PreH15 : (DecimalRep i q 0 )) (PreH16 : (DecimalRep i b 0 )),
  (IntArray.full product i ((@replace_Znth Z) (1) (((king ÷ 10 ) % ( 10 ) )) (((@replace_Znth Z) (0) ((king % ( 10 ) )) (p)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king" ) )) # Int  |-> king)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "product" ) )) # Ptr  |-> product)
  **  ((( &( "quotient" ) )) # Ptr  |-> quotient)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full left n l )
  **  (IntArray.full right n r )
  **  (IntArray.seg quotient 0 i q )
  **  (IntArray.seg best 0 i b )
|--
  “ (100 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 100) ”
.

Definition kings_game_safety_wit_23 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (left: Z) (right: Z) (product: Z) (quotient: Z) (best: Z) (l: (@list Z)) (r: (@list Z)) (p: (@list Z)) (q: (@list Z)) (b: (@list Z)) (digits: Z) (i: Z)  (PreH1 : (i >= digits)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= king)) (PreH5 : (king <= 9999)) (PreH6 : (digits = (4 * (n + 1 ) ))) (PreH7 : (0 <= i)) (PreH8 : (i <= digits)) (PreH9 : (((@Zlength Z) (left0)) = n)) (PreH10 : (((@Zlength Z) (right0)) = n)) (PreH11 : (MinisterPermutation left0 right0 l r )) (PreH12 : (increasing (hand_products (l) (r)) )) (PreH13 : (MinisterHandsBounded n l r )) (PreH14 : (DecimalRep i p 0 )) (PreH15 : (DecimalRep i q 0 )) (PreH16 : (DecimalRep i b 0 )),
  (IntArray.full product i ((@replace_Znth Z) (1) (((king ÷ 10 ) % ( 10 ) )) (((@replace_Znth Z) (0) ((king % ( 10 ) )) (p)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king" ) )) # Int  |-> king)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "product" ) )) # Ptr  |-> product)
  **  ((( &( "quotient" ) )) # Ptr  |-> quotient)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full left n l )
  **  (IntArray.full right n r )
  **  (IntArray.seg quotient 0 i q )
  **  (IntArray.seg best 0 i b )
|--
  “ (10 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10) ”
.

Definition kings_game_safety_wit_24 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (left: Z) (right: Z) (product: Z) (quotient: Z) (best: Z) (l: (@list Z)) (r: (@list Z)) (p: (@list Z)) (q: (@list Z)) (b: (@list Z)) (digits: Z) (i: Z)  (PreH1 : (i >= digits)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= king)) (PreH5 : (king <= 9999)) (PreH6 : (digits = (4 * (n + 1 ) ))) (PreH7 : (0 <= i)) (PreH8 : (i <= digits)) (PreH9 : (((@Zlength Z) (left0)) = n)) (PreH10 : (((@Zlength Z) (right0)) = n)) (PreH11 : (MinisterPermutation left0 right0 l r )) (PreH12 : (increasing (hand_products (l) (r)) )) (PreH13 : (MinisterHandsBounded n l r )) (PreH14 : (DecimalRep i p 0 )) (PreH15 : (DecimalRep i q 0 )) (PreH16 : (DecimalRep i b 0 )),
  (IntArray.full product i ((@replace_Znth Z) (2) (((king ÷ 100 ) % ( 10 ) )) (((@replace_Znth Z) (1) (((king ÷ 10 ) % ( 10 ) )) (((@replace_Znth Z) (0) ((king % ( 10 ) )) (p)))))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king" ) )) # Int  |-> king)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "product" ) )) # Ptr  |-> product)
  **  ((( &( "quotient" ) )) # Ptr  |-> quotient)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full left n l )
  **  (IntArray.full right n r )
  **  (IntArray.seg quotient 0 i q )
  **  (IntArray.seg best 0 i b )
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition kings_game_safety_wit_25 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (left: Z) (right: Z) (product: Z) (quotient: Z) (best: Z) (l: (@list Z)) (r: (@list Z)) (p: (@list Z)) (q: (@list Z)) (b: (@list Z)) (digits: Z) (i: Z)  (PreH1 : (i >= digits)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= king)) (PreH5 : (king <= 9999)) (PreH6 : (digits = (4 * (n + 1 ) ))) (PreH7 : (0 <= i)) (PreH8 : (i <= digits)) (PreH9 : (((@Zlength Z) (left0)) = n)) (PreH10 : (((@Zlength Z) (right0)) = n)) (PreH11 : (MinisterPermutation left0 right0 l r )) (PreH12 : (increasing (hand_products (l) (r)) )) (PreH13 : (MinisterHandsBounded n l r )) (PreH14 : (DecimalRep i p 0 )) (PreH15 : (DecimalRep i q 0 )) (PreH16 : (DecimalRep i b 0 )),
  (IntArray.full product i ((@replace_Znth Z) (2) (((king ÷ 100 ) % ( 10 ) )) (((@replace_Znth Z) (1) (((king ÷ 10 ) % ( 10 ) )) (((@replace_Znth Z) (0) ((king % ( 10 ) )) (p)))))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king" ) )) # Int  |-> king)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "product" ) )) # Ptr  |-> product)
  **  ((( &( "quotient" ) )) # Ptr  |-> quotient)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full left n l )
  **  (IntArray.full right n r )
  **  (IntArray.seg quotient 0 i q )
  **  (IntArray.seg best 0 i b )
|--
  “ ((king <> (INT_MIN)) \/ (1000 <> (-1))) ”
  &&  “ (1000 <> 0) ”
.

Definition kings_game_safety_wit_26 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (left: Z) (right: Z) (product: Z) (quotient: Z) (best: Z) (l: (@list Z)) (r: (@list Z)) (p: (@list Z)) (q: (@list Z)) (b: (@list Z)) (digits: Z) (i: Z)  (PreH1 : (i >= digits)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= king)) (PreH5 : (king <= 9999)) (PreH6 : (digits = (4 * (n + 1 ) ))) (PreH7 : (0 <= i)) (PreH8 : (i <= digits)) (PreH9 : (((@Zlength Z) (left0)) = n)) (PreH10 : (((@Zlength Z) (right0)) = n)) (PreH11 : (MinisterPermutation left0 right0 l r )) (PreH12 : (increasing (hand_products (l) (r)) )) (PreH13 : (MinisterHandsBounded n l r )) (PreH14 : (DecimalRep i p 0 )) (PreH15 : (DecimalRep i q 0 )) (PreH16 : (DecimalRep i b 0 )),
  (IntArray.full product i ((@replace_Znth Z) (2) (((king ÷ 100 ) % ( 10 ) )) (((@replace_Znth Z) (1) (((king ÷ 10 ) % ( 10 ) )) (((@replace_Znth Z) (0) ((king % ( 10 ) )) (p)))))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king" ) )) # Int  |-> king)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "product" ) )) # Ptr  |-> product)
  **  ((( &( "quotient" ) )) # Ptr  |-> quotient)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full left n l )
  **  (IntArray.full right n r )
  **  (IntArray.seg quotient 0 i q )
  **  (IntArray.seg best 0 i b )
|--
  “ (1000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000) ”
.

Definition kings_game_safety_wit_27 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (left: Z) (right: Z) (product: Z) (quotient: Z) (best: Z) (l: (@list Z)) (r: (@list Z)) (p: (@list Z)) (q: (@list Z)) (b: (@list Z)) (digits: Z) (i: Z)  (PreH1 : (i >= digits)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= king)) (PreH5 : (king <= 9999)) (PreH6 : (digits = (4 * (n + 1 ) ))) (PreH7 : (0 <= i)) (PreH8 : (i <= digits)) (PreH9 : (((@Zlength Z) (left0)) = n)) (PreH10 : (((@Zlength Z) (right0)) = n)) (PreH11 : (MinisterPermutation left0 right0 l r )) (PreH12 : (increasing (hand_products (l) (r)) )) (PreH13 : (MinisterHandsBounded n l r )) (PreH14 : (DecimalRep i p 0 )) (PreH15 : (DecimalRep i q 0 )) (PreH16 : (DecimalRep i b 0 )),
  (IntArray.full product i ((@replace_Znth Z) (3) ((king ÷ 1000 )) (((@replace_Znth Z) (2) (((king ÷ 100 ) % ( 10 ) )) (((@replace_Znth Z) (1) (((king ÷ 10 ) % ( 10 ) )) (((@replace_Znth Z) (0) ((king % ( 10 ) )) (p)))))))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king" ) )) # Int  |-> king)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "product" ) )) # Ptr  |-> product)
  **  ((( &( "quotient" ) )) # Ptr  |-> quotient)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full left n l )
  **  (IntArray.full right n r )
  **  (IntArray.seg quotient 0 i q )
  **  (IntArray.seg best 0 i b )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition kings_game_safety_wit_28 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (left: Z) (right: Z) (product: Z) (quotient: Z) (best: Z) (l: (@list Z)) (r: (@list Z)) (p: (@list Z)) (b: (@list Z)) (answer: Z) (digits: Z) (i: Z) (output: (@list Z)) (output_2: (@list Z)) (output_3: (@list Z))  (PreH1 : (DecimalRep digits p (decimal_value (p)) )) (PreH2 : (DecimalRep digits output_3 ((decimal_value (p)) * (Znth i l 0) ) )) (PreH3 : (DecimalRep digits output (decimal_value (output)) )) (PreH4 : (DecimalRep digits b (decimal_value (b)) )) (PreH5 : (DecimalRep digits output_2 (Z.max ((decimal_value (output))) ((decimal_value (b)))) )) (PreH6 : (DecimalRep digits p (decimal_value (p)) )) (PreH7 : (DecimalRep digits output ((decimal_value (p)) ÷ (Znth i r 0) ) )) (PreH8 : (i < n)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= king)) (PreH12 : (king <= 9999)) (PreH13 : (digits = (4 * (n + 1 ) ))) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Z) (left0)) = n)) (PreH17 : (((@Zlength Z) (right0)) = n)) (PreH18 : (MinisterPermutation left0 right0 l r )) (PreH19 : (increasing (hand_products (l) (r)) )) (PreH20 : (MinisterHandsBounded n l r )) (PreH21 : (DecimalRep digits p (king * (left_product (l) (i)) ) )) (PreH22 : ((king * (left_product (l) (i)) ) < (Z.pow (10) ((4 * (i + 1 ) ))))) (PreH23 : (DecimalRep digits b answer )) (PreH24 : (RewardMaximum king l r i answer )),
  (IntArray.full product digits output_3 )
  **  (IntArray.full quotient digits output )
  **  (IntArray.full best digits output_2 )
  **  (IntArray.full right n r )
  **  ((( &( "b" ) )) # Int  |-> (Znth i r 0))
  **  (IntArray.full left n l )
  **  ((( &( "a" ) )) # Int  |-> (Znth i l 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king" ) )) # Int  |-> king)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "product" ) )) # Ptr  |-> product)
  **  ((( &( "quotient" ) )) # Ptr  |-> quotient)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition kings_game_safety_wit_29 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (left: Z) (right: Z) (product: Z) (quotient: Z) (best: Z) (l: (@list Z)) (r: (@list Z)) (p: (@list Z)) (b: (@list Z)) (answer: Z) (digits: Z) (i: Z) (output: (@list Z)) (output_2: (@list Z)) (output_3: (@list Z))  (PreH1 : (DecimalRep digits p (decimal_value (p)) )) (PreH2 : (DecimalRep digits output_3 ((decimal_value (p)) * (Znth i l 0) ) )) (PreH3 : (DecimalRep digits output (decimal_value (output)) )) (PreH4 : (DecimalRep digits b (decimal_value (b)) )) (PreH5 : (DecimalRep digits output_2 (Z.max ((decimal_value (output))) ((decimal_value (b)))) )) (PreH6 : (DecimalRep digits p (decimal_value (p)) )) (PreH7 : (DecimalRep digits output ((decimal_value (p)) ÷ (Znth i r 0) ) )) (PreH8 : (i < n)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= king)) (PreH12 : (king <= 9999)) (PreH13 : (digits = (4 * (n + 1 ) ))) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Z) (left0)) = n)) (PreH17 : (((@Zlength Z) (right0)) = n)) (PreH18 : (MinisterPermutation left0 right0 l r )) (PreH19 : (increasing (hand_products (l) (r)) )) (PreH20 : (MinisterHandsBounded n l r )) (PreH21 : (DecimalRep digits p (king * (left_product (l) (i)) ) )) (PreH22 : ((king * (left_product (l) (i)) ) < (Z.pow (10) ((4 * (i + 1 ) ))))) (PreH23 : (DecimalRep digits b answer )) (PreH24 : (RewardMaximum king l r i answer )),
  (IntArray.full product digits output_3 )
  **  (IntArray.full quotient digits output )
  **  (IntArray.full best digits output_2 )
  **  (IntArray.full right n r )
  **  ((( &( "b" ) )) # Int  |-> (Znth i r 0))
  **  (IntArray.full left n l )
  **  ((( &( "a" ) )) # Int  |-> (Znth i l 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king" ) )) # Int  |-> king)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "product" ) )) # Ptr  |-> product)
  **  ((( &( "quotient" ) )) # Ptr  |-> quotient)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition kings_game_entail_wit_1 :=
(
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (left: Z) (right: Z) (product: Z) (quotient: Z) (best: Z) (l: (@list Z)) (r: (@list Z))  (PreH1 : (((@Zlength Z) (left0)) = n)) (PreH2 : (((@Zlength Z) (right0)) = n)) (PreH3 : (MinisterPermutation left0 right0 l r )) (PreH4 : (increasing (hand_products (l) (r)) )) (PreH5 : (MinisterHandsBounded n l r )) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= king)) (PreH9 : (king <= 9999)) (PreH10 : (((@Zlength Z) (left0)) = n)) (PreH11 : (((@Zlength Z) (right0)) = n)) (PreH12 : (MinisterHandsBounded n left0 right0 )),
  (IntArray.full left n l )
  **  (IntArray.full right n r )
  **  (IntArray.undef_full product (4 * (n + 1 ) ) )
  **  (IntArray.undef_full quotient (4 * (n + 1 ) ) )
  **  (IntArray.undef_full best (4 * (n + 1 ) ) )
|--
  EX (l_2: (@list Z))  (r_2: (@list Z))  (p: (@list Z))  (q: (@list Z))  (b: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= king) ”
  &&  “ (king <= 9999) ”
  &&  “ ((4 * (n + 1 ) ) = (4 * (n + 1 ) )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (4 * (n + 1 ) )) ”
  &&  “ (((@Zlength Z) (left0)) = n) ”
  &&  “ (((@Zlength Z) (right0)) = n) ”
  &&  “ (MinisterPermutation left0 right0 l_2 r_2 ) ”
  &&  “ (increasing (hand_products (l_2) (r_2)) ) ”
  &&  “ (MinisterHandsBounded n l_2 r_2 ) ”
  &&  “ (DecimalRep 0 p 0 ) ”
  &&  “ (DecimalRep 0 q 0 ) ”
  &&  “ (DecimalRep 0 b 0 ) ”
  &&  (IntArray.full left n l_2 )
  **  (IntArray.full right n r_2 )
  **  (IntArray.seg product 0 0 p )
  **  (IntArray.undef_seg product 0 (4 * (n + 1 ) ) )
  **  (IntArray.seg quotient 0 0 q )
  **  (IntArray.undef_seg quotient 0 (4 * (n + 1 ) ) )
  **  (IntArray.seg best 0 0 b )
  **  (IntArray.undef_seg best 0 (4 * (n + 1 ) ) )
) \/
(
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (l: (@list Z)) (r: (@list Z))  (PreH1 : (((@Zlength Z) (left0)) = n)) (PreH2 : (((@Zlength Z) (right0)) = n)) (PreH3 : (MinisterPermutation left0 right0 l r )) (PreH4 : (increasing (hand_products (l) (r)) )) (PreH5 : (MinisterHandsBounded n l r )) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= king)) (PreH9 : (king <= 9999)) (PreH10 : (((@Zlength Z) (left0)) = n)) (PreH11 : (((@Zlength Z) (right0)) = n)) (PreH12 : (MinisterHandsBounded n left0 right0 )),
  TT && emp 
|--
  “ (DecimalRep 0 (@nil Z) 0 ) ”
  &&  “ (DecimalRep 0 (@nil Z) 0 ) ”
  &&  “ (DecimalRep 0 (@nil Z) 0 ) ”
  &&  emp
).

Definition kings_game_entail_wit_1_split_goal_1 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (l: (@list Z)) (r: (@list Z))  (PreH1 : (((@Zlength Z) (left0)) = n)) (PreH2 : (((@Zlength Z) (right0)) = n)) (PreH3 : (MinisterPermutation left0 right0 l r )) (PreH4 : (increasing (hand_products (l) (r)) )) (PreH5 : (MinisterHandsBounded n l r )) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= king)) (PreH9 : (king <= 9999)) (PreH10 : (((@Zlength Z) (left0)) = n)) (PreH11 : (((@Zlength Z) (right0)) = n)) (PreH12 : (MinisterHandsBounded n left0 right0 )),
  (DecimalRep 0 (@nil Z) 0 )
.

Definition kings_game_entail_wit_1_split_goal_2 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (l: (@list Z)) (r: (@list Z))  (PreH1 : (((@Zlength Z) (left0)) = n)) (PreH2 : (((@Zlength Z) (right0)) = n)) (PreH3 : (MinisterPermutation left0 right0 l r )) (PreH4 : (increasing (hand_products (l) (r)) )) (PreH5 : (MinisterHandsBounded n l r )) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= king)) (PreH9 : (king <= 9999)) (PreH10 : (((@Zlength Z) (left0)) = n)) (PreH11 : (((@Zlength Z) (right0)) = n)) (PreH12 : (MinisterHandsBounded n left0 right0 )),
  (DecimalRep 0 (@nil Z) 0 )
.

Definition kings_game_entail_wit_1_split_goal_3 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (l: (@list Z)) (r: (@list Z))  (PreH1 : (((@Zlength Z) (left0)) = n)) (PreH2 : (((@Zlength Z) (right0)) = n)) (PreH3 : (MinisterPermutation left0 right0 l r )) (PreH4 : (increasing (hand_products (l) (r)) )) (PreH5 : (MinisterHandsBounded n l r )) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= king)) (PreH9 : (king <= 9999)) (PreH10 : (((@Zlength Z) (left0)) = n)) (PreH11 : (((@Zlength Z) (right0)) = n)) (PreH12 : (MinisterHandsBounded n left0 right0 )),
  (DecimalRep 0 (@nil Z) 0 )
.

Definition kings_game_entail_wit_2 :=
(
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (left: Z) (right: Z) (product: Z) (quotient: Z) (best: Z) (l: (@list Z)) (r: (@list Z)) (p: (@list Z)) (q: (@list Z)) (b: (@list Z)) (digits: Z) (i: Z)  (PreH1 : (i < digits)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= king)) (PreH5 : (king <= 9999)) (PreH6 : (digits = (4 * (n + 1 ) ))) (PreH7 : (0 <= i)) (PreH8 : (i <= digits)) (PreH9 : (((@Zlength Z) (left0)) = n)) (PreH10 : (((@Zlength Z) (right0)) = n)) (PreH11 : (MinisterPermutation left0 right0 l r )) (PreH12 : (increasing (hand_products (l) (r)) )) (PreH13 : (MinisterHandsBounded n l r )) (PreH14 : (DecimalRep i p 0 )) (PreH15 : (DecimalRep i q 0 )) (PreH16 : (DecimalRep i b 0 )),
  (IntArray.seg best 0 (i + 1 ) ((@app Z) (b) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg best (i + 1 ) digits )
  **  (IntArray.seg quotient 0 (i + 1 ) ((@app Z) (q) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg quotient (i + 1 ) digits )
  **  (IntArray.seg product 0 (i + 1 ) ((@app Z) (p) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg product (i + 1 ) digits )
  **  (IntArray.full left n l )
  **  (IntArray.full right n r )
|--
  EX (l_2: (@list Z))  (r_2: (@list Z))  (p_2: (@list Z))  (q_2: (@list Z))  (b_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= king) ”
  &&  “ (king <= 9999) ”
  &&  “ (digits = (4 * (n + 1 ) )) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= digits) ”
  &&  “ (((@Zlength Z) (left0)) = n) ”
  &&  “ (((@Zlength Z) (right0)) = n) ”
  &&  “ (MinisterPermutation left0 right0 l_2 r_2 ) ”
  &&  “ (increasing (hand_products (l_2) (r_2)) ) ”
  &&  “ (MinisterHandsBounded n l_2 r_2 ) ”
  &&  “ (DecimalRep (i + 1 ) p_2 0 ) ”
  &&  “ (DecimalRep (i + 1 ) q_2 0 ) ”
  &&  “ (DecimalRep (i + 1 ) b_2 0 ) ”
  &&  (IntArray.full left n l_2 )
  **  (IntArray.full right n r_2 )
  **  (IntArray.seg product 0 (i + 1 ) p_2 )
  **  (IntArray.undef_seg product (i + 1 ) digits )
  **  (IntArray.seg quotient 0 (i + 1 ) q_2 )
  **  (IntArray.undef_seg quotient (i + 1 ) digits )
  **  (IntArray.seg best 0 (i + 1 ) b_2 )
  **  (IntArray.undef_seg best (i + 1 ) digits )
) \/
(
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (l: (@list Z)) (r: (@list Z)) (p: (@list Z)) (q: (@list Z)) (b: (@list Z)) (digits: Z) (i: Z)  (PreH1 : (i < digits)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= king)) (PreH5 : (king <= 9999)) (PreH6 : (digits = (4 * (n + 1 ) ))) (PreH7 : (0 <= i)) (PreH8 : (i <= digits)) (PreH9 : (((@Zlength Z) (left0)) = n)) (PreH10 : (((@Zlength Z) (right0)) = n)) (PreH11 : (MinisterPermutation left0 right0 l r )) (PreH12 : (increasing (hand_products (l) (r)) )) (PreH13 : (MinisterHandsBounded n l r )) (PreH14 : (DecimalRep i p 0 )) (PreH15 : (DecimalRep i q 0 )) (PreH16 : (DecimalRep i b 0 )),
  TT && emp 
|--
  “ (DecimalRep (i + 1 ) ((@app Z) (b) (((@cons Z) (0) ((@nil Z))))) 0 ) ”
  &&  “ (DecimalRep (i + 1 ) ((@app Z) (q) (((@cons Z) (0) ((@nil Z))))) 0 ) ”
  &&  “ (DecimalRep (i + 1 ) ((@app Z) (p) (((@cons Z) (0) ((@nil Z))))) 0 ) ”
  &&  emp
).

Definition kings_game_entail_wit_2_split_goal_1 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (l: (@list Z)) (r: (@list Z)) (p: (@list Z)) (q: (@list Z)) (b: (@list Z)) (digits: Z) (i: Z)  (PreH1 : (i < digits)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= king)) (PreH5 : (king <= 9999)) (PreH6 : (digits = (4 * (n + 1 ) ))) (PreH7 : (0 <= i)) (PreH8 : (i <= digits)) (PreH9 : (((@Zlength Z) (left0)) = n)) (PreH10 : (((@Zlength Z) (right0)) = n)) (PreH11 : (MinisterPermutation left0 right0 l r )) (PreH12 : (increasing (hand_products (l) (r)) )) (PreH13 : (MinisterHandsBounded n l r )) (PreH14 : (DecimalRep i p 0 )) (PreH15 : (DecimalRep i q 0 )) (PreH16 : (DecimalRep i b 0 )),
  (DecimalRep (i + 1 ) ((@app Z) (b) (((@cons Z) (0) ((@nil Z))))) 0 )
.

Definition kings_game_entail_wit_2_split_goal_2 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (l: (@list Z)) (r: (@list Z)) (p: (@list Z)) (q: (@list Z)) (b: (@list Z)) (digits: Z) (i: Z)  (PreH1 : (i < digits)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= king)) (PreH5 : (king <= 9999)) (PreH6 : (digits = (4 * (n + 1 ) ))) (PreH7 : (0 <= i)) (PreH8 : (i <= digits)) (PreH9 : (((@Zlength Z) (left0)) = n)) (PreH10 : (((@Zlength Z) (right0)) = n)) (PreH11 : (MinisterPermutation left0 right0 l r )) (PreH12 : (increasing (hand_products (l) (r)) )) (PreH13 : (MinisterHandsBounded n l r )) (PreH14 : (DecimalRep i p 0 )) (PreH15 : (DecimalRep i q 0 )) (PreH16 : (DecimalRep i b 0 )),
  (DecimalRep (i + 1 ) ((@app Z) (q) (((@cons Z) (0) ((@nil Z))))) 0 )
.

Definition kings_game_entail_wit_2_split_goal_3 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (l: (@list Z)) (r: (@list Z)) (p: (@list Z)) (q: (@list Z)) (b: (@list Z)) (digits: Z) (i: Z)  (PreH1 : (i < digits)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= king)) (PreH5 : (king <= 9999)) (PreH6 : (digits = (4 * (n + 1 ) ))) (PreH7 : (0 <= i)) (PreH8 : (i <= digits)) (PreH9 : (((@Zlength Z) (left0)) = n)) (PreH10 : (((@Zlength Z) (right0)) = n)) (PreH11 : (MinisterPermutation left0 right0 l r )) (PreH12 : (increasing (hand_products (l) (r)) )) (PreH13 : (MinisterHandsBounded n l r )) (PreH14 : (DecimalRep i p 0 )) (PreH15 : (DecimalRep i q 0 )) (PreH16 : (DecimalRep i b 0 )),
  (DecimalRep (i + 1 ) ((@app Z) (p) (((@cons Z) (0) ((@nil Z))))) 0 )
.

Definition kings_game_entail_wit_3 :=
(
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (left: Z) (right: Z) (product: Z) (quotient: Z) (best: Z) (l: (@list Z)) (r: (@list Z)) (p: (@list Z)) (q: (@list Z)) (b: (@list Z)) (digits: Z) (i: Z)  (PreH1 : (i >= digits)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= king)) (PreH5 : (king <= 9999)) (PreH6 : (digits = (4 * (n + 1 ) ))) (PreH7 : (0 <= i)) (PreH8 : (i <= digits)) (PreH9 : (((@Zlength Z) (left0)) = n)) (PreH10 : (((@Zlength Z) (right0)) = n)) (PreH11 : (MinisterPermutation left0 right0 l r )) (PreH12 : (increasing (hand_products (l) (r)) )) (PreH13 : (MinisterHandsBounded n l r )) (PreH14 : (DecimalRep i p 0 )) (PreH15 : (DecimalRep i q 0 )) (PreH16 : (DecimalRep i b 0 )),
  (IntArray.full product i ((@replace_Znth Z) (3) ((king ÷ 1000 )) (((@replace_Znth Z) (2) (((king ÷ 100 ) % ( 10 ) )) (((@replace_Znth Z) (1) (((king ÷ 10 ) % ( 10 ) )) (((@replace_Znth Z) (0) ((king % ( 10 ) )) (p)))))))) )
  **  (IntArray.full left n l )
  **  (IntArray.full right n r )
  **  (IntArray.seg quotient 0 i q )
  **  (IntArray.seg best 0 i b )
|--
  EX (l_2: (@list Z))  (r_2: (@list Z))  (p_2: (@list Z))  (q_2: (@list Z))  (b_2: (@list Z))  (answer: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= king) ”
  &&  “ (king <= 9999) ”
  &&  “ (digits = (4 * (n + 1 ) )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (((@Zlength Z) (left0)) = n) ”
  &&  “ (((@Zlength Z) (right0)) = n) ”
  &&  “ (MinisterPermutation left0 right0 l_2 r_2 ) ”
  &&  “ (increasing (hand_products (l_2) (r_2)) ) ”
  &&  “ (MinisterHandsBounded n l_2 r_2 ) ”
  &&  “ (DecimalRep digits p_2 (king * (left_product (l_2) (0)) ) ) ”
  &&  “ ((king * (left_product (l_2) (0)) ) < (Z.pow (10) ((4 * (0 + 1 ) )))) ”
  &&  “ (DecimalRep digits b_2 answer ) ”
  &&  “ (RewardMaximum king l_2 r_2 0 answer ) ”
  &&  (IntArray.full left n l_2 )
  **  (IntArray.full right n r_2 )
  **  (IntArray.full product digits p_2 )
  **  (IntArray.full quotient digits q_2 )
  **  (IntArray.full best digits b_2 )
) \/
(
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (product: Z) (l: (@list Z)) (r: (@list Z)) (p: (@list Z)) (q: (@list Z)) (b: (@list Z)) (digits: Z) (i: Z)  (PreH1 : (i >= digits)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= king)) (PreH5 : (king <= 9999)) (PreH6 : (digits = (4 * (n + 1 ) ))) (PreH7 : (0 <= i)) (PreH8 : (i <= digits)) (PreH9 : (((@Zlength Z) (left0)) = n)) (PreH10 : (((@Zlength Z) (right0)) = n)) (PreH11 : (MinisterPermutation left0 right0 l r )) (PreH12 : (increasing (hand_products (l) (r)) )) (PreH13 : (MinisterHandsBounded n l r )) (PreH14 : (DecimalRep i p 0 )) (PreH15 : (DecimalRep i q 0 )) (PreH16 : (DecimalRep i b 0 )),
  (IntArray.full product i ((@replace_Znth Z) (3) ((king ÷ 1000 )) (((@replace_Znth Z) (2) (((king ÷ 100 ) % ( 10 ) )) (((@replace_Znth Z) (1) (((king ÷ 10 ) % ( 10 ) )) (((@replace_Znth Z) (0) ((king % ( 10 ) )) (p)))))))) )
|--
  EX (p_2: (@list Z))  (answer: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= king) ”
  &&  “ (king <= 9999) ”
  &&  “ (digits = (4 * (n + 1 ) )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (((@Zlength Z) (left0)) = n) ”
  &&  “ (((@Zlength Z) (right0)) = n) ”
  &&  “ (MinisterPermutation left0 right0 l r ) ”
  &&  “ (increasing (hand_products (l) (r)) ) ”
  &&  “ (MinisterHandsBounded n l r ) ”
  &&  “ (DecimalRep digits p_2 (king * (left_product (l) (0)) ) ) ”
  &&  “ ((king * (left_product (l) (0)) ) < (Z.pow (10) ((4 * (0 + 1 ) )))) ”
  &&  “ (DecimalRep digits b answer ) ”
  &&  “ (RewardMaximum king l r 0 answer ) ”
  &&  (IntArray.full product digits p_2 )
).

Definition kings_game_entail_wit_4 :=
(
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (left: Z) (right: Z) (product: Z) (quotient: Z) (best: Z) (l: (@list Z)) (r: (@list Z)) (p: (@list Z)) (b: (@list Z)) (answer: Z) (digits: Z) (i: Z) (output: (@list Z)) (output_2: (@list Z)) (output_3: (@list Z))  (PreH1 : (DecimalRep digits p (decimal_value (p)) )) (PreH2 : (DecimalRep digits output_3 ((decimal_value (p)) * (Znth i l 0) ) )) (PreH3 : (DecimalRep digits output (decimal_value (output)) )) (PreH4 : (DecimalRep digits b (decimal_value (b)) )) (PreH5 : (DecimalRep digits output_2 (Z.max ((decimal_value (output))) ((decimal_value (b)))) )) (PreH6 : (DecimalRep digits p (decimal_value (p)) )) (PreH7 : (DecimalRep digits output ((decimal_value (p)) ÷ (Znth i r 0) ) )) (PreH8 : (i < n)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= king)) (PreH12 : (king <= 9999)) (PreH13 : (digits = (4 * (n + 1 ) ))) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Z) (left0)) = n)) (PreH17 : (((@Zlength Z) (right0)) = n)) (PreH18 : (MinisterPermutation left0 right0 l r )) (PreH19 : (increasing (hand_products (l) (r)) )) (PreH20 : (MinisterHandsBounded n l r )) (PreH21 : (DecimalRep digits p (king * (left_product (l) (i)) ) )) (PreH22 : ((king * (left_product (l) (i)) ) < (Z.pow (10) ((4 * (i + 1 ) ))))) (PreH23 : (DecimalRep digits b answer )) (PreH24 : (RewardMaximum king l r i answer )),
  (IntArray.full product digits output_3 )
  **  (IntArray.full quotient digits output )
  **  (IntArray.full best digits output_2 )
  **  (IntArray.full right n r )
  **  (IntArray.full left n l )
|--
  EX (l_2: (@list Z))  (r_2: (@list Z))  (p_2: (@list Z))  (q: (@list Z))  (b_2: (@list Z))  (answer_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= king) ”
  &&  “ (king <= 9999) ”
  &&  “ (digits = (4 * (n + 1 ) )) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (left0)) = n) ”
  &&  “ (((@Zlength Z) (right0)) = n) ”
  &&  “ (MinisterPermutation left0 right0 l_2 r_2 ) ”
  &&  “ (increasing (hand_products (l_2) (r_2)) ) ”
  &&  “ (MinisterHandsBounded n l_2 r_2 ) ”
  &&  “ (DecimalRep digits p_2 (king * (left_product (l_2) ((i + 1 ))) ) ) ”
  &&  “ ((king * (left_product (l_2) ((i + 1 ))) ) < (Z.pow (10) ((4 * ((i + 1 ) + 1 ) )))) ”
  &&  “ (DecimalRep digits b_2 answer_2 ) ”
  &&  “ (RewardMaximum king l_2 r_2 (i + 1 ) answer_2 ) ”
  &&  (IntArray.full left n l_2 )
  **  (IntArray.full right n r_2 )
  **  (IntArray.full product digits p_2 )
  **  (IntArray.full quotient digits q )
  **  (IntArray.full best digits b_2 )
) \/
(
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (l: (@list Z)) (r: (@list Z)) (p: (@list Z)) (b: (@list Z)) (answer: Z) (digits: Z) (i: Z) (output: (@list Z)) (output_2: (@list Z)) (output_3: (@list Z))  (PreH1 : (DecimalRep digits p (decimal_value (p)) )) (PreH2 : (DecimalRep digits output_3 ((decimal_value (p)) * (Znth i l 0) ) )) (PreH3 : (DecimalRep digits output (decimal_value (output)) )) (PreH4 : (DecimalRep digits b (decimal_value (b)) )) (PreH5 : (DecimalRep digits output_2 (Z.max ((decimal_value (output))) ((decimal_value (b)))) )) (PreH6 : (DecimalRep digits p (decimal_value (p)) )) (PreH7 : (DecimalRep digits output ((decimal_value (p)) ÷ (Znth i r 0) ) )) (PreH8 : (i < n)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= king)) (PreH12 : (king <= 9999)) (PreH13 : (digits = (4 * (n + 1 ) ))) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Z) (left0)) = n)) (PreH17 : (((@Zlength Z) (right0)) = n)) (PreH18 : (MinisterPermutation left0 right0 l r )) (PreH19 : (increasing (hand_products (l) (r)) )) (PreH20 : (MinisterHandsBounded n l r )) (PreH21 : (DecimalRep digits p (king * (left_product (l) (i)) ) )) (PreH22 : ((king * (left_product (l) (i)) ) < (Z.pow (10) ((4 * (i + 1 ) ))))) (PreH23 : (DecimalRep digits b answer )) (PreH24 : (RewardMaximum king l r i answer )),
  TT && emp 
|--
  EX (answer_2: Z) ,
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= ((@Zlength Z) (left0))) ”
  &&  “ (DecimalRep (4 * (((@Zlength Z) (left0)) + 1 ) ) output_3 (king * (left_product (l) ((i + 1 ))) ) ) ”
  &&  “ ((king * (left_product (l) ((i + 1 ))) ) < (Z.pow (10) ((4 * ((i + 1 ) + 1 ) )))) ”
  &&  “ (DecimalRep (4 * (((@Zlength Z) (left0)) + 1 ) ) output_2 answer_2 ) ”
  &&  “ (RewardMaximum king l r (i + 1 ) answer_2 ) ”
  &&  emp
).

Definition kings_game_return_wit_1 :=
(
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (left: Z) (right: Z) (product: Z) (quotient: Z) (best: Z) (l: (@list Z)) (r: (@list Z)) (p: (@list Z)) (q: (@list Z)) (b: (@list Z)) (answer: Z) (digits: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= king)) (PreH5 : (king <= 9999)) (PreH6 : (digits = (4 * (n + 1 ) ))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (left0)) = n)) (PreH10 : (((@Zlength Z) (right0)) = n)) (PreH11 : (MinisterPermutation left0 right0 l r )) (PreH12 : (increasing (hand_products (l) (r)) )) (PreH13 : (MinisterHandsBounded n l r )) (PreH14 : (DecimalRep digits p (king * (left_product (l) (i)) ) )) (PreH15 : ((king * (left_product (l) (i)) ) < (Z.pow (10) ((4 * (i + 1 ) ))))) (PreH16 : (DecimalRep digits b answer )) (PreH17 : (RewardMaximum king l r i answer )),
  (IntArray.full left n l )
  **  (IntArray.full right n r )
  **  (IntArray.full product digits p )
  **  (IntArray.full quotient digits q )
  **  (IntArray.full best digits b )
|--
  EX (l_2: (@list Z))  (r_2: (@list Z))  (p_2: (@list Z))  (q_2: (@list Z))  (b_2: (@list Z))  (answer_2: Z) ,
  “ (((@Zlength Z) (left0)) = n) ”
  &&  “ (((@Zlength Z) (right0)) = n) ”
  &&  “ (KingsGameSpec king left0 right0 answer_2 ) ”
  &&  “ (DecimalRep (4 * (n + 1 ) ) b_2 answer_2 ) ”
  &&  (IntArray.full left n l_2 )
  **  (IntArray.full right n r_2 )
  **  (IntArray.full product (4 * (n + 1 ) ) p_2 )
  **  (IntArray.full quotient (4 * (n + 1 ) ) q_2 )
  **  (IntArray.full best (4 * (n + 1 ) ) b_2 )
) \/
(
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (product: Z) (quotient: Z) (best: Z) (l: (@list Z)) (r: (@list Z)) (p: (@list Z)) (q: (@list Z)) (b: (@list Z)) (answer: Z) (digits: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= king)) (PreH5 : (king <= 9999)) (PreH6 : (digits = (4 * (n + 1 ) ))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (left0)) = n)) (PreH10 : (((@Zlength Z) (right0)) = n)) (PreH11 : (MinisterPermutation left0 right0 l r )) (PreH12 : (increasing (hand_products (l) (r)) )) (PreH13 : (MinisterHandsBounded n l r )) (PreH14 : (DecimalRep digits p (king * (left_product (l) (i)) ) )) (PreH15 : ((king * (left_product (l) (i)) ) < (Z.pow (10) ((4 * (i + 1 ) ))))) (PreH16 : (DecimalRep digits b answer )) (PreH17 : (RewardMaximum king l r i answer )),
  (IntArray.full product digits p )
  **  (IntArray.full quotient digits q )
  **  (IntArray.full best digits b )
|--
  EX (p_2: (@list Z))  (q_2: (@list Z))  (b_2: (@list Z))  (answer_2: Z) ,
  “ (((@Zlength Z) (left0)) = n) ”
  &&  “ (((@Zlength Z) (right0)) = n) ”
  &&  “ (KingsGameSpec king left0 right0 answer_2 ) ”
  &&  “ (DecimalRep (4 * (n + 1 ) ) b_2 answer_2 ) ”
  &&  (IntArray.full product (4 * (n + 1 ) ) p_2 )
  **  (IntArray.full quotient (4 * (n + 1 ) ) q_2 )
  **  (IntArray.full best (4 * (n + 1 ) ) b_2 )
).

Definition kings_game_partial_solve_wit_1 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (left: Z) (right: Z) (product: Z) (quotient: Z) (best: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (1 <= king)) (PreH4 : (king <= 9999)) (PreH5 : (((@Zlength Z) (left0)) = n)) (PreH6 : (((@Zlength Z) (right0)) = n)) (PreH7 : (MinisterHandsBounded n left0 right0 )),
  (IntArray.full left n left0 )
  **  (IntArray.full right n right0 )
  **  (IntArray.undef_full product (4 * (n + 1 ) ) )
  **  (IntArray.undef_full quotient (4 * (n + 1 ) ) )
  **  (IntArray.undef_full best (4 * (n + 1 ) ) )
|--
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (left0)) = n) ”
  &&  “ (((@Zlength Z) (right0)) = n) ”
  &&  “ (MinisterHandsBounded n left0 right0 ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= king) ”
  &&  “ (king <= 9999) ”
  &&  “ (((@Zlength Z) (left0)) = n) ”
  &&  “ (((@Zlength Z) (right0)) = n) ”
  &&  “ (MinisterHandsBounded n left0 right0 ) ”
  &&  (IntArray.full left n left0 )
  **  (IntArray.full right n right0 )
  **  (IntArray.undef_full product (4 * (n + 1 ) ) )
  **  (IntArray.undef_full quotient (4 * (n + 1 ) ) )
  **  (IntArray.undef_full best (4 * (n + 1 ) ) )
.

Definition kings_game_partial_solve_wit_2 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (left: Z) (right: Z) (product: Z) (quotient: Z) (best: Z) (l: (@list Z)) (r: (@list Z)) (p: (@list Z)) (q: (@list Z)) (b: (@list Z)) (digits: Z) (i: Z)  (PreH1 : (i < digits)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= king)) (PreH5 : (king <= 9999)) (PreH6 : (digits = (4 * (n + 1 ) ))) (PreH7 : (0 <= i)) (PreH8 : (i <= digits)) (PreH9 : (((@Zlength Z) (left0)) = n)) (PreH10 : (((@Zlength Z) (right0)) = n)) (PreH11 : (MinisterPermutation left0 right0 l r )) (PreH12 : (increasing (hand_products (l) (r)) )) (PreH13 : (MinisterHandsBounded n l r )) (PreH14 : (DecimalRep i p 0 )) (PreH15 : (DecimalRep i q 0 )) (PreH16 : (DecimalRep i b 0 )),
  (IntArray.full left n l )
  **  (IntArray.full right n r )
  **  (IntArray.seg product 0 i p )
  **  (IntArray.undef_seg product i digits )
  **  (IntArray.seg quotient 0 i q )
  **  (IntArray.undef_seg quotient i digits )
  **  (IntArray.seg best 0 i b )
  **  (IntArray.undef_seg best i digits )
|--
  “ (i < digits) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= king) ”
  &&  “ (king <= 9999) ”
  &&  “ (digits = (4 * (n + 1 ) )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= digits) ”
  &&  “ (((@Zlength Z) (left0)) = n) ”
  &&  “ (((@Zlength Z) (right0)) = n) ”
  &&  “ (MinisterPermutation left0 right0 l r ) ”
  &&  “ (increasing (hand_products (l) (r)) ) ”
  &&  “ (MinisterHandsBounded n l r ) ”
  &&  “ (DecimalRep i p 0 ) ”
  &&  “ (DecimalRep i q 0 ) ”
  &&  “ (DecimalRep i b 0 ) ”
  &&  (((product + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg product (i + 1 ) digits )
  **  (IntArray.full left n l )
  **  (IntArray.full right n r )
  **  (IntArray.seg product 0 i p )
  **  (IntArray.seg quotient 0 i q )
  **  (IntArray.undef_seg quotient i digits )
  **  (IntArray.seg best 0 i b )
  **  (IntArray.undef_seg best i digits )
.

Definition kings_game_partial_solve_wit_3 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (left: Z) (right: Z) (product: Z) (quotient: Z) (best: Z) (l: (@list Z)) (r: (@list Z)) (p: (@list Z)) (q: (@list Z)) (b: (@list Z)) (digits: Z) (i: Z)  (PreH1 : (i < digits)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= king)) (PreH5 : (king <= 9999)) (PreH6 : (digits = (4 * (n + 1 ) ))) (PreH7 : (0 <= i)) (PreH8 : (i <= digits)) (PreH9 : (((@Zlength Z) (left0)) = n)) (PreH10 : (((@Zlength Z) (right0)) = n)) (PreH11 : (MinisterPermutation left0 right0 l r )) (PreH12 : (increasing (hand_products (l) (r)) )) (PreH13 : (MinisterHandsBounded n l r )) (PreH14 : (DecimalRep i p 0 )) (PreH15 : (DecimalRep i q 0 )) (PreH16 : (DecimalRep i b 0 )),
  (IntArray.seg product 0 (i + 1 ) ((@app Z) (p) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg product (i + 1 ) digits )
  **  (IntArray.full left n l )
  **  (IntArray.full right n r )
  **  (IntArray.seg quotient 0 i q )
  **  (IntArray.undef_seg quotient i digits )
  **  (IntArray.seg best 0 i b )
  **  (IntArray.undef_seg best i digits )
|--
  “ (i < digits) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= king) ”
  &&  “ (king <= 9999) ”
  &&  “ (digits = (4 * (n + 1 ) )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= digits) ”
  &&  “ (((@Zlength Z) (left0)) = n) ”
  &&  “ (((@Zlength Z) (right0)) = n) ”
  &&  “ (MinisterPermutation left0 right0 l r ) ”
  &&  “ (increasing (hand_products (l) (r)) ) ”
  &&  “ (MinisterHandsBounded n l r ) ”
  &&  “ (DecimalRep i p 0 ) ”
  &&  “ (DecimalRep i q 0 ) ”
  &&  “ (DecimalRep i b 0 ) ”
  &&  (((quotient + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg quotient (i + 1 ) digits )
  **  (IntArray.seg product 0 (i + 1 ) ((@app Z) (p) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg product (i + 1 ) digits )
  **  (IntArray.full left n l )
  **  (IntArray.full right n r )
  **  (IntArray.seg quotient 0 i q )
  **  (IntArray.seg best 0 i b )
  **  (IntArray.undef_seg best i digits )
.

Definition kings_game_partial_solve_wit_4 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (left: Z) (right: Z) (product: Z) (quotient: Z) (best: Z) (l: (@list Z)) (r: (@list Z)) (p: (@list Z)) (q: (@list Z)) (b: (@list Z)) (digits: Z) (i: Z)  (PreH1 : (i < digits)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= king)) (PreH5 : (king <= 9999)) (PreH6 : (digits = (4 * (n + 1 ) ))) (PreH7 : (0 <= i)) (PreH8 : (i <= digits)) (PreH9 : (((@Zlength Z) (left0)) = n)) (PreH10 : (((@Zlength Z) (right0)) = n)) (PreH11 : (MinisterPermutation left0 right0 l r )) (PreH12 : (increasing (hand_products (l) (r)) )) (PreH13 : (MinisterHandsBounded n l r )) (PreH14 : (DecimalRep i p 0 )) (PreH15 : (DecimalRep i q 0 )) (PreH16 : (DecimalRep i b 0 )),
  (IntArray.seg quotient 0 (i + 1 ) ((@app Z) (q) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg quotient (i + 1 ) digits )
  **  (IntArray.seg product 0 (i + 1 ) ((@app Z) (p) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg product (i + 1 ) digits )
  **  (IntArray.full left n l )
  **  (IntArray.full right n r )
  **  (IntArray.seg best 0 i b )
  **  (IntArray.undef_seg best i digits )
|--
  “ (i < digits) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= king) ”
  &&  “ (king <= 9999) ”
  &&  “ (digits = (4 * (n + 1 ) )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= digits) ”
  &&  “ (((@Zlength Z) (left0)) = n) ”
  &&  “ (((@Zlength Z) (right0)) = n) ”
  &&  “ (MinisterPermutation left0 right0 l r ) ”
  &&  “ (increasing (hand_products (l) (r)) ) ”
  &&  “ (MinisterHandsBounded n l r ) ”
  &&  “ (DecimalRep i p 0 ) ”
  &&  “ (DecimalRep i q 0 ) ”
  &&  “ (DecimalRep i b 0 ) ”
  &&  (((best + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg best (i + 1 ) digits )
  **  (IntArray.seg quotient 0 (i + 1 ) ((@app Z) (q) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg quotient (i + 1 ) digits )
  **  (IntArray.seg product 0 (i + 1 ) ((@app Z) (p) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg product (i + 1 ) digits )
  **  (IntArray.full left n l )
  **  (IntArray.full right n r )
  **  (IntArray.seg best 0 i b )
.

Definition kings_game_partial_solve_wit_5 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (left: Z) (right: Z) (product: Z) (quotient: Z) (best: Z) (l: (@list Z)) (r: (@list Z)) (p: (@list Z)) (q: (@list Z)) (b: (@list Z)) (digits: Z) (i: Z)  (PreH1 : (i >= digits)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= king)) (PreH5 : (king <= 9999)) (PreH6 : (digits = (4 * (n + 1 ) ))) (PreH7 : (0 <= i)) (PreH8 : (i <= digits)) (PreH9 : (((@Zlength Z) (left0)) = n)) (PreH10 : (((@Zlength Z) (right0)) = n)) (PreH11 : (MinisterPermutation left0 right0 l r )) (PreH12 : (increasing (hand_products (l) (r)) )) (PreH13 : (MinisterHandsBounded n l r )) (PreH14 : (DecimalRep i p 0 )) (PreH15 : (DecimalRep i q 0 )) (PreH16 : (DecimalRep i b 0 )),
  (IntArray.full left n l )
  **  (IntArray.full right n r )
  **  (IntArray.seg product 0 i p )
  **  (IntArray.undef_seg product i digits )
  **  (IntArray.seg quotient 0 i q )
  **  (IntArray.undef_seg quotient i digits )
  **  (IntArray.seg best 0 i b )
  **  (IntArray.undef_seg best i digits )
|--
  “ (i >= digits) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= king) ”
  &&  “ (king <= 9999) ”
  &&  “ (digits = (4 * (n + 1 ) )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= digits) ”
  &&  “ (((@Zlength Z) (left0)) = n) ”
  &&  “ (((@Zlength Z) (right0)) = n) ”
  &&  “ (MinisterPermutation left0 right0 l r ) ”
  &&  “ (increasing (hand_products (l) (r)) ) ”
  &&  “ (MinisterHandsBounded n l r ) ”
  &&  “ (DecimalRep i p 0 ) ”
  &&  “ (DecimalRep i q 0 ) ”
  &&  “ (DecimalRep i b 0 ) ”
  &&  (((product + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i product 0 0 i p )
  **  (IntArray.full left n l )
  **  (IntArray.full right n r )
  **  (IntArray.seg quotient 0 i q )
  **  (IntArray.seg best 0 i b )
.

Definition kings_game_partial_solve_wit_6 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (left: Z) (right: Z) (product: Z) (quotient: Z) (best: Z) (l: (@list Z)) (r: (@list Z)) (p: (@list Z)) (q: (@list Z)) (b: (@list Z)) (digits: Z) (i: Z)  (PreH1 : (i >= digits)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= king)) (PreH5 : (king <= 9999)) (PreH6 : (digits = (4 * (n + 1 ) ))) (PreH7 : (0 <= i)) (PreH8 : (i <= digits)) (PreH9 : (((@Zlength Z) (left0)) = n)) (PreH10 : (((@Zlength Z) (right0)) = n)) (PreH11 : (MinisterPermutation left0 right0 l r )) (PreH12 : (increasing (hand_products (l) (r)) )) (PreH13 : (MinisterHandsBounded n l r )) (PreH14 : (DecimalRep i p 0 )) (PreH15 : (DecimalRep i q 0 )) (PreH16 : (DecimalRep i b 0 )),
  (IntArray.full product i ((@replace_Znth Z) (0) ((king % ( 10 ) )) (p)) )
  **  (IntArray.full left n l )
  **  (IntArray.full right n r )
  **  (IntArray.seg quotient 0 i q )
  **  (IntArray.seg best 0 i b )
|--
  “ (i >= digits) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= king) ”
  &&  “ (king <= 9999) ”
  &&  “ (digits = (4 * (n + 1 ) )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= digits) ”
  &&  “ (((@Zlength Z) (left0)) = n) ”
  &&  “ (((@Zlength Z) (right0)) = n) ”
  &&  “ (MinisterPermutation left0 right0 l r ) ”
  &&  “ (increasing (hand_products (l) (r)) ) ”
  &&  “ (MinisterHandsBounded n l r ) ”
  &&  “ (DecimalRep i p 0 ) ”
  &&  “ (DecimalRep i q 0 ) ”
  &&  “ (DecimalRep i b 0 ) ”
  &&  (((product + (1 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i product 1 0 i ((@replace_Znth Z) (0) ((king % ( 10 ) )) (p)) )
  **  (IntArray.full left n l )
  **  (IntArray.full right n r )
  **  (IntArray.seg quotient 0 i q )
  **  (IntArray.seg best 0 i b )
.

Definition kings_game_partial_solve_wit_7 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (left: Z) (right: Z) (product: Z) (quotient: Z) (best: Z) (l: (@list Z)) (r: (@list Z)) (p: (@list Z)) (q: (@list Z)) (b: (@list Z)) (digits: Z) (i: Z)  (PreH1 : (i >= digits)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= king)) (PreH5 : (king <= 9999)) (PreH6 : (digits = (4 * (n + 1 ) ))) (PreH7 : (0 <= i)) (PreH8 : (i <= digits)) (PreH9 : (((@Zlength Z) (left0)) = n)) (PreH10 : (((@Zlength Z) (right0)) = n)) (PreH11 : (MinisterPermutation left0 right0 l r )) (PreH12 : (increasing (hand_products (l) (r)) )) (PreH13 : (MinisterHandsBounded n l r )) (PreH14 : (DecimalRep i p 0 )) (PreH15 : (DecimalRep i q 0 )) (PreH16 : (DecimalRep i b 0 )),
  (IntArray.full product i ((@replace_Znth Z) (1) (((king ÷ 10 ) % ( 10 ) )) (((@replace_Znth Z) (0) ((king % ( 10 ) )) (p)))) )
  **  (IntArray.full left n l )
  **  (IntArray.full right n r )
  **  (IntArray.seg quotient 0 i q )
  **  (IntArray.seg best 0 i b )
|--
  “ (i >= digits) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= king) ”
  &&  “ (king <= 9999) ”
  &&  “ (digits = (4 * (n + 1 ) )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= digits) ”
  &&  “ (((@Zlength Z) (left0)) = n) ”
  &&  “ (((@Zlength Z) (right0)) = n) ”
  &&  “ (MinisterPermutation left0 right0 l r ) ”
  &&  “ (increasing (hand_products (l) (r)) ) ”
  &&  “ (MinisterHandsBounded n l r ) ”
  &&  “ (DecimalRep i p 0 ) ”
  &&  “ (DecimalRep i q 0 ) ”
  &&  “ (DecimalRep i b 0 ) ”
  &&  (((product + (2 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i product 2 0 i ((@replace_Znth Z) (1) (((king ÷ 10 ) % ( 10 ) )) (((@replace_Znth Z) (0) ((king % ( 10 ) )) (p)))) )
  **  (IntArray.full left n l )
  **  (IntArray.full right n r )
  **  (IntArray.seg quotient 0 i q )
  **  (IntArray.seg best 0 i b )
.

Definition kings_game_partial_solve_wit_8 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (left: Z) (right: Z) (product: Z) (quotient: Z) (best: Z) (l: (@list Z)) (r: (@list Z)) (p: (@list Z)) (q: (@list Z)) (b: (@list Z)) (digits: Z) (i: Z)  (PreH1 : (i >= digits)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= king)) (PreH5 : (king <= 9999)) (PreH6 : (digits = (4 * (n + 1 ) ))) (PreH7 : (0 <= i)) (PreH8 : (i <= digits)) (PreH9 : (((@Zlength Z) (left0)) = n)) (PreH10 : (((@Zlength Z) (right0)) = n)) (PreH11 : (MinisterPermutation left0 right0 l r )) (PreH12 : (increasing (hand_products (l) (r)) )) (PreH13 : (MinisterHandsBounded n l r )) (PreH14 : (DecimalRep i p 0 )) (PreH15 : (DecimalRep i q 0 )) (PreH16 : (DecimalRep i b 0 )),
  (IntArray.full product i ((@replace_Znth Z) (2) (((king ÷ 100 ) % ( 10 ) )) (((@replace_Znth Z) (1) (((king ÷ 10 ) % ( 10 ) )) (((@replace_Znth Z) (0) ((king % ( 10 ) )) (p)))))) )
  **  (IntArray.full left n l )
  **  (IntArray.full right n r )
  **  (IntArray.seg quotient 0 i q )
  **  (IntArray.seg best 0 i b )
|--
  “ (i >= digits) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= king) ”
  &&  “ (king <= 9999) ”
  &&  “ (digits = (4 * (n + 1 ) )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= digits) ”
  &&  “ (((@Zlength Z) (left0)) = n) ”
  &&  “ (((@Zlength Z) (right0)) = n) ”
  &&  “ (MinisterPermutation left0 right0 l r ) ”
  &&  “ (increasing (hand_products (l) (r)) ) ”
  &&  “ (MinisterHandsBounded n l r ) ”
  &&  “ (DecimalRep i p 0 ) ”
  &&  “ (DecimalRep i q 0 ) ”
  &&  “ (DecimalRep i b 0 ) ”
  &&  (((product + (3 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i product 3 0 i ((@replace_Znth Z) (2) (((king ÷ 100 ) % ( 10 ) )) (((@replace_Znth Z) (1) (((king ÷ 10 ) % ( 10 ) )) (((@replace_Znth Z) (0) ((king % ( 10 ) )) (p)))))) )
  **  (IntArray.full left n l )
  **  (IntArray.full right n r )
  **  (IntArray.seg quotient 0 i q )
  **  (IntArray.seg best 0 i b )
.

Definition kings_game_partial_solve_wit_9 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (left: Z) (right: Z) (product: Z) (quotient: Z) (best: Z) (l: (@list Z)) (r: (@list Z)) (p: (@list Z)) (q: (@list Z)) (b: (@list Z)) (answer: Z) (digits: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= king)) (PreH5 : (king <= 9999)) (PreH6 : (digits = (4 * (n + 1 ) ))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (left0)) = n)) (PreH10 : (((@Zlength Z) (right0)) = n)) (PreH11 : (MinisterPermutation left0 right0 l r )) (PreH12 : (increasing (hand_products (l) (r)) )) (PreH13 : (MinisterHandsBounded n l r )) (PreH14 : (DecimalRep digits p (king * (left_product (l) (i)) ) )) (PreH15 : ((king * (left_product (l) (i)) ) < (Z.pow (10) ((4 * (i + 1 ) ))))) (PreH16 : (DecimalRep digits b answer )) (PreH17 : (RewardMaximum king l r i answer )),
  (IntArray.full left n l )
  **  (IntArray.full right n r )
  **  (IntArray.full product digits p )
  **  (IntArray.full quotient digits q )
  **  (IntArray.full best digits b )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= king) ”
  &&  “ (king <= 9999) ”
  &&  “ (digits = (4 * (n + 1 ) )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (left0)) = n) ”
  &&  “ (((@Zlength Z) (right0)) = n) ”
  &&  “ (MinisterPermutation left0 right0 l r ) ”
  &&  “ (increasing (hand_products (l) (r)) ) ”
  &&  “ (MinisterHandsBounded n l r ) ”
  &&  “ (DecimalRep digits p (king * (left_product (l) (i)) ) ) ”
  &&  “ ((king * (left_product (l) (i)) ) < (Z.pow (10) ((4 * (i + 1 ) )))) ”
  &&  “ (DecimalRep digits b answer ) ”
  &&  “ (RewardMaximum king l r i answer ) ”
  &&  (((left + (i * sizeof(INT)))) # Int  |-> (Znth i l 0))
  **  (IntArray.missing_i left i 0 n l )
  **  (IntArray.full right n r )
  **  (IntArray.full product digits p )
  **  (IntArray.full quotient digits q )
  **  (IntArray.full best digits b )
.

Definition kings_game_partial_solve_wit_10 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (left: Z) (right: Z) (product: Z) (quotient: Z) (best: Z) (l: (@list Z)) (r: (@list Z)) (p: (@list Z)) (q: (@list Z)) (b: (@list Z)) (answer: Z) (digits: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= king)) (PreH5 : (king <= 9999)) (PreH6 : (digits = (4 * (n + 1 ) ))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (left0)) = n)) (PreH10 : (((@Zlength Z) (right0)) = n)) (PreH11 : (MinisterPermutation left0 right0 l r )) (PreH12 : (increasing (hand_products (l) (r)) )) (PreH13 : (MinisterHandsBounded n l r )) (PreH14 : (DecimalRep digits p (king * (left_product (l) (i)) ) )) (PreH15 : ((king * (left_product (l) (i)) ) < (Z.pow (10) ((4 * (i + 1 ) ))))) (PreH16 : (DecimalRep digits b answer )) (PreH17 : (RewardMaximum king l r i answer )),
  (IntArray.full left n l )
  **  (IntArray.full right n r )
  **  (IntArray.full product digits p )
  **  (IntArray.full quotient digits q )
  **  (IntArray.full best digits b )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= king) ”
  &&  “ (king <= 9999) ”
  &&  “ (digits = (4 * (n + 1 ) )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (left0)) = n) ”
  &&  “ (((@Zlength Z) (right0)) = n) ”
  &&  “ (MinisterPermutation left0 right0 l r ) ”
  &&  “ (increasing (hand_products (l) (r)) ) ”
  &&  “ (MinisterHandsBounded n l r ) ”
  &&  “ (DecimalRep digits p (king * (left_product (l) (i)) ) ) ”
  &&  “ ((king * (left_product (l) (i)) ) < (Z.pow (10) ((4 * (i + 1 ) )))) ”
  &&  “ (DecimalRep digits b answer ) ”
  &&  “ (RewardMaximum king l r i answer ) ”
  &&  (((right + (i * sizeof(INT)))) # Int  |-> (Znth i r 0))
  **  (IntArray.missing_i right i 0 n r )
  **  (IntArray.full left n l )
  **  (IntArray.full product digits p )
  **  (IntArray.full quotient digits q )
  **  (IntArray.full best digits b )
.

Definition kings_game_partial_solve_wit_11_pure :=
(
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (left: Z) (right: Z) (product: Z) (quotient: Z) (best: Z) (l: (@list Z)) (r: (@list Z)) (p: (@list Z)) (q: (@list Z)) (b: (@list Z)) (answer: Z) (digits: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= king)) (PreH5 : (king <= 9999)) (PreH6 : (digits = (4 * (n + 1 ) ))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (left0)) = n)) (PreH10 : (((@Zlength Z) (right0)) = n)) (PreH11 : (MinisterPermutation left0 right0 l r )) (PreH12 : (increasing (hand_products (l) (r)) )) (PreH13 : (MinisterHandsBounded n l r )) (PreH14 : (DecimalRep digits p (king * (left_product (l) (i)) ) )) (PreH15 : ((king * (left_product (l) (i)) ) < (Z.pow (10) ((4 * (i + 1 ) ))))) (PreH16 : (DecimalRep digits b answer )) (PreH17 : (RewardMaximum king l r i answer )),
  (IntArray.full right n r )
  **  ((( &( "b" ) )) # Int  |-> (Znth i r 0))
  **  (IntArray.full left n l )
  **  ((( &( "a" ) )) # Int  |-> (Znth i l 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king" ) )) # Int  |-> king)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "product" ) )) # Ptr  |-> product)
  **  ((( &( "quotient" ) )) # Ptr  |-> quotient)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full product digits p )
  **  (IntArray.full quotient digits q )
  **  (IntArray.full best digits b )
|--
  “ (DecimalRep (4 * (n + 1 ) ) p (decimal_value (p)) ) ”
  &&  “ ((Znth i r 0) <= 9999) ”
  &&  “ (1 <= (Znth i r 0)) ”
) \/
(
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (left: Z) (right: Z) (product: Z) (quotient: Z) (best: Z) (l: (@list Z)) (r: (@list Z)) (p: (@list Z)) (q: (@list Z)) (b: (@list Z)) (answer: Z) (digits: Z) (i: Z)  (PreH1 : (i <= INT_MAX)) (PreH2 : (digits <= INT_MAX)) (PreH3 : (king <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((Znth i l 0) <= INT_MAX)) (PreH6 : ((Znth i r 0) <= INT_MAX)) (PreH7 : (i >= INT_MIN)) (PreH8 : (digits >= INT_MIN)) (PreH9 : (king >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : ((Znth i l 0) >= INT_MIN)) (PreH12 : ((Znth i r 0) >= INT_MIN)) (PreH13 : (i < n)) (PreH14 : (1 <= n)) (PreH15 : (n <= 1000)) (PreH16 : (1 <= king)) (PreH17 : (king <= 9999)) (PreH18 : (digits = (4 * (n + 1 ) ))) (PreH19 : (0 <= i)) (PreH20 : (i <= n)) (PreH21 : (((@Zlength Z) (left0)) = n)) (PreH22 : (((@Zlength Z) (right0)) = n)) (PreH23 : (MinisterPermutation left0 right0 l r )) (PreH24 : (increasing (hand_products (l) (r)) )) (PreH25 : (MinisterHandsBounded n l r )) (PreH26 : (DecimalRep digits p (king * (left_product (l) (i)) ) )) (PreH27 : ((king * (left_product (l) (i)) ) < (Z.pow (10) ((4 * (i + 1 ) ))))) (PreH28 : (DecimalRep digits b answer )) (PreH29 : (RewardMaximum king l r i answer )),
  (IntArray.full right n r )
  **  ((( &( "b" ) )) # Int  |-> (Znth i r 0))
  **  (IntArray.full left n l )
  **  ((( &( "a" ) )) # Int  |-> (Znth i l 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king" ) )) # Int  |-> king)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "product" ) )) # Ptr  |-> product)
  **  ((( &( "quotient" ) )) # Ptr  |-> quotient)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full product digits p )
  **  (IntArray.full quotient digits q )
  **  (IntArray.full best digits b )
|--
  “ (1 <= (Znth i r 0)) ”
  &&  “ ((Znth i r 0) <= 9999) ”
  &&  “ (DecimalRep (4 * (n + 1 ) ) p (decimal_value (p)) ) ”
).

Definition kings_game_partial_solve_wit_11_pure_split_goal_1 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (left: Z) (right: Z) (product: Z) (quotient: Z) (best: Z) (l: (@list Z)) (r: (@list Z)) (p: (@list Z)) (q: (@list Z)) (b: (@list Z)) (answer: Z) (digits: Z) (i: Z)  (PreH1 : (i <= INT_MAX)) (PreH2 : (digits <= INT_MAX)) (PreH3 : (king <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((Znth i l 0) <= INT_MAX)) (PreH6 : ((Znth i r 0) <= INT_MAX)) (PreH7 : (i >= INT_MIN)) (PreH8 : (digits >= INT_MIN)) (PreH9 : (king >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : ((Znth i l 0) >= INT_MIN)) (PreH12 : ((Znth i r 0) >= INT_MIN)) (PreH13 : (i < n)) (PreH14 : (1 <= n)) (PreH15 : (n <= 1000)) (PreH16 : (1 <= king)) (PreH17 : (king <= 9999)) (PreH18 : (digits = (4 * (n + 1 ) ))) (PreH19 : (0 <= i)) (PreH20 : (i <= n)) (PreH21 : (((@Zlength Z) (left0)) = n)) (PreH22 : (((@Zlength Z) (right0)) = n)) (PreH23 : (MinisterPermutation left0 right0 l r )) (PreH24 : (increasing (hand_products (l) (r)) )) (PreH25 : (MinisterHandsBounded n l r )) (PreH26 : (DecimalRep digits p (king * (left_product (l) (i)) ) )) (PreH27 : ((king * (left_product (l) (i)) ) < (Z.pow (10) ((4 * (i + 1 ) ))))) (PreH28 : (DecimalRep digits b answer )) (PreH29 : (RewardMaximum king l r i answer )),
  (IntArray.full right n r )
  **  ((( &( "b" ) )) # Int  |-> (Znth i r 0))
  **  (IntArray.full left n l )
  **  ((( &( "a" ) )) # Int  |-> (Znth i l 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king" ) )) # Int  |-> king)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "product" ) )) # Ptr  |-> product)
  **  ((( &( "quotient" ) )) # Ptr  |-> quotient)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full product digits p )
  **  (IntArray.full quotient digits q )
  **  (IntArray.full best digits b )
|--
  “ (1 <= (Znth i r 0)) ”
.

Definition kings_game_partial_solve_wit_11_pure_split_goal_2 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (left: Z) (right: Z) (product: Z) (quotient: Z) (best: Z) (l: (@list Z)) (r: (@list Z)) (p: (@list Z)) (q: (@list Z)) (b: (@list Z)) (answer: Z) (digits: Z) (i: Z)  (PreH1 : (i <= INT_MAX)) (PreH2 : (digits <= INT_MAX)) (PreH3 : (king <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((Znth i l 0) <= INT_MAX)) (PreH6 : ((Znth i r 0) <= INT_MAX)) (PreH7 : (i >= INT_MIN)) (PreH8 : (digits >= INT_MIN)) (PreH9 : (king >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : ((Znth i l 0) >= INT_MIN)) (PreH12 : ((Znth i r 0) >= INT_MIN)) (PreH13 : (i < n)) (PreH14 : (1 <= n)) (PreH15 : (n <= 1000)) (PreH16 : (1 <= king)) (PreH17 : (king <= 9999)) (PreH18 : (digits = (4 * (n + 1 ) ))) (PreH19 : (0 <= i)) (PreH20 : (i <= n)) (PreH21 : (((@Zlength Z) (left0)) = n)) (PreH22 : (((@Zlength Z) (right0)) = n)) (PreH23 : (MinisterPermutation left0 right0 l r )) (PreH24 : (increasing (hand_products (l) (r)) )) (PreH25 : (MinisterHandsBounded n l r )) (PreH26 : (DecimalRep digits p (king * (left_product (l) (i)) ) )) (PreH27 : ((king * (left_product (l) (i)) ) < (Z.pow (10) ((4 * (i + 1 ) ))))) (PreH28 : (DecimalRep digits b answer )) (PreH29 : (RewardMaximum king l r i answer )),
  (IntArray.full right n r )
  **  ((( &( "b" ) )) # Int  |-> (Znth i r 0))
  **  (IntArray.full left n l )
  **  ((( &( "a" ) )) # Int  |-> (Znth i l 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king" ) )) # Int  |-> king)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "product" ) )) # Ptr  |-> product)
  **  ((( &( "quotient" ) )) # Ptr  |-> quotient)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full product digits p )
  **  (IntArray.full quotient digits q )
  **  (IntArray.full best digits b )
|--
  “ ((Znth i r 0) <= 9999) ”
.

Definition kings_game_partial_solve_wit_11_pure_split_goal_3 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (left: Z) (right: Z) (product: Z) (quotient: Z) (best: Z) (l: (@list Z)) (r: (@list Z)) (p: (@list Z)) (q: (@list Z)) (b: (@list Z)) (answer: Z) (digits: Z) (i: Z)  (PreH1 : (i <= INT_MAX)) (PreH2 : (digits <= INT_MAX)) (PreH3 : (king <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((Znth i l 0) <= INT_MAX)) (PreH6 : ((Znth i r 0) <= INT_MAX)) (PreH7 : (i >= INT_MIN)) (PreH8 : (digits >= INT_MIN)) (PreH9 : (king >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : ((Znth i l 0) >= INT_MIN)) (PreH12 : ((Znth i r 0) >= INT_MIN)) (PreH13 : (i < n)) (PreH14 : (1 <= n)) (PreH15 : (n <= 1000)) (PreH16 : (1 <= king)) (PreH17 : (king <= 9999)) (PreH18 : (digits = (4 * (n + 1 ) ))) (PreH19 : (0 <= i)) (PreH20 : (i <= n)) (PreH21 : (((@Zlength Z) (left0)) = n)) (PreH22 : (((@Zlength Z) (right0)) = n)) (PreH23 : (MinisterPermutation left0 right0 l r )) (PreH24 : (increasing (hand_products (l) (r)) )) (PreH25 : (MinisterHandsBounded n l r )) (PreH26 : (DecimalRep digits p (king * (left_product (l) (i)) ) )) (PreH27 : ((king * (left_product (l) (i)) ) < (Z.pow (10) ((4 * (i + 1 ) ))))) (PreH28 : (DecimalRep digits b answer )) (PreH29 : (RewardMaximum king l r i answer )),
  (IntArray.full right n r )
  **  ((( &( "b" ) )) # Int  |-> (Znth i r 0))
  **  (IntArray.full left n l )
  **  ((( &( "a" ) )) # Int  |-> (Znth i l 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king" ) )) # Int  |-> king)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "product" ) )) # Ptr  |-> product)
  **  ((( &( "quotient" ) )) # Ptr  |-> quotient)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full product digits p )
  **  (IntArray.full quotient digits q )
  **  (IntArray.full best digits b )
|--
  “ (DecimalRep (4 * (n + 1 ) ) p (decimal_value (p)) ) ”
.

Definition kings_game_partial_solve_wit_11_aux :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (left: Z) (right: Z) (product: Z) (quotient: Z) (best: Z) (l: (@list Z)) (r: (@list Z)) (p: (@list Z)) (q: (@list Z)) (b: (@list Z)) (answer: Z) (digits: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= king)) (PreH5 : (king <= 9999)) (PreH6 : (digits = (4 * (n + 1 ) ))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (left0)) = n)) (PreH10 : (((@Zlength Z) (right0)) = n)) (PreH11 : (MinisterPermutation left0 right0 l r )) (PreH12 : (increasing (hand_products (l) (r)) )) (PreH13 : (MinisterHandsBounded n l r )) (PreH14 : (DecimalRep digits p (king * (left_product (l) (i)) ) )) (PreH15 : ((king * (left_product (l) (i)) ) < (Z.pow (10) ((4 * (i + 1 ) ))))) (PreH16 : (DecimalRep digits b answer )) (PreH17 : (RewardMaximum king l r i answer )),
  (IntArray.full right n r )
  **  (IntArray.full left n l )
  **  (IntArray.full product digits p )
  **  (IntArray.full quotient digits q )
  **  (IntArray.full best digits b )
|--
  “ (1 <= digits) ”
  &&  “ (digits <= 4004) ”
  &&  “ (1 <= (Znth i r 0)) ”
  &&  “ ((Znth i r 0) <= 9999) ”
  &&  “ (DecimalRep digits p (decimal_value (p)) ) ”
  &&  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= king) ”
  &&  “ (king <= 9999) ”
  &&  “ (digits = (4 * (n + 1 ) )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (left0)) = n) ”
  &&  “ (((@Zlength Z) (right0)) = n) ”
  &&  “ (MinisterPermutation left0 right0 l r ) ”
  &&  “ (increasing (hand_products (l) (r)) ) ”
  &&  “ (MinisterHandsBounded n l r ) ”
  &&  “ (DecimalRep digits p (king * (left_product (l) (i)) ) ) ”
  &&  “ ((king * (left_product (l) (i)) ) < (Z.pow (10) ((4 * (i + 1 ) )))) ”
  &&  “ (DecimalRep digits b answer ) ”
  &&  “ (RewardMaximum king l r i answer ) ”
  &&  (IntArray.full product digits p )
  **  (IntArray.full quotient digits q )
  **  (IntArray.full right n r )
  **  (IntArray.full left n l )
  **  (IntArray.full best digits b )
.

Definition kings_game_partial_solve_wit_11 := kings_game_partial_solve_wit_11_pure -> kings_game_partial_solve_wit_11_aux.

Definition kings_game_partial_solve_wit_12_pure :=
(
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (left: Z) (right: Z) (product: Z) (quotient: Z) (best: Z) (l: (@list Z)) (r: (@list Z)) (p: (@list Z)) (b: (@list Z)) (answer: Z) (digits: Z) (i: Z) (output: (@list Z))  (PreH1 : (DecimalRep digits p (decimal_value (p)) )) (PreH2 : (DecimalRep digits output ((decimal_value (p)) ÷ (Znth i r 0) ) )) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= king)) (PreH7 : (king <= 9999)) (PreH8 : (digits = (4 * (n + 1 ) ))) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (((@Zlength Z) (left0)) = n)) (PreH12 : (((@Zlength Z) (right0)) = n)) (PreH13 : (MinisterPermutation left0 right0 l r )) (PreH14 : (increasing (hand_products (l) (r)) )) (PreH15 : (MinisterHandsBounded n l r )) (PreH16 : (DecimalRep digits p (king * (left_product (l) (i)) ) )) (PreH17 : ((king * (left_product (l) (i)) ) < (Z.pow (10) ((4 * (i + 1 ) ))))) (PreH18 : (DecimalRep digits b answer )) (PreH19 : (RewardMaximum king l r i answer )),
  (IntArray.full product digits p )
  **  (IntArray.full quotient digits output )
  **  (IntArray.full right n r )
  **  ((( &( "b" ) )) # Int  |-> (Znth i r 0))
  **  (IntArray.full left n l )
  **  ((( &( "a" ) )) # Int  |-> (Znth i l 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king" ) )) # Int  |-> king)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "product" ) )) # Ptr  |-> product)
  **  ((( &( "quotient" ) )) # Ptr  |-> quotient)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full best digits b )
|--
  “ (DecimalRep (4 * (n + 1 ) ) b (decimal_value (b)) ) ”
  &&  “ (DecimalRep (4 * (n + 1 ) ) output (decimal_value (output)) ) ”
) \/
(
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (left: Z) (right: Z) (product: Z) (quotient: Z) (best: Z) (l: (@list Z)) (r: (@list Z)) (p: (@list Z)) (b: (@list Z)) (answer: Z) (digits: Z) (i: Z) (output: (@list Z))  (PreH1 : (i <= INT_MAX)) (PreH2 : (digits <= INT_MAX)) (PreH3 : (king <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((Znth i l 0) <= INT_MAX)) (PreH6 : ((Znth i r 0) <= INT_MAX)) (PreH7 : (i >= INT_MIN)) (PreH8 : (digits >= INT_MIN)) (PreH9 : (king >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : ((Znth i l 0) >= INT_MIN)) (PreH12 : ((Znth i r 0) >= INT_MIN)) (PreH13 : (DecimalRep digits p (decimal_value (p)) )) (PreH14 : (DecimalRep digits output ((decimal_value (p)) ÷ (Znth i r 0) ) )) (PreH15 : (i < n)) (PreH16 : (1 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= king)) (PreH19 : (king <= 9999)) (PreH20 : (digits = (4 * (n + 1 ) ))) (PreH21 : (0 <= i)) (PreH22 : (i <= n)) (PreH23 : (((@Zlength Z) (left0)) = n)) (PreH24 : (((@Zlength Z) (right0)) = n)) (PreH25 : (MinisterPermutation left0 right0 l r )) (PreH26 : (increasing (hand_products (l) (r)) )) (PreH27 : (MinisterHandsBounded n l r )) (PreH28 : (DecimalRep digits p (king * (left_product (l) (i)) ) )) (PreH29 : ((king * (left_product (l) (i)) ) < (Z.pow (10) ((4 * (i + 1 ) ))))) (PreH30 : (DecimalRep digits b answer )) (PreH31 : (RewardMaximum king l r i answer )),
  (IntArray.full product digits p )
  **  (IntArray.full quotient digits output )
  **  (IntArray.full right n r )
  **  ((( &( "b" ) )) # Int  |-> (Znth i r 0))
  **  (IntArray.full left n l )
  **  ((( &( "a" ) )) # Int  |-> (Znth i l 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king" ) )) # Int  |-> king)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "product" ) )) # Ptr  |-> product)
  **  ((( &( "quotient" ) )) # Ptr  |-> quotient)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full best digits b )
|--
  “ (DecimalRep (4 * (n + 1 ) ) output (decimal_value (output)) ) ”
  &&  “ (DecimalRep (4 * (n + 1 ) ) b (decimal_value (b)) ) ”
).

Definition kings_game_partial_solve_wit_12_pure_split_goal_1 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (left: Z) (right: Z) (product: Z) (quotient: Z) (best: Z) (l: (@list Z)) (r: (@list Z)) (p: (@list Z)) (b: (@list Z)) (answer: Z) (digits: Z) (i: Z) (output: (@list Z))  (PreH1 : (i <= INT_MAX)) (PreH2 : (digits <= INT_MAX)) (PreH3 : (king <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((Znth i l 0) <= INT_MAX)) (PreH6 : ((Znth i r 0) <= INT_MAX)) (PreH7 : (i >= INT_MIN)) (PreH8 : (digits >= INT_MIN)) (PreH9 : (king >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : ((Znth i l 0) >= INT_MIN)) (PreH12 : ((Znth i r 0) >= INT_MIN)) (PreH13 : (DecimalRep digits p (decimal_value (p)) )) (PreH14 : (DecimalRep digits output ((decimal_value (p)) ÷ (Znth i r 0) ) )) (PreH15 : (i < n)) (PreH16 : (1 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= king)) (PreH19 : (king <= 9999)) (PreH20 : (digits = (4 * (n + 1 ) ))) (PreH21 : (0 <= i)) (PreH22 : (i <= n)) (PreH23 : (((@Zlength Z) (left0)) = n)) (PreH24 : (((@Zlength Z) (right0)) = n)) (PreH25 : (MinisterPermutation left0 right0 l r )) (PreH26 : (increasing (hand_products (l) (r)) )) (PreH27 : (MinisterHandsBounded n l r )) (PreH28 : (DecimalRep digits p (king * (left_product (l) (i)) ) )) (PreH29 : ((king * (left_product (l) (i)) ) < (Z.pow (10) ((4 * (i + 1 ) ))))) (PreH30 : (DecimalRep digits b answer )) (PreH31 : (RewardMaximum king l r i answer )),
  (IntArray.full product digits p )
  **  (IntArray.full quotient digits output )
  **  (IntArray.full right n r )
  **  ((( &( "b" ) )) # Int  |-> (Znth i r 0))
  **  (IntArray.full left n l )
  **  ((( &( "a" ) )) # Int  |-> (Znth i l 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king" ) )) # Int  |-> king)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "product" ) )) # Ptr  |-> product)
  **  ((( &( "quotient" ) )) # Ptr  |-> quotient)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full best digits b )
|--
  “ (DecimalRep (4 * (n + 1 ) ) output (decimal_value (output)) ) ”
.

Definition kings_game_partial_solve_wit_12_pure_split_goal_2 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (left: Z) (right: Z) (product: Z) (quotient: Z) (best: Z) (l: (@list Z)) (r: (@list Z)) (p: (@list Z)) (b: (@list Z)) (answer: Z) (digits: Z) (i: Z) (output: (@list Z))  (PreH1 : (i <= INT_MAX)) (PreH2 : (digits <= INT_MAX)) (PreH3 : (king <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((Znth i l 0) <= INT_MAX)) (PreH6 : ((Znth i r 0) <= INT_MAX)) (PreH7 : (i >= INT_MIN)) (PreH8 : (digits >= INT_MIN)) (PreH9 : (king >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : ((Znth i l 0) >= INT_MIN)) (PreH12 : ((Znth i r 0) >= INT_MIN)) (PreH13 : (DecimalRep digits p (decimal_value (p)) )) (PreH14 : (DecimalRep digits output ((decimal_value (p)) ÷ (Znth i r 0) ) )) (PreH15 : (i < n)) (PreH16 : (1 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= king)) (PreH19 : (king <= 9999)) (PreH20 : (digits = (4 * (n + 1 ) ))) (PreH21 : (0 <= i)) (PreH22 : (i <= n)) (PreH23 : (((@Zlength Z) (left0)) = n)) (PreH24 : (((@Zlength Z) (right0)) = n)) (PreH25 : (MinisterPermutation left0 right0 l r )) (PreH26 : (increasing (hand_products (l) (r)) )) (PreH27 : (MinisterHandsBounded n l r )) (PreH28 : (DecimalRep digits p (king * (left_product (l) (i)) ) )) (PreH29 : ((king * (left_product (l) (i)) ) < (Z.pow (10) ((4 * (i + 1 ) ))))) (PreH30 : (DecimalRep digits b answer )) (PreH31 : (RewardMaximum king l r i answer )),
  (IntArray.full product digits p )
  **  (IntArray.full quotient digits output )
  **  (IntArray.full right n r )
  **  ((( &( "b" ) )) # Int  |-> (Znth i r 0))
  **  (IntArray.full left n l )
  **  ((( &( "a" ) )) # Int  |-> (Znth i l 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king" ) )) # Int  |-> king)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "product" ) )) # Ptr  |-> product)
  **  ((( &( "quotient" ) )) # Ptr  |-> quotient)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full best digits b )
|--
  “ (DecimalRep (4 * (n + 1 ) ) b (decimal_value (b)) ) ”
.

Definition kings_game_partial_solve_wit_12_aux :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (left: Z) (right: Z) (product: Z) (quotient: Z) (best: Z) (l: (@list Z)) (r: (@list Z)) (p: (@list Z)) (b: (@list Z)) (answer: Z) (digits: Z) (i: Z) (output: (@list Z))  (PreH1 : (DecimalRep digits p (decimal_value (p)) )) (PreH2 : (DecimalRep digits output ((decimal_value (p)) ÷ (Znth i r 0) ) )) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= king)) (PreH7 : (king <= 9999)) (PreH8 : (digits = (4 * (n + 1 ) ))) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (((@Zlength Z) (left0)) = n)) (PreH12 : (((@Zlength Z) (right0)) = n)) (PreH13 : (MinisterPermutation left0 right0 l r )) (PreH14 : (increasing (hand_products (l) (r)) )) (PreH15 : (MinisterHandsBounded n l r )) (PreH16 : (DecimalRep digits p (king * (left_product (l) (i)) ) )) (PreH17 : ((king * (left_product (l) (i)) ) < (Z.pow (10) ((4 * (i + 1 ) ))))) (PreH18 : (DecimalRep digits b answer )) (PreH19 : (RewardMaximum king l r i answer )),
  (IntArray.full product digits p )
  **  (IntArray.full quotient digits output )
  **  (IntArray.full right n r )
  **  (IntArray.full left n l )
  **  (IntArray.full best digits b )
|--
  “ (1 <= digits) ”
  &&  “ (digits <= 4004) ”
  &&  “ (DecimalRep digits output (decimal_value (output)) ) ”
  &&  “ (DecimalRep digits b (decimal_value (b)) ) ”
  &&  “ (DecimalRep digits p (decimal_value (p)) ) ”
  &&  “ (DecimalRep digits output ((decimal_value (p)) ÷ (Znth i r 0) ) ) ”
  &&  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= king) ”
  &&  “ (king <= 9999) ”
  &&  “ (digits = (4 * (n + 1 ) )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (left0)) = n) ”
  &&  “ (((@Zlength Z) (right0)) = n) ”
  &&  “ (MinisterPermutation left0 right0 l r ) ”
  &&  “ (increasing (hand_products (l) (r)) ) ”
  &&  “ (MinisterHandsBounded n l r ) ”
  &&  “ (DecimalRep digits p (king * (left_product (l) (i)) ) ) ”
  &&  “ ((king * (left_product (l) (i)) ) < (Z.pow (10) ((4 * (i + 1 ) )))) ”
  &&  “ (DecimalRep digits b answer ) ”
  &&  “ (RewardMaximum king l r i answer ) ”
  &&  (IntArray.full quotient digits output )
  **  (IntArray.full best digits b )
  **  (IntArray.full product digits p )
  **  (IntArray.full right n r )
  **  (IntArray.full left n l )
.

Definition kings_game_partial_solve_wit_12 := kings_game_partial_solve_wit_12_pure -> kings_game_partial_solve_wit_12_aux.

Definition kings_game_partial_solve_wit_13_pure :=
(
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (left: Z) (right: Z) (product: Z) (quotient: Z) (best: Z) (l: (@list Z)) (r: (@list Z)) (p: (@list Z)) (b: (@list Z)) (answer: Z) (digits: Z) (i: Z) (output: (@list Z)) (output_2: (@list Z))  (PreH1 : (DecimalRep digits output (decimal_value (output)) )) (PreH2 : (DecimalRep digits b (decimal_value (b)) )) (PreH3 : (DecimalRep digits output_2 (Z.max ((decimal_value (output))) ((decimal_value (b)))) )) (PreH4 : (DecimalRep digits p (decimal_value (p)) )) (PreH5 : (DecimalRep digits output ((decimal_value (p)) ÷ (Znth i r 0) ) )) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= king)) (PreH10 : (king <= 9999)) (PreH11 : (digits = (4 * (n + 1 ) ))) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (((@Zlength Z) (left0)) = n)) (PreH15 : (((@Zlength Z) (right0)) = n)) (PreH16 : (MinisterPermutation left0 right0 l r )) (PreH17 : (increasing (hand_products (l) (r)) )) (PreH18 : (MinisterHandsBounded n l r )) (PreH19 : (DecimalRep digits p (king * (left_product (l) (i)) ) )) (PreH20 : ((king * (left_product (l) (i)) ) < (Z.pow (10) ((4 * (i + 1 ) ))))) (PreH21 : (DecimalRep digits b answer )) (PreH22 : (RewardMaximum king l r i answer )),
  (IntArray.full quotient digits output )
  **  (IntArray.full best digits output_2 )
  **  (IntArray.full product digits p )
  **  (IntArray.full right n r )
  **  ((( &( "b" ) )) # Int  |-> (Znth i r 0))
  **  (IntArray.full left n l )
  **  ((( &( "a" ) )) # Int  |-> (Znth i l 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king" ) )) # Int  |-> king)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "product" ) )) # Ptr  |-> product)
  **  ((( &( "quotient" ) )) # Ptr  |-> quotient)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (((decimal_value (p)) * (Znth i l 0) ) < (Z.pow (10) ((4 * (n + 1 ) )))) ”
  &&  “ ((Znth i l 0) <= 9999) ”
  &&  “ (1 <= (Znth i l 0)) ”
) \/
(
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (left: Z) (right: Z) (product: Z) (quotient: Z) (best: Z) (l: (@list Z)) (r: (@list Z)) (p: (@list Z)) (b: (@list Z)) (answer: Z) (digits: Z) (i: Z) (output: (@list Z)) (output_2: (@list Z))  (PreH1 : (i <= INT_MAX)) (PreH2 : (digits <= INT_MAX)) (PreH3 : (king <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((Znth i l 0) <= INT_MAX)) (PreH6 : ((Znth i r 0) <= INT_MAX)) (PreH7 : (i >= INT_MIN)) (PreH8 : (digits >= INT_MIN)) (PreH9 : (king >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : ((Znth i l 0) >= INT_MIN)) (PreH12 : ((Znth i r 0) >= INT_MIN)) (PreH13 : (DecimalRep digits output (decimal_value (output)) )) (PreH14 : (DecimalRep digits b (decimal_value (b)) )) (PreH15 : (DecimalRep digits output_2 (Z.max ((decimal_value (output))) ((decimal_value (b)))) )) (PreH16 : (DecimalRep digits p (decimal_value (p)) )) (PreH17 : (DecimalRep digits output ((decimal_value (p)) ÷ (Znth i r 0) ) )) (PreH18 : (i < n)) (PreH19 : (1 <= n)) (PreH20 : (n <= 1000)) (PreH21 : (1 <= king)) (PreH22 : (king <= 9999)) (PreH23 : (digits = (4 * (n + 1 ) ))) (PreH24 : (0 <= i)) (PreH25 : (i <= n)) (PreH26 : (((@Zlength Z) (left0)) = n)) (PreH27 : (((@Zlength Z) (right0)) = n)) (PreH28 : (MinisterPermutation left0 right0 l r )) (PreH29 : (increasing (hand_products (l) (r)) )) (PreH30 : (MinisterHandsBounded n l r )) (PreH31 : (DecimalRep digits p (king * (left_product (l) (i)) ) )) (PreH32 : ((king * (left_product (l) (i)) ) < (Z.pow (10) ((4 * (i + 1 ) ))))) (PreH33 : (DecimalRep digits b answer )) (PreH34 : (RewardMaximum king l r i answer )),
  (IntArray.full quotient digits output )
  **  (IntArray.full best digits output_2 )
  **  (IntArray.full product digits p )
  **  (IntArray.full right n r )
  **  ((( &( "b" ) )) # Int  |-> (Znth i r 0))
  **  (IntArray.full left n l )
  **  ((( &( "a" ) )) # Int  |-> (Znth i l 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king" ) )) # Int  |-> king)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "product" ) )) # Ptr  |-> product)
  **  ((( &( "quotient" ) )) # Ptr  |-> quotient)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= (Znth i l 0)) ”
  &&  “ ((Znth i l 0) <= 9999) ”
  &&  “ (((decimal_value (p)) * (Znth i l 0) ) < (Z.pow (10) ((4 * (n + 1 ) )))) ”
).

Definition kings_game_partial_solve_wit_13_pure_split_goal_1 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (left: Z) (right: Z) (product: Z) (quotient: Z) (best: Z) (l: (@list Z)) (r: (@list Z)) (p: (@list Z)) (b: (@list Z)) (answer: Z) (digits: Z) (i: Z) (output: (@list Z)) (output_2: (@list Z))  (PreH1 : (i <= INT_MAX)) (PreH2 : (digits <= INT_MAX)) (PreH3 : (king <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((Znth i l 0) <= INT_MAX)) (PreH6 : ((Znth i r 0) <= INT_MAX)) (PreH7 : (i >= INT_MIN)) (PreH8 : (digits >= INT_MIN)) (PreH9 : (king >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : ((Znth i l 0) >= INT_MIN)) (PreH12 : ((Znth i r 0) >= INT_MIN)) (PreH13 : (DecimalRep digits output (decimal_value (output)) )) (PreH14 : (DecimalRep digits b (decimal_value (b)) )) (PreH15 : (DecimalRep digits output_2 (Z.max ((decimal_value (output))) ((decimal_value (b)))) )) (PreH16 : (DecimalRep digits p (decimal_value (p)) )) (PreH17 : (DecimalRep digits output ((decimal_value (p)) ÷ (Znth i r 0) ) )) (PreH18 : (i < n)) (PreH19 : (1 <= n)) (PreH20 : (n <= 1000)) (PreH21 : (1 <= king)) (PreH22 : (king <= 9999)) (PreH23 : (digits = (4 * (n + 1 ) ))) (PreH24 : (0 <= i)) (PreH25 : (i <= n)) (PreH26 : (((@Zlength Z) (left0)) = n)) (PreH27 : (((@Zlength Z) (right0)) = n)) (PreH28 : (MinisterPermutation left0 right0 l r )) (PreH29 : (increasing (hand_products (l) (r)) )) (PreH30 : (MinisterHandsBounded n l r )) (PreH31 : (DecimalRep digits p (king * (left_product (l) (i)) ) )) (PreH32 : ((king * (left_product (l) (i)) ) < (Z.pow (10) ((4 * (i + 1 ) ))))) (PreH33 : (DecimalRep digits b answer )) (PreH34 : (RewardMaximum king l r i answer )),
  (IntArray.full quotient digits output )
  **  (IntArray.full best digits output_2 )
  **  (IntArray.full product digits p )
  **  (IntArray.full right n r )
  **  ((( &( "b" ) )) # Int  |-> (Znth i r 0))
  **  (IntArray.full left n l )
  **  ((( &( "a" ) )) # Int  |-> (Znth i l 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king" ) )) # Int  |-> king)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "product" ) )) # Ptr  |-> product)
  **  ((( &( "quotient" ) )) # Ptr  |-> quotient)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= (Znth i l 0)) ”
.

Definition kings_game_partial_solve_wit_13_pure_split_goal_2 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (left: Z) (right: Z) (product: Z) (quotient: Z) (best: Z) (l: (@list Z)) (r: (@list Z)) (p: (@list Z)) (b: (@list Z)) (answer: Z) (digits: Z) (i: Z) (output: (@list Z)) (output_2: (@list Z))  (PreH1 : (i <= INT_MAX)) (PreH2 : (digits <= INT_MAX)) (PreH3 : (king <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((Znth i l 0) <= INT_MAX)) (PreH6 : ((Znth i r 0) <= INT_MAX)) (PreH7 : (i >= INT_MIN)) (PreH8 : (digits >= INT_MIN)) (PreH9 : (king >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : ((Znth i l 0) >= INT_MIN)) (PreH12 : ((Znth i r 0) >= INT_MIN)) (PreH13 : (DecimalRep digits output (decimal_value (output)) )) (PreH14 : (DecimalRep digits b (decimal_value (b)) )) (PreH15 : (DecimalRep digits output_2 (Z.max ((decimal_value (output))) ((decimal_value (b)))) )) (PreH16 : (DecimalRep digits p (decimal_value (p)) )) (PreH17 : (DecimalRep digits output ((decimal_value (p)) ÷ (Znth i r 0) ) )) (PreH18 : (i < n)) (PreH19 : (1 <= n)) (PreH20 : (n <= 1000)) (PreH21 : (1 <= king)) (PreH22 : (king <= 9999)) (PreH23 : (digits = (4 * (n + 1 ) ))) (PreH24 : (0 <= i)) (PreH25 : (i <= n)) (PreH26 : (((@Zlength Z) (left0)) = n)) (PreH27 : (((@Zlength Z) (right0)) = n)) (PreH28 : (MinisterPermutation left0 right0 l r )) (PreH29 : (increasing (hand_products (l) (r)) )) (PreH30 : (MinisterHandsBounded n l r )) (PreH31 : (DecimalRep digits p (king * (left_product (l) (i)) ) )) (PreH32 : ((king * (left_product (l) (i)) ) < (Z.pow (10) ((4 * (i + 1 ) ))))) (PreH33 : (DecimalRep digits b answer )) (PreH34 : (RewardMaximum king l r i answer )),
  (IntArray.full quotient digits output )
  **  (IntArray.full best digits output_2 )
  **  (IntArray.full product digits p )
  **  (IntArray.full right n r )
  **  ((( &( "b" ) )) # Int  |-> (Znth i r 0))
  **  (IntArray.full left n l )
  **  ((( &( "a" ) )) # Int  |-> (Znth i l 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king" ) )) # Int  |-> king)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "product" ) )) # Ptr  |-> product)
  **  ((( &( "quotient" ) )) # Ptr  |-> quotient)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((Znth i l 0) <= 9999) ”
.

Definition kings_game_partial_solve_wit_13_pure_split_goal_3 :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (left: Z) (right: Z) (product: Z) (quotient: Z) (best: Z) (l: (@list Z)) (r: (@list Z)) (p: (@list Z)) (b: (@list Z)) (answer: Z) (digits: Z) (i: Z) (output: (@list Z)) (output_2: (@list Z))  (PreH1 : (i <= INT_MAX)) (PreH2 : (digits <= INT_MAX)) (PreH3 : (king <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((Znth i l 0) <= INT_MAX)) (PreH6 : ((Znth i r 0) <= INT_MAX)) (PreH7 : (i >= INT_MIN)) (PreH8 : (digits >= INT_MIN)) (PreH9 : (king >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : ((Znth i l 0) >= INT_MIN)) (PreH12 : ((Znth i r 0) >= INT_MIN)) (PreH13 : (DecimalRep digits output (decimal_value (output)) )) (PreH14 : (DecimalRep digits b (decimal_value (b)) )) (PreH15 : (DecimalRep digits output_2 (Z.max ((decimal_value (output))) ((decimal_value (b)))) )) (PreH16 : (DecimalRep digits p (decimal_value (p)) )) (PreH17 : (DecimalRep digits output ((decimal_value (p)) ÷ (Znth i r 0) ) )) (PreH18 : (i < n)) (PreH19 : (1 <= n)) (PreH20 : (n <= 1000)) (PreH21 : (1 <= king)) (PreH22 : (king <= 9999)) (PreH23 : (digits = (4 * (n + 1 ) ))) (PreH24 : (0 <= i)) (PreH25 : (i <= n)) (PreH26 : (((@Zlength Z) (left0)) = n)) (PreH27 : (((@Zlength Z) (right0)) = n)) (PreH28 : (MinisterPermutation left0 right0 l r )) (PreH29 : (increasing (hand_products (l) (r)) )) (PreH30 : (MinisterHandsBounded n l r )) (PreH31 : (DecimalRep digits p (king * (left_product (l) (i)) ) )) (PreH32 : ((king * (left_product (l) (i)) ) < (Z.pow (10) ((4 * (i + 1 ) ))))) (PreH33 : (DecimalRep digits b answer )) (PreH34 : (RewardMaximum king l r i answer )),
  (IntArray.full quotient digits output )
  **  (IntArray.full best digits output_2 )
  **  (IntArray.full product digits p )
  **  (IntArray.full right n r )
  **  ((( &( "b" ) )) # Int  |-> (Znth i r 0))
  **  (IntArray.full left n l )
  **  ((( &( "a" ) )) # Int  |-> (Znth i l 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king" ) )) # Int  |-> king)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "product" ) )) # Ptr  |-> product)
  **  ((( &( "quotient" ) )) # Ptr  |-> quotient)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (((decimal_value (p)) * (Znth i l 0) ) < (Z.pow (10) ((4 * (n + 1 ) )))) ”
.

Definition kings_game_partial_solve_wit_13_aux :=
forall (left0: (@list Z)) (right0: (@list Z)) (n: Z) (king: Z) (left: Z) (right: Z) (product: Z) (quotient: Z) (best: Z) (l: (@list Z)) (r: (@list Z)) (p: (@list Z)) (b: (@list Z)) (answer: Z) (digits: Z) (i: Z) (output: (@list Z)) (output_2: (@list Z))  (PreH1 : (DecimalRep digits output (decimal_value (output)) )) (PreH2 : (DecimalRep digits b (decimal_value (b)) )) (PreH3 : (DecimalRep digits output_2 (Z.max ((decimal_value (output))) ((decimal_value (b)))) )) (PreH4 : (DecimalRep digits p (decimal_value (p)) )) (PreH5 : (DecimalRep digits output ((decimal_value (p)) ÷ (Znth i r 0) ) )) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= king)) (PreH10 : (king <= 9999)) (PreH11 : (digits = (4 * (n + 1 ) ))) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (((@Zlength Z) (left0)) = n)) (PreH15 : (((@Zlength Z) (right0)) = n)) (PreH16 : (MinisterPermutation left0 right0 l r )) (PreH17 : (increasing (hand_products (l) (r)) )) (PreH18 : (MinisterHandsBounded n l r )) (PreH19 : (DecimalRep digits p (king * (left_product (l) (i)) ) )) (PreH20 : ((king * (left_product (l) (i)) ) < (Z.pow (10) ((4 * (i + 1 ) ))))) (PreH21 : (DecimalRep digits b answer )) (PreH22 : (RewardMaximum king l r i answer )),
  (IntArray.full quotient digits output )
  **  (IntArray.full best digits output_2 )
  **  (IntArray.full product digits p )
  **  (IntArray.full right n r )
  **  (IntArray.full left n l )
|--
  “ (1 <= digits) ”
  &&  “ (digits <= 4004) ”
  &&  “ (1 <= (Znth i l 0)) ”
  &&  “ ((Znth i l 0) <= 9999) ”
  &&  “ (DecimalRep digits p (decimal_value (p)) ) ”
  &&  “ (((decimal_value (p)) * (Znth i l 0) ) < (Z.pow (10) (digits))) ”
  &&  “ (DecimalRep digits output (decimal_value (output)) ) ”
  &&  “ (DecimalRep digits b (decimal_value (b)) ) ”
  &&  “ (DecimalRep digits output_2 (Z.max ((decimal_value (output))) ((decimal_value (b)))) ) ”
  &&  “ (DecimalRep digits p (decimal_value (p)) ) ”
  &&  “ (DecimalRep digits output ((decimal_value (p)) ÷ (Znth i r 0) ) ) ”
  &&  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= king) ”
  &&  “ (king <= 9999) ”
  &&  “ (digits = (4 * (n + 1 ) )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (left0)) = n) ”
  &&  “ (((@Zlength Z) (right0)) = n) ”
  &&  “ (MinisterPermutation left0 right0 l r ) ”
  &&  “ (increasing (hand_products (l) (r)) ) ”
  &&  “ (MinisterHandsBounded n l r ) ”
  &&  “ (DecimalRep digits p (king * (left_product (l) (i)) ) ) ”
  &&  “ ((king * (left_product (l) (i)) ) < (Z.pow (10) ((4 * (i + 1 ) )))) ”
  &&  “ (DecimalRep digits b answer ) ”
  &&  “ (RewardMaximum king l r i answer ) ”
  &&  (IntArray.full product digits p )
  **  (IntArray.full quotient digits output )
  **  (IntArray.full best digits output_2 )
  **  (IntArray.full right n r )
  **  (IntArray.full left n l )
.

Definition kings_game_partial_solve_wit_13 := kings_game_partial_solve_wit_13_pure -> kings_game_partial_solve_wit_13_aux.

Module Type VC_Correct.


Axiom proof_of_sort_ministers_safety_wit_1 : sort_ministers_safety_wit_1.
Axiom proof_of_sort_ministers_safety_wit_2 : sort_ministers_safety_wit_2.
Axiom proof_of_sort_ministers_safety_wit_3 : sort_ministers_safety_wit_3.
Axiom proof_of_sort_ministers_safety_wit_4 : sort_ministers_safety_wit_4.
Axiom proof_of_sort_ministers_safety_wit_5 : sort_ministers_safety_wit_5.
Axiom proof_of_sort_ministers_safety_wit_6 : sort_ministers_safety_wit_6.
Axiom proof_of_sort_ministers_safety_wit_7 : sort_ministers_safety_wit_7.
Axiom proof_of_sort_ministers_safety_wit_8 : sort_ministers_safety_wit_8.
Axiom proof_of_sort_ministers_safety_wit_9 : sort_ministers_safety_wit_9.
Axiom proof_of_sort_ministers_safety_wit_10 : sort_ministers_safety_wit_10.
Axiom proof_of_sort_ministers_safety_wit_11 : sort_ministers_safety_wit_11.
Axiom proof_of_sort_ministers_entail_wit_1 : sort_ministers_entail_wit_1.
Axiom proof_of_sort_ministers_entail_wit_2 : sort_ministers_entail_wit_2.
Axiom proof_of_sort_ministers_entail_wit_3_1 : sort_ministers_entail_wit_3_1.
Axiom proof_of_sort_ministers_entail_wit_3_2 : sort_ministers_entail_wit_3_2.
Axiom proof_of_sort_ministers_entail_wit_4 : sort_ministers_entail_wit_4.
Axiom proof_of_sort_ministers_return_wit_1 : sort_ministers_return_wit_1.
Axiom proof_of_sort_ministers_partial_solve_wit_1 : sort_ministers_partial_solve_wit_1.
Axiom proof_of_sort_ministers_partial_solve_wit_2 : sort_ministers_partial_solve_wit_2.
Axiom proof_of_sort_ministers_partial_solve_wit_3 : sort_ministers_partial_solve_wit_3.
Axiom proof_of_sort_ministers_partial_solve_wit_4 : sort_ministers_partial_solve_wit_4.
Axiom proof_of_sort_ministers_partial_solve_wit_5 : sort_ministers_partial_solve_wit_5.
Axiom proof_of_sort_ministers_partial_solve_wit_6 : sort_ministers_partial_solve_wit_6.
Axiom proof_of_sort_ministers_partial_solve_wit_7 : sort_ministers_partial_solve_wit_7.
Axiom proof_of_sort_ministers_partial_solve_wit_8 : sort_ministers_partial_solve_wit_8.
Axiom proof_of_sort_ministers_partial_solve_wit_9 : sort_ministers_partial_solve_wit_9.
Axiom proof_of_sort_ministers_partial_solve_wit_10 : sort_ministers_partial_solve_wit_10.
Axiom proof_of_sort_ministers_partial_solve_wit_11 : sort_ministers_partial_solve_wit_11.
Axiom proof_of_sort_ministers_partial_solve_wit_12 : sort_ministers_partial_solve_wit_12.
Axiom proof_of_big_multiply_safety_wit_1 : big_multiply_safety_wit_1.
Axiom proof_of_big_multiply_safety_wit_2 : big_multiply_safety_wit_2.
Axiom proof_of_big_multiply_safety_wit_3 : big_multiply_safety_wit_3.
Axiom proof_of_big_multiply_safety_wit_4 : big_multiply_safety_wit_4.
Axiom proof_of_big_multiply_safety_wit_5 : big_multiply_safety_wit_5.
Axiom proof_of_big_multiply_safety_wit_6 : big_multiply_safety_wit_6.
Axiom proof_of_big_multiply_safety_wit_7 : big_multiply_safety_wit_7.
Axiom proof_of_big_multiply_safety_wit_8 : big_multiply_safety_wit_8.
Axiom proof_of_big_multiply_safety_wit_9 : big_multiply_safety_wit_9.
Axiom proof_of_big_multiply_safety_wit_10 : big_multiply_safety_wit_10.
Axiom proof_of_big_multiply_entail_wit_1 : big_multiply_entail_wit_1.
Axiom proof_of_big_multiply_entail_wit_2 : big_multiply_entail_wit_2.
Axiom proof_of_big_multiply_return_wit_1 : big_multiply_return_wit_1.
Axiom proof_of_big_multiply_partial_solve_wit_1 : big_multiply_partial_solve_wit_1.
Axiom proof_of_big_multiply_partial_solve_wit_2 : big_multiply_partial_solve_wit_2.
Axiom proof_of_big_divide_safety_wit_1 : big_divide_safety_wit_1.
Axiom proof_of_big_divide_safety_wit_2 : big_divide_safety_wit_2.
Axiom proof_of_big_divide_safety_wit_3 : big_divide_safety_wit_3.
Axiom proof_of_big_divide_safety_wit_4 : big_divide_safety_wit_4.
Axiom proof_of_big_divide_safety_wit_5 : big_divide_safety_wit_5.
Axiom proof_of_big_divide_safety_wit_6 : big_divide_safety_wit_6.
Axiom proof_of_big_divide_safety_wit_7 : big_divide_safety_wit_7.
Axiom proof_of_big_divide_safety_wit_8 : big_divide_safety_wit_8.
Axiom proof_of_big_divide_safety_wit_9 : big_divide_safety_wit_9.
Axiom proof_of_big_divide_safety_wit_10 : big_divide_safety_wit_10.
Axiom proof_of_big_divide_safety_wit_11 : big_divide_safety_wit_11.
Axiom proof_of_big_divide_entail_wit_1 : big_divide_entail_wit_1.
Axiom proof_of_big_divide_entail_wit_2 : big_divide_entail_wit_2.
Axiom proof_of_big_divide_return_wit_1 : big_divide_return_wit_1.
Axiom proof_of_big_divide_partial_solve_wit_1 : big_divide_partial_solve_wit_1.
Axiom proof_of_big_divide_partial_solve_wit_2 : big_divide_partial_solve_wit_2.
Axiom proof_of_big_update_max_safety_wit_1 : big_update_max_safety_wit_1.
Axiom proof_of_big_update_max_safety_wit_2 : big_update_max_safety_wit_2.
Axiom proof_of_big_update_max_safety_wit_3 : big_update_max_safety_wit_3.
Axiom proof_of_big_update_max_safety_wit_4 : big_update_max_safety_wit_4.
Axiom proof_of_big_update_max_safety_wit_5 : big_update_max_safety_wit_5.
Axiom proof_of_big_update_max_safety_wit_6 : big_update_max_safety_wit_6.
Axiom proof_of_big_update_max_safety_wit_7 : big_update_max_safety_wit_7.
Axiom proof_of_big_update_max_safety_wit_8 : big_update_max_safety_wit_8.
Axiom proof_of_big_update_max_safety_wit_9 : big_update_max_safety_wit_9.
Axiom proof_of_big_update_max_safety_wit_10 : big_update_max_safety_wit_10.
Axiom proof_of_big_update_max_safety_wit_11 : big_update_max_safety_wit_11.
Axiom proof_of_big_update_max_safety_wit_12 : big_update_max_safety_wit_12.
Axiom proof_of_big_update_max_entail_wit_1 : big_update_max_entail_wit_1.
Axiom proof_of_big_update_max_entail_wit_2 : big_update_max_entail_wit_2.
Axiom proof_of_big_update_max_entail_wit_3 : big_update_max_entail_wit_3.
Axiom proof_of_big_update_max_entail_wit_4 : big_update_max_entail_wit_4.
Axiom proof_of_big_update_max_return_wit_1 : big_update_max_return_wit_1.
Axiom proof_of_big_update_max_return_wit_2 : big_update_max_return_wit_2.
Axiom proof_of_big_update_max_return_wit_3 : big_update_max_return_wit_3.
Axiom proof_of_big_update_max_partial_solve_wit_1 : big_update_max_partial_solve_wit_1.
Axiom proof_of_big_update_max_partial_solve_wit_2 : big_update_max_partial_solve_wit_2.
Axiom proof_of_big_update_max_partial_solve_wit_3 : big_update_max_partial_solve_wit_3.
Axiom proof_of_big_update_max_partial_solve_wit_4 : big_update_max_partial_solve_wit_4.
Axiom proof_of_big_update_max_partial_solve_wit_5 : big_update_max_partial_solve_wit_5.
Axiom proof_of_big_update_max_partial_solve_wit_6 : big_update_max_partial_solve_wit_6.
Axiom proof_of_kings_game_safety_wit_1 : kings_game_safety_wit_1.
Axiom proof_of_kings_game_safety_wit_2 : kings_game_safety_wit_2.
Axiom proof_of_kings_game_safety_wit_3 : kings_game_safety_wit_3.
Axiom proof_of_kings_game_safety_wit_4 : kings_game_safety_wit_4.
Axiom proof_of_kings_game_safety_wit_5 : kings_game_safety_wit_5.
Axiom proof_of_kings_game_safety_wit_6 : kings_game_safety_wit_6.
Axiom proof_of_kings_game_safety_wit_7 : kings_game_safety_wit_7.
Axiom proof_of_kings_game_safety_wit_8 : kings_game_safety_wit_8.
Axiom proof_of_kings_game_safety_wit_9 : kings_game_safety_wit_9.
Axiom proof_of_kings_game_safety_wit_10 : kings_game_safety_wit_10.
Axiom proof_of_kings_game_safety_wit_11 : kings_game_safety_wit_11.
Axiom proof_of_kings_game_safety_wit_12 : kings_game_safety_wit_12.
Axiom proof_of_kings_game_safety_wit_13 : kings_game_safety_wit_13.
Axiom proof_of_kings_game_safety_wit_14 : kings_game_safety_wit_14.
Axiom proof_of_kings_game_safety_wit_15 : kings_game_safety_wit_15.
Axiom proof_of_kings_game_safety_wit_16 : kings_game_safety_wit_16.
Axiom proof_of_kings_game_safety_wit_17 : kings_game_safety_wit_17.
Axiom proof_of_kings_game_safety_wit_18 : kings_game_safety_wit_18.
Axiom proof_of_kings_game_safety_wit_19 : kings_game_safety_wit_19.
Axiom proof_of_kings_game_safety_wit_20 : kings_game_safety_wit_20.
Axiom proof_of_kings_game_safety_wit_21 : kings_game_safety_wit_21.
Axiom proof_of_kings_game_safety_wit_22 : kings_game_safety_wit_22.
Axiom proof_of_kings_game_safety_wit_23 : kings_game_safety_wit_23.
Axiom proof_of_kings_game_safety_wit_24 : kings_game_safety_wit_24.
Axiom proof_of_kings_game_safety_wit_25 : kings_game_safety_wit_25.
Axiom proof_of_kings_game_safety_wit_26 : kings_game_safety_wit_26.
Axiom proof_of_kings_game_safety_wit_27 : kings_game_safety_wit_27.
Axiom proof_of_kings_game_safety_wit_28 : kings_game_safety_wit_28.
Axiom proof_of_kings_game_safety_wit_29 : kings_game_safety_wit_29.
Axiom proof_of_kings_game_entail_wit_1 : kings_game_entail_wit_1.
Axiom proof_of_kings_game_entail_wit_2 : kings_game_entail_wit_2.
Axiom proof_of_kings_game_entail_wit_3 : kings_game_entail_wit_3.
Axiom proof_of_kings_game_entail_wit_4 : kings_game_entail_wit_4.
Axiom proof_of_kings_game_return_wit_1 : kings_game_return_wit_1.
Axiom proof_of_kings_game_partial_solve_wit_1 : kings_game_partial_solve_wit_1.
Axiom proof_of_kings_game_partial_solve_wit_2 : kings_game_partial_solve_wit_2.
Axiom proof_of_kings_game_partial_solve_wit_3 : kings_game_partial_solve_wit_3.
Axiom proof_of_kings_game_partial_solve_wit_4 : kings_game_partial_solve_wit_4.
Axiom proof_of_kings_game_partial_solve_wit_5 : kings_game_partial_solve_wit_5.
Axiom proof_of_kings_game_partial_solve_wit_6 : kings_game_partial_solve_wit_6.
Axiom proof_of_kings_game_partial_solve_wit_7 : kings_game_partial_solve_wit_7.
Axiom proof_of_kings_game_partial_solve_wit_8 : kings_game_partial_solve_wit_8.
Axiom proof_of_kings_game_partial_solve_wit_9 : kings_game_partial_solve_wit_9.
Axiom proof_of_kings_game_partial_solve_wit_10 : kings_game_partial_solve_wit_10.
Axiom proof_of_kings_game_partial_solve_wit_11_pure : kings_game_partial_solve_wit_11_pure.
Axiom proof_of_kings_game_partial_solve_wit_11 : kings_game_partial_solve_wit_11.
Axiom proof_of_kings_game_partial_solve_wit_12_pure : kings_game_partial_solve_wit_12_pure.
Axiom proof_of_kings_game_partial_solve_wit_12 : kings_game_partial_solve_wit_12.
Axiom proof_of_kings_game_partial_solve_wit_13_pure : kings_game_partial_solve_wit_13_pure.
Axiom proof_of_kings_game_partial_solve_wit_13 : kings_game_partial_solve_wit_13.

End VC_Correct.
