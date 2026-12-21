From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2010.P1541 Require Import turtle_c_program.
From SimpleC.EE.LLM_bench.NOIP.y2010.P1541 Require Import turtle_c_program_spec.
Import turtle_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2010.P1541.turtle_lib.
Local Open Scope sac_scope.

(*----- Function count_cards -----*)

Definition count_cards_safety_wit_1 :=
forall (cards_l: (@list Z)) (cards: Z) (m: Z) (counts: Z)  (PreH1 : (1 <= m)) (PreH2 : (m <= 120)) (PreH3 : (CardsAdmissible cards_l m )),
  ((( &( "kind" ) )) # Int  |->_)
  **  ((( &( "cards" ) )) # Ptr  |-> cards)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "counts" ) )) # Ptr  |-> counts)
  **  (IntArray.full cards m cards_l )
  **  (IntArray.undef_full counts 4 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_cards_safety_wit_2 :=
forall (cards_l: (@list Z)) (cards: Z) (m: Z) (counts: Z) (counts_l: (@list Z)) (kind: Z)  (PreH1 : (1 <= m)) (PreH2 : (m <= 120)) (PreH3 : (CardsAdmissible cards_l m )) (PreH4 : (0 <= kind)) (PreH5 : (kind <= 4)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < kind)) -> (((@Znth Z) (i) (counts_l) (0)) = 0))),
  ((( &( "cards" ) )) # Ptr  |-> cards)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "counts" ) )) # Ptr  |-> counts)
  **  ((( &( "kind" ) )) # Int  |-> kind)
  **  (IntArray.full cards m cards_l )
  **  (IntArray.seg counts 0 kind counts_l )
  **  (IntArray.undef_seg counts kind 4 )
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition count_cards_safety_wit_3 :=
forall (cards_l: (@list Z)) (cards: Z) (m: Z) (counts: Z) (counts_l: (@list Z)) (kind: Z)  (PreH1 : (kind < 4)) (PreH2 : (1 <= m)) (PreH3 : (m <= 120)) (PreH4 : (CardsAdmissible cards_l m )) (PreH5 : (0 <= kind)) (PreH6 : (kind <= 4)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < kind)) -> (((@Znth Z) (i) (counts_l) (0)) = 0))),
  ((( &( "cards" ) )) # Ptr  |-> cards)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "counts" ) )) # Ptr  |-> counts)
  **  ((( &( "kind" ) )) # Int  |-> kind)
  **  (IntArray.full cards m cards_l )
  **  (IntArray.seg counts 0 kind counts_l )
  **  (IntArray.undef_seg counts kind 4 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_cards_safety_wit_4 :=
forall (cards_l: (@list Z)) (cards: Z) (m: Z) (counts: Z) (counts_l: (@list Z)) (kind: Z)  (PreH1 : (kind < 4)) (PreH2 : (1 <= m)) (PreH3 : (m <= 120)) (PreH4 : (CardsAdmissible cards_l m )) (PreH5 : (0 <= kind)) (PreH6 : (kind <= 4)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < kind)) -> (((@Znth Z) (i) (counts_l) (0)) = 0))),
  (IntArray.seg counts 0 (kind + 1 ) ((@app Z) (counts_l) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg counts (kind + 1 ) 4 )
  **  ((( &( "cards" ) )) # Ptr  |-> cards)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "counts" ) )) # Ptr  |-> counts)
  **  ((( &( "kind" ) )) # Int  |-> kind)
  **  (IntArray.full cards m cards_l )
|--
  “ ((kind + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (kind + 1 )) ”
.

Definition count_cards_safety_wit_5 :=
forall (cards_l: (@list Z)) (cards: Z) (m: Z) (counts: Z) (counts_l: (@list Z)) (kind: Z)  (PreH1 : (kind < 4)) (PreH2 : (1 <= m)) (PreH3 : (m <= 120)) (PreH4 : (CardsAdmissible cards_l m )) (PreH5 : (0 <= kind)) (PreH6 : (kind <= 4)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < kind)) -> (((@Znth Z) (i) (counts_l) (0)) = 0))),
  (IntArray.seg counts 0 (kind + 1 ) ((@app Z) (counts_l) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg counts (kind + 1 ) 4 )
  **  ((( &( "cards" ) )) # Ptr  |-> cards)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "counts" ) )) # Ptr  |-> counts)
  **  ((( &( "kind" ) )) # Int  |-> kind)
  **  (IntArray.full cards m cards_l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_cards_safety_wit_6 :=
forall (cards_l: (@list Z)) (cards: Z) (m: Z) (counts: Z) (counts_l: (@list Z)) (kind: Z)  (PreH1 : (kind >= 4)) (PreH2 : (1 <= m)) (PreH3 : (m <= 120)) (PreH4 : (CardsAdmissible cards_l m )) (PreH5 : (0 <= kind)) (PreH6 : (kind <= 4)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < kind)) -> (((@Znth Z) (i) (counts_l) (0)) = 0))),
  ((( &( "card" ) )) # Int  |->_)
  **  ((( &( "cards" ) )) # Ptr  |-> cards)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "counts" ) )) # Ptr  |-> counts)
  **  ((( &( "kind" ) )) # Int  |-> kind)
  **  (IntArray.full cards m cards_l )
  **  (IntArray.seg counts 0 kind counts_l )
  **  (IntArray.undef_seg counts kind 4 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_cards_safety_wit_7 :=
forall (cards_l: (@list Z)) (cards: Z) (m: Z) (counts: Z) (counts_l: (@list Z)) (kind: Z) (card: Z) (value: Z)  (PreH1 : (1 <= m)) (PreH2 : (m <= 120)) (PreH3 : (CardsAdmissible cards_l m )) (PreH4 : (kind = 4)) (PreH5 : (((@Zlength Z) (cards_l)) = m)) (PreH6 : (0 <= card)) (PreH7 : (card < m)) (PreH8 : (value = ((@Znth Z) (card) (cards_l) (0)))) (PreH9 : (1 <= value)) (PreH10 : (value <= 4)) (PreH11 : forall (k : Z), (((1 <= k) /\ (k <= 4)) -> (((((@Znth Z) ((k - 1 )) (counts_l) (0)) = (CardFrequency (((@sublist Z) (0) (card) (cards_l))) (k))) /\ (0 <= ((@Znth Z) ((k - 1 )) (counts_l) (0)))) /\ (((@Znth Z) ((k - 1 )) (counts_l) (0)) <= (CardFrequency (cards_l) (k)))))),
  ((( &( "cards" ) )) # Ptr  |-> cards)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "counts" ) )) # Ptr  |-> counts)
  **  ((( &( "kind" ) )) # Int  |-> kind)
  **  ((( &( "card" ) )) # Int  |-> card)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (IntArray.full cards m cards_l )
  **  (IntArray.full counts 4 counts_l )
|--
  “ ((value - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (value - 1 )) ”
.

Definition count_cards_safety_wit_8 :=
forall (cards_l: (@list Z)) (cards: Z) (m: Z) (counts: Z) (counts_l: (@list Z)) (kind: Z) (card: Z) (value: Z)  (PreH1 : (1 <= m)) (PreH2 : (m <= 120)) (PreH3 : (CardsAdmissible cards_l m )) (PreH4 : (kind = 4)) (PreH5 : (((@Zlength Z) (cards_l)) = m)) (PreH6 : (0 <= card)) (PreH7 : (card < m)) (PreH8 : (value = ((@Znth Z) (card) (cards_l) (0)))) (PreH9 : (1 <= value)) (PreH10 : (value <= 4)) (PreH11 : forall (k : Z), (((1 <= k) /\ (k <= 4)) -> (((((@Znth Z) ((k - 1 )) (counts_l) (0)) = (CardFrequency (((@sublist Z) (0) (card) (cards_l))) (k))) /\ (0 <= ((@Znth Z) ((k - 1 )) (counts_l) (0)))) /\ (((@Znth Z) ((k - 1 )) (counts_l) (0)) <= (CardFrequency (cards_l) (k)))))),
  ((( &( "cards" ) )) # Ptr  |-> cards)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "counts" ) )) # Ptr  |-> counts)
  **  ((( &( "kind" ) )) # Int  |-> kind)
  **  ((( &( "card" ) )) # Int  |-> card)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (IntArray.full cards m cards_l )
  **  (IntArray.full counts 4 counts_l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_cards_safety_wit_9 :=
(
forall (cards_l: (@list Z)) (cards: Z) (m: Z) (counts: Z) (counts_l: (@list Z)) (kind: Z) (card: Z) (value: Z)  (PreH1 : (1 <= m)) (PreH2 : (m <= 120)) (PreH3 : (CardsAdmissible cards_l m )) (PreH4 : (kind = 4)) (PreH5 : (((@Zlength Z) (cards_l)) = m)) (PreH6 : (0 <= card)) (PreH7 : (card < m)) (PreH8 : (value = ((@Znth Z) (card) (cards_l) (0)))) (PreH9 : (1 <= value)) (PreH10 : (value <= 4)) (PreH11 : forall (k : Z), (((1 <= k) /\ (k <= 4)) -> (((((@Znth Z) ((k - 1 )) (counts_l) (0)) = (CardFrequency (((@sublist Z) (0) (card) (cards_l))) (k))) /\ (0 <= ((@Znth Z) ((k - 1 )) (counts_l) (0)))) /\ (((@Znth Z) ((k - 1 )) (counts_l) (0)) <= (CardFrequency (cards_l) (k)))))),
  (IntArray.full counts 4 counts_l )
  **  ((( &( "cards" ) )) # Ptr  |-> cards)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "counts" ) )) # Ptr  |-> counts)
  **  ((( &( "kind" ) )) # Int  |-> kind)
  **  ((( &( "card" ) )) # Int  |-> card)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (IntArray.full cards m cards_l )
|--
  “ (((Znth (value - 1 ) counts_l 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (value - 1 ) counts_l 0) + 1 )) ”
) \/
(
forall (cards_l: (@list Z)) (cards: Z) (m: Z) (counts: Z) (counts_l: (@list Z)) (kind: Z) (card: Z) (value: Z)  (PreH1 : (1 <= m)) (PreH2 : (m <= 120)) (PreH3 : (CardsAdmissible cards_l m )) (PreH4 : (kind = 4)) (PreH5 : (((@Zlength Z) (cards_l)) = m)) (PreH6 : (0 <= card)) (PreH7 : (card < m)) (PreH8 : (value = ((@Znth Z) (card) (cards_l) (0)))) (PreH9 : (1 <= value)) (PreH10 : (value <= 4)) (PreH11 : forall (k : Z), (((1 <= k) /\ (k <= 4)) -> (((((@Znth Z) ((k - 1 )) (counts_l) (0)) = (CardFrequency (((@sublist Z) (0) (card) (cards_l))) (k))) /\ (0 <= ((@Znth Z) ((k - 1 )) (counts_l) (0)))) /\ (((@Znth Z) ((k - 1 )) (counts_l) (0)) <= (CardFrequency (cards_l) (k)))))),
  (IntArray.full counts 4 counts_l )
  **  ((( &( "cards" ) )) # Ptr  |-> cards)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "counts" ) )) # Ptr  |-> counts)
  **  ((( &( "kind" ) )) # Int  |-> kind)
  **  ((( &( "card" ) )) # Int  |-> card)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (IntArray.full cards m cards_l )
|--
  “ (((Znth (value - 1 ) counts_l 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (value - 1 ) counts_l 0) + 1 )) ”
).

Definition count_cards_safety_wit_9_split_goal_1 :=
forall (cards_l: (@list Z)) (cards: Z) (m: Z) (counts: Z) (counts_l: (@list Z)) (kind: Z) (card: Z) (value: Z)  (PreH1 : (1 <= m)) (PreH2 : (m <= 120)) (PreH3 : (CardsAdmissible cards_l m )) (PreH4 : (kind = 4)) (PreH5 : (((@Zlength Z) (cards_l)) = m)) (PreH6 : (0 <= card)) (PreH7 : (card < m)) (PreH8 : (value = ((@Znth Z) (card) (cards_l) (0)))) (PreH9 : (1 <= value)) (PreH10 : (value <= 4)) (PreH11 : forall (k : Z), (((1 <= k) /\ (k <= 4)) -> (((((@Znth Z) ((k - 1 )) (counts_l) (0)) = (CardFrequency (((@sublist Z) (0) (card) (cards_l))) (k))) /\ (0 <= ((@Znth Z) ((k - 1 )) (counts_l) (0)))) /\ (((@Znth Z) ((k - 1 )) (counts_l) (0)) <= (CardFrequency (cards_l) (k)))))),
  (IntArray.full counts 4 counts_l )
  **  ((( &( "cards" ) )) # Ptr  |-> cards)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "counts" ) )) # Ptr  |-> counts)
  **  ((( &( "kind" ) )) # Int  |-> kind)
  **  ((( &( "card" ) )) # Int  |-> card)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (IntArray.full cards m cards_l )
|--
  “ (((Znth (value - 1 ) counts_l 0) + 1 ) <= INT_MAX) ”
.

Definition count_cards_safety_wit_9_split_goal_2 :=
forall (cards_l: (@list Z)) (cards: Z) (m: Z) (counts: Z) (counts_l: (@list Z)) (kind: Z) (card: Z) (value: Z)  (PreH1 : (1 <= m)) (PreH2 : (m <= 120)) (PreH3 : (CardsAdmissible cards_l m )) (PreH4 : (kind = 4)) (PreH5 : (((@Zlength Z) (cards_l)) = m)) (PreH6 : (0 <= card)) (PreH7 : (card < m)) (PreH8 : (value = ((@Znth Z) (card) (cards_l) (0)))) (PreH9 : (1 <= value)) (PreH10 : (value <= 4)) (PreH11 : forall (k : Z), (((1 <= k) /\ (k <= 4)) -> (((((@Znth Z) ((k - 1 )) (counts_l) (0)) = (CardFrequency (((@sublist Z) (0) (card) (cards_l))) (k))) /\ (0 <= ((@Znth Z) ((k - 1 )) (counts_l) (0)))) /\ (((@Znth Z) ((k - 1 )) (counts_l) (0)) <= (CardFrequency (cards_l) (k)))))),
  (IntArray.full counts 4 counts_l )
  **  ((( &( "cards" ) )) # Ptr  |-> cards)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "counts" ) )) # Ptr  |-> counts)
  **  ((( &( "kind" ) )) # Int  |-> kind)
  **  ((( &( "card" ) )) # Int  |-> card)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (IntArray.full cards m cards_l )
|--
  “ ((INT_MIN) <= ((Znth (value - 1 ) counts_l 0) + 1 )) ”
.

Definition count_cards_safety_wit_10 :=
forall (cards_l: (@list Z)) (cards: Z) (m: Z) (counts: Z) (counts_l: (@list Z)) (kind: Z) (card: Z) (value: Z)  (PreH1 : (1 <= m)) (PreH2 : (m <= 120)) (PreH3 : (CardsAdmissible cards_l m )) (PreH4 : (kind = 4)) (PreH5 : (((@Zlength Z) (cards_l)) = m)) (PreH6 : (0 <= card)) (PreH7 : (card < m)) (PreH8 : (value = ((@Znth Z) (card) (cards_l) (0)))) (PreH9 : (1 <= value)) (PreH10 : (value <= 4)) (PreH11 : forall (k : Z), (((1 <= k) /\ (k <= 4)) -> (((((@Znth Z) ((k - 1 )) (counts_l) (0)) = (CardFrequency (((@sublist Z) (0) (card) (cards_l))) (k))) /\ (0 <= ((@Znth Z) ((k - 1 )) (counts_l) (0)))) /\ (((@Znth Z) ((k - 1 )) (counts_l) (0)) <= (CardFrequency (cards_l) (k)))))),
  ((( &( "cards" ) )) # Ptr  |-> cards)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "counts" ) )) # Ptr  |-> counts)
  **  ((( &( "kind" ) )) # Int  |-> kind)
  **  ((( &( "card" ) )) # Int  |-> card)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (IntArray.full cards m cards_l )
  **  (IntArray.full counts 4 counts_l )
|--
  “ ((value - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (value - 1 )) ”
.

Definition count_cards_safety_wit_11 :=
forall (cards_l: (@list Z)) (cards: Z) (m: Z) (counts: Z) (counts_l: (@list Z)) (kind: Z) (card: Z) (value: Z)  (PreH1 : (1 <= m)) (PreH2 : (m <= 120)) (PreH3 : (CardsAdmissible cards_l m )) (PreH4 : (kind = 4)) (PreH5 : (((@Zlength Z) (cards_l)) = m)) (PreH6 : (0 <= card)) (PreH7 : (card < m)) (PreH8 : (value = ((@Znth Z) (card) (cards_l) (0)))) (PreH9 : (1 <= value)) (PreH10 : (value <= 4)) (PreH11 : forall (k : Z), (((1 <= k) /\ (k <= 4)) -> (((((@Znth Z) ((k - 1 )) (counts_l) (0)) = (CardFrequency (((@sublist Z) (0) (card) (cards_l))) (k))) /\ (0 <= ((@Znth Z) ((k - 1 )) (counts_l) (0)))) /\ (((@Znth Z) ((k - 1 )) (counts_l) (0)) <= (CardFrequency (cards_l) (k)))))),
  ((( &( "cards" ) )) # Ptr  |-> cards)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "counts" ) )) # Ptr  |-> counts)
  **  ((( &( "kind" ) )) # Int  |-> kind)
  **  ((( &( "card" ) )) # Int  |-> card)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (IntArray.full cards m cards_l )
  **  (IntArray.full counts 4 counts_l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_cards_safety_wit_12 :=
forall (cards_l: (@list Z)) (cards: Z) (m: Z) (counts: Z) (counts_l: (@list Z)) (kind: Z) (card: Z) (value: Z)  (PreH1 : (1 <= m)) (PreH2 : (m <= 120)) (PreH3 : (CardsAdmissible cards_l m )) (PreH4 : (kind = 4)) (PreH5 : (((@Zlength Z) (cards_l)) = m)) (PreH6 : (0 <= card)) (PreH7 : (card < m)) (PreH8 : (value = ((@Znth Z) (card) (cards_l) (0)))) (PreH9 : (1 <= value)) (PreH10 : (value <= 4)) (PreH11 : forall (k : Z), (((1 <= k) /\ (k <= 4)) -> (((((@Znth Z) ((k - 1 )) (counts_l) (0)) = (CardFrequency (((@sublist Z) (0) (card) (cards_l))) (k))) /\ (0 <= ((@Znth Z) ((k - 1 )) (counts_l) (0)))) /\ (((@Znth Z) ((k - 1 )) (counts_l) (0)) <= (CardFrequency (cards_l) (k)))))),
  (IntArray.full counts 4 counts_l )
  **  ((( &( "cards" ) )) # Ptr  |-> cards)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "counts" ) )) # Ptr  |-> counts)
  **  ((( &( "kind" ) )) # Int  |-> kind)
  **  ((( &( "card" ) )) # Int  |-> card)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (IntArray.full cards m cards_l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_cards_safety_wit_13 :=
forall (cards_l: (@list Z)) (cards: Z) (m: Z) (counts: Z) (counts_l: (@list Z)) (kind: Z) (card: Z) (value: Z)  (PreH1 : (1 <= m)) (PreH2 : (m <= 120)) (PreH3 : (CardsAdmissible cards_l m )) (PreH4 : (kind = 4)) (PreH5 : (((@Zlength Z) (cards_l)) = m)) (PreH6 : (0 <= card)) (PreH7 : (card < m)) (PreH8 : (value = ((@Znth Z) (card) (cards_l) (0)))) (PreH9 : (1 <= value)) (PreH10 : (value <= 4)) (PreH11 : forall (k : Z), (((1 <= k) /\ (k <= 4)) -> (((((@Znth Z) ((k - 1 )) (counts_l) (0)) = (CardFrequency (((@sublist Z) (0) (card) (cards_l))) (k))) /\ (0 <= ((@Znth Z) ((k - 1 )) (counts_l) (0)))) /\ (((@Znth Z) ((k - 1 )) (counts_l) (0)) <= (CardFrequency (cards_l) (k)))))),
  (IntArray.full counts 4 ((@replace_Znth Z) ((value - 1 )) (((Znth (value - 1 ) counts_l 0) + 1 )) (counts_l)) )
  **  ((( &( "cards" ) )) # Ptr  |-> cards)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "counts" ) )) # Ptr  |-> counts)
  **  ((( &( "kind" ) )) # Int  |-> kind)
  **  ((( &( "card" ) )) # Int  |-> card)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (IntArray.full cards m cards_l )
|--
  “ ((card + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (card + 1 )) ”
.

Definition count_cards_safety_wit_14 :=
forall (cards_l: (@list Z)) (cards: Z) (m: Z) (counts: Z) (counts_l: (@list Z)) (kind: Z) (card: Z) (value: Z)  (PreH1 : (1 <= m)) (PreH2 : (m <= 120)) (PreH3 : (CardsAdmissible cards_l m )) (PreH4 : (kind = 4)) (PreH5 : (((@Zlength Z) (cards_l)) = m)) (PreH6 : (0 <= card)) (PreH7 : (card < m)) (PreH8 : (value = ((@Znth Z) (card) (cards_l) (0)))) (PreH9 : (1 <= value)) (PreH10 : (value <= 4)) (PreH11 : forall (k : Z), (((1 <= k) /\ (k <= 4)) -> (((((@Znth Z) ((k - 1 )) (counts_l) (0)) = (CardFrequency (((@sublist Z) (0) (card) (cards_l))) (k))) /\ (0 <= ((@Znth Z) ((k - 1 )) (counts_l) (0)))) /\ (((@Znth Z) ((k - 1 )) (counts_l) (0)) <= (CardFrequency (cards_l) (k)))))),
  (IntArray.full counts 4 ((@replace_Znth Z) ((value - 1 )) (((Znth (value - 1 ) counts_l 0) + 1 )) (counts_l)) )
  **  ((( &( "cards" ) )) # Ptr  |-> cards)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "counts" ) )) # Ptr  |-> counts)
  **  ((( &( "kind" ) )) # Int  |-> kind)
  **  ((( &( "card" ) )) # Int  |-> card)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (IntArray.full cards m cards_l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_cards_entail_wit_1 :=
(
forall (cards_l: (@list Z)) (cards: Z) (m: Z) (counts: Z)  (PreH1 : (1 <= m)) (PreH2 : (m <= 120)) (PreH3 : (CardsAdmissible cards_l m )),
  ((( &( "kind" ) )) # Int  |-> 0)
  **  ((( &( "cards" ) )) # Ptr  |-> cards)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "counts" ) )) # Ptr  |-> counts)
  **  (IntArray.full cards m cards_l )
  **  (IntArray.undef_full counts 4 )
|--
  EX (counts_l: (@list Z))  (kind: Z) ,
  “ (1 <= m) ”
  &&  “ (m <= 120) ”
  &&  “ (CardsAdmissible cards_l m ) ”
  &&  “ (0 <= kind) ”
  &&  “ (kind <= 4) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < kind)) -> (((@Znth Z) (i) (counts_l) (0)) = 0)) ”
  &&  ((( &( "cards" ) )) # Ptr  |-> cards)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "counts" ) )) # Ptr  |-> counts)
  **  ((( &( "kind" ) )) # Int  |-> kind)
  **  (IntArray.full cards m cards_l )
  **  (IntArray.seg counts 0 kind counts_l )
  **  (IntArray.undef_seg counts kind 4 )
) \/
(
forall (cards_l: (@list Z)) (m: Z)  (PreH1 : (((@Zlength Z) (cards_l)) = m)) (PreH2 : (1 <= m)) (PreH3 : (m <= 120)) (PreH4 : (CardsAdmissible cards_l m )),
  TT && emp 
|--
  “ forall (i : Z), (((0 <= i) /\ (i < 0)) -> (((@Znth Z) (i) ((@nil Z)) (0)) = 0)) ”
  &&  emp
).

Definition count_cards_entail_wit_1_split_goal_1 :=
forall (cards_l: (@list Z)) (m: Z)  (PreH1 : (((@Zlength Z) (cards_l)) = m)) (PreH2 : (1 <= m)) (PreH3 : (m <= 120)) (PreH4 : (CardsAdmissible cards_l m )),
  forall (i : Z), (((0 <= i) /\ (i < 0)) -> (((@Znth Z) (i) ((@nil Z)) (0)) = 0))
.

Definition count_cards_entail_wit_2 :=
(
forall (cards_l: (@list Z)) (cards: Z) (m: Z) (counts: Z) (counts_l: (@list Z)) (kind: Z)  (PreH1 : (kind < 4)) (PreH2 : (1 <= m)) (PreH3 : (m <= 120)) (PreH4 : (CardsAdmissible cards_l m )) (PreH5 : (0 <= kind)) (PreH6 : (kind <= 4)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < kind)) -> (((@Znth Z) (i) (counts_l) (0)) = 0))),
  (IntArray.seg counts 0 (kind + 1 ) ((@app Z) (counts_l) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg counts (kind + 1 ) 4 )
  **  ((( &( "cards" ) )) # Ptr  |-> cards)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "counts" ) )) # Ptr  |-> counts)
  **  ((( &( "kind" ) )) # Int  |-> (kind + 1 ))
  **  (IntArray.full cards m cards_l )
|--
  EX (counts_l_2: (@list Z))  (kind_2: Z) ,
  “ (1 <= m) ”
  &&  “ (m <= 120) ”
  &&  “ (CardsAdmissible cards_l m ) ”
  &&  “ (0 <= kind_2) ”
  &&  “ (kind_2 <= 4) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < kind_2)) -> (((@Znth Z) (i) (counts_l_2) (0)) = 0)) ”
  &&  ((( &( "cards" ) )) # Ptr  |-> cards)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "counts" ) )) # Ptr  |-> counts)
  **  ((( &( "kind" ) )) # Int  |-> kind_2)
  **  (IntArray.full cards m cards_l )
  **  (IntArray.seg counts 0 kind_2 counts_l_2 )
  **  (IntArray.undef_seg counts kind_2 4 )
) \/
(
forall (cards_l: (@list Z)) (m: Z) (counts_l: (@list Z)) (kind: Z)  (PreH1 : (((@Zlength Z) (((@app Z) (counts_l) (((@cons Z) (0) ((@nil Z))))))) = ((kind + 1 ) - 0 ))) (PreH2 : (((@Zlength Z) (cards_l)) = m)) (PreH3 : (kind < 4)) (PreH4 : (1 <= m)) (PreH5 : (m <= 120)) (PreH6 : (CardsAdmissible cards_l m )) (PreH7 : (0 <= kind)) (PreH8 : (kind <= 4)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < kind)) -> (((@Znth Z) (i) (counts_l) (0)) = 0))),
  TT && emp 
|--
  “ forall (i : Z), (((0 <= i) /\ (i < (kind + 1 ))) -> (((@Znth Z) (i) (((@app Z) (counts_l) (((@cons Z) (0) ((@nil Z)))))) (0)) = 0)) ”
  &&  emp
).

Definition count_cards_entail_wit_2_split_goal_1 :=
forall (cards_l: (@list Z)) (m: Z) (counts_l: (@list Z)) (kind: Z)  (PreH1 : (((@Zlength Z) (((@app Z) (counts_l) (((@cons Z) (0) ((@nil Z))))))) = ((kind + 1 ) - 0 ))) (PreH2 : (((@Zlength Z) (cards_l)) = m)) (PreH3 : (kind < 4)) (PreH4 : (1 <= m)) (PreH5 : (m <= 120)) (PreH6 : (CardsAdmissible cards_l m )) (PreH7 : (0 <= kind)) (PreH8 : (kind <= 4)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < kind)) -> (((@Znth Z) (i) (counts_l) (0)) = 0))),
  forall (i : Z), (((0 <= i) /\ (i < (kind + 1 ))) -> (((@Znth Z) (i) (((@app Z) (counts_l) (((@cons Z) (0) ((@nil Z)))))) (0)) = 0))
.

Definition count_cards_entail_wit_3 :=
(
forall (cards_l: (@list Z)) (cards: Z) (m: Z) (counts: Z) (counts_l: (@list Z)) (kind: Z)  (PreH1 : (kind >= 4)) (PreH2 : (1 <= m)) (PreH3 : (m <= 120)) (PreH4 : (CardsAdmissible cards_l m )) (PreH5 : (0 <= kind)) (PreH6 : (kind <= 4)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < kind)) -> (((@Znth Z) (i) (counts_l) (0)) = 0))),
  ((( &( "card" ) )) # Int  |-> 0)
  **  ((( &( "cards" ) )) # Ptr  |-> cards)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "counts" ) )) # Ptr  |-> counts)
  **  ((( &( "kind" ) )) # Int  |-> kind)
  **  (IntArray.full cards m cards_l )
  **  (IntArray.seg counts 0 kind counts_l )
  **  (IntArray.undef_seg counts kind 4 )
|--
  EX (counts_l_2: (@list Z))  (kind_2: Z)  (card: Z) ,
  “ (1 <= m) ”
  &&  “ (m <= 120) ”
  &&  “ (CardsAdmissible cards_l m ) ”
  &&  “ (kind_2 = 4) ”
  &&  “ (((@Zlength Z) (cards_l)) = m) ”
  &&  “ (0 <= card) ”
  &&  “ (card <= m) ”
  &&  “ forall (k : Z), (((1 <= k) /\ (k <= 4)) -> (((((@Znth Z) ((k - 1 )) (counts_l_2) (0)) = (CardFrequency (((@sublist Z) (0) (card) (cards_l))) (k))) /\ (0 <= ((@Znth Z) ((k - 1 )) (counts_l_2) (0)))) /\ (((@Znth Z) ((k - 1 )) (counts_l_2) (0)) <= (CardFrequency (cards_l) (k))))) ”
  &&  ((( &( "cards" ) )) # Ptr  |-> cards)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "counts" ) )) # Ptr  |-> counts)
  **  ((( &( "kind" ) )) # Int  |-> kind_2)
  **  ((( &( "card" ) )) # Int  |-> card)
  **  (IntArray.full cards m cards_l )
  **  (IntArray.full counts 4 counts_l_2 )
) \/
(
forall (cards_l: (@list Z)) (m: Z) (counts_l: (@list Z)) (kind: Z)  (PreH1 : (((@Zlength Z) (counts_l)) = (kind - 0 ))) (PreH2 : (((@Zlength Z) (cards_l)) = m)) (PreH3 : (kind >= 4)) (PreH4 : (1 <= m)) (PreH5 : (m <= 120)) (PreH6 : (CardsAdmissible cards_l m )) (PreH7 : (0 <= kind)) (PreH8 : (kind <= 4)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < kind)) -> (((@Znth Z) (i) (counts_l) (0)) = 0))),
  TT && emp 
|--
  “ forall (k : Z), (((1 <= k) /\ (k <= 4)) -> (((((@Znth Z) ((k - 1 )) (counts_l) (0)) = (CardFrequency (((@sublist Z) (0) (0) (cards_l))) (k))) /\ (0 <= ((@Znth Z) ((k - 1 )) (counts_l) (0)))) /\ (((@Znth Z) ((k - 1 )) (counts_l) (0)) <= (CardFrequency (cards_l) (k))))) ”
  &&  emp
).

Definition count_cards_entail_wit_3_split_goal_1 :=
forall (cards_l: (@list Z)) (m: Z) (counts_l: (@list Z)) (kind: Z)  (PreH1 : (((@Zlength Z) (counts_l)) = (kind - 0 ))) (PreH2 : (((@Zlength Z) (cards_l)) = m)) (PreH3 : (kind >= 4)) (PreH4 : (1 <= m)) (PreH5 : (m <= 120)) (PreH6 : (CardsAdmissible cards_l m )) (PreH7 : (0 <= kind)) (PreH8 : (kind <= 4)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < kind)) -> (((@Znth Z) (i) (counts_l) (0)) = 0))),
  forall (k : Z), (((1 <= k) /\ (k <= 4)) -> (((((@Znth Z) ((k - 1 )) (counts_l) (0)) = (CardFrequency (((@sublist Z) (0) (0) (cards_l))) (k))) /\ (0 <= ((@Znth Z) ((k - 1 )) (counts_l) (0)))) /\ (((@Znth Z) ((k - 1 )) (counts_l) (0)) <= (CardFrequency (cards_l) (k)))))
.

Definition count_cards_entail_wit_4 :=
(
forall (cards_l: (@list Z)) (cards: Z) (m: Z) (counts: Z) (counts_l: (@list Z)) (kind: Z) (card: Z)  (PreH1 : (card < m)) (PreH2 : (1 <= m)) (PreH3 : (m <= 120)) (PreH4 : (CardsAdmissible cards_l m )) (PreH5 : (kind = 4)) (PreH6 : (((@Zlength Z) (cards_l)) = m)) (PreH7 : (0 <= card)) (PreH8 : (card <= m)) (PreH9 : forall (k : Z), (((1 <= k) /\ (k <= 4)) -> (((((@Znth Z) ((k - 1 )) (counts_l) (0)) = (CardFrequency (((@sublist Z) (0) (card) (cards_l))) (k))) /\ (0 <= ((@Znth Z) ((k - 1 )) (counts_l) (0)))) /\ (((@Znth Z) ((k - 1 )) (counts_l) (0)) <= (CardFrequency (cards_l) (k)))))),
  (IntArray.full cards m cards_l )
  **  ((( &( "value" ) )) # Int  |-> (Znth card cards_l 0))
  **  ((( &( "cards" ) )) # Ptr  |-> cards)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "counts" ) )) # Ptr  |-> counts)
  **  ((( &( "kind" ) )) # Int  |-> kind)
  **  ((( &( "card" ) )) # Int  |-> card)
  **  (IntArray.full counts 4 counts_l )
|--
  EX (counts_l_2: (@list Z))  (kind_2: Z)  (card_2: Z)  (value: Z) ,
  “ (1 <= m) ”
  &&  “ (m <= 120) ”
  &&  “ (CardsAdmissible cards_l m ) ”
  &&  “ (kind_2 = 4) ”
  &&  “ (((@Zlength Z) (cards_l)) = m) ”
  &&  “ (0 <= card_2) ”
  &&  “ (card_2 < m) ”
  &&  “ (value = ((@Znth Z) (card_2) (cards_l) (0))) ”
  &&  “ (1 <= value) ”
  &&  “ (value <= 4) ”
  &&  “ forall (k : Z), (((1 <= k) /\ (k <= 4)) -> (((((@Znth Z) ((k - 1 )) (counts_l_2) (0)) = (CardFrequency (((@sublist Z) (0) (card_2) (cards_l))) (k))) /\ (0 <= ((@Znth Z) ((k - 1 )) (counts_l_2) (0)))) /\ (((@Znth Z) ((k - 1 )) (counts_l_2) (0)) <= (CardFrequency (cards_l) (k))))) ”
  &&  ((( &( "cards" ) )) # Ptr  |-> cards)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "counts" ) )) # Ptr  |-> counts)
  **  ((( &( "kind" ) )) # Int  |-> kind_2)
  **  ((( &( "card" ) )) # Int  |-> card_2)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (IntArray.full cards m cards_l )
  **  (IntArray.full counts 4 counts_l_2 )
) \/
(
forall (cards_l: (@list Z)) (m: Z) (counts_l: (@list Z)) (kind: Z) (card: Z)  (PreH1 : (((@Zlength Z) (counts_l)) = 4)) (PreH2 : (card < m)) (PreH3 : (1 <= m)) (PreH4 : (m <= 120)) (PreH5 : (CardsAdmissible cards_l m )) (PreH6 : (kind = 4)) (PreH7 : (((@Zlength Z) (cards_l)) = m)) (PreH8 : (0 <= card)) (PreH9 : (card <= m)) (PreH10 : forall (k : Z), (((1 <= k) /\ (k <= 4)) -> (((((@Znth Z) ((k - 1 )) (counts_l) (0)) = (CardFrequency (((@sublist Z) (0) (card) (cards_l))) (k))) /\ (0 <= ((@Znth Z) ((k - 1 )) (counts_l) (0)))) /\ (((@Znth Z) ((k - 1 )) (counts_l) (0)) <= (CardFrequency (cards_l) (k)))))),
  TT && emp 
|--
  “ (((@Znth Z) (card) (cards_l) (0)) <= 4) ”
  &&  “ (1 <= ((@Znth Z) (card) (cards_l) (0))) ”
  &&  emp
).

Definition count_cards_entail_wit_4_split_goal_1 :=
forall (cards_l: (@list Z)) (m: Z) (counts_l: (@list Z)) (kind: Z) (card: Z)  (PreH1 : (((@Zlength Z) (counts_l)) = 4)) (PreH2 : (card < m)) (PreH3 : (1 <= m)) (PreH4 : (m <= 120)) (PreH5 : (CardsAdmissible cards_l m )) (PreH6 : (kind = 4)) (PreH7 : (((@Zlength Z) (cards_l)) = m)) (PreH8 : (0 <= card)) (PreH9 : (card <= m)) (PreH10 : forall (k : Z), (((1 <= k) /\ (k <= 4)) -> (((((@Znth Z) ((k - 1 )) (counts_l) (0)) = (CardFrequency (((@sublist Z) (0) (card) (cards_l))) (k))) /\ (0 <= ((@Znth Z) ((k - 1 )) (counts_l) (0)))) /\ (((@Znth Z) ((k - 1 )) (counts_l) (0)) <= (CardFrequency (cards_l) (k)))))),
  (((@Znth Z) (card) (cards_l) (0)) <= 4)
.

Definition count_cards_entail_wit_4_split_goal_2 :=
forall (cards_l: (@list Z)) (m: Z) (counts_l: (@list Z)) (kind: Z) (card: Z)  (PreH1 : (((@Zlength Z) (counts_l)) = 4)) (PreH2 : (card < m)) (PreH3 : (1 <= m)) (PreH4 : (m <= 120)) (PreH5 : (CardsAdmissible cards_l m )) (PreH6 : (kind = 4)) (PreH7 : (((@Zlength Z) (cards_l)) = m)) (PreH8 : (0 <= card)) (PreH9 : (card <= m)) (PreH10 : forall (k : Z), (((1 <= k) /\ (k <= 4)) -> (((((@Znth Z) ((k - 1 )) (counts_l) (0)) = (CardFrequency (((@sublist Z) (0) (card) (cards_l))) (k))) /\ (0 <= ((@Znth Z) ((k - 1 )) (counts_l) (0)))) /\ (((@Znth Z) ((k - 1 )) (counts_l) (0)) <= (CardFrequency (cards_l) (k)))))),
  (1 <= ((@Znth Z) (card) (cards_l) (0)))
.

Definition count_cards_entail_wit_5 :=
(
forall (cards_l: (@list Z)) (cards: Z) (m: Z) (counts: Z) (counts_l: (@list Z)) (kind: Z) (card: Z) (value: Z)  (PreH1 : (1 <= m)) (PreH2 : (m <= 120)) (PreH3 : (CardsAdmissible cards_l m )) (PreH4 : (kind = 4)) (PreH5 : (((@Zlength Z) (cards_l)) = m)) (PreH6 : (0 <= card)) (PreH7 : (card < m)) (PreH8 : (value = ((@Znth Z) (card) (cards_l) (0)))) (PreH9 : (1 <= value)) (PreH10 : (value <= 4)) (PreH11 : forall (k : Z), (((1 <= k) /\ (k <= 4)) -> (((((@Znth Z) ((k - 1 )) (counts_l) (0)) = (CardFrequency (((@sublist Z) (0) (card) (cards_l))) (k))) /\ (0 <= ((@Znth Z) ((k - 1 )) (counts_l) (0)))) /\ (((@Znth Z) ((k - 1 )) (counts_l) (0)) <= (CardFrequency (cards_l) (k)))))),
  (IntArray.full counts 4 ((@replace_Znth Z) ((value - 1 )) (((Znth (value - 1 ) counts_l 0) + 1 )) (counts_l)) )
  **  ((( &( "cards" ) )) # Ptr  |-> cards)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "counts" ) )) # Ptr  |-> counts)
  **  ((( &( "kind" ) )) # Int  |-> kind)
  **  ((( &( "card" ) )) # Int  |-> (card + 1 ))
  **  (IntArray.full cards m cards_l )
|--
  EX (counts_l_2: (@list Z))  (kind_2: Z)  (card_2: Z) ,
  “ (1 <= m) ”
  &&  “ (m <= 120) ”
  &&  “ (CardsAdmissible cards_l m ) ”
  &&  “ (kind_2 = 4) ”
  &&  “ (((@Zlength Z) (cards_l)) = m) ”
  &&  “ (0 <= card_2) ”
  &&  “ (card_2 <= m) ”
  &&  “ forall (k : Z), (((1 <= k) /\ (k <= 4)) -> (((((@Znth Z) ((k - 1 )) (counts_l_2) (0)) = (CardFrequency (((@sublist Z) (0) (card_2) (cards_l))) (k))) /\ (0 <= ((@Znth Z) ((k - 1 )) (counts_l_2) (0)))) /\ (((@Znth Z) ((k - 1 )) (counts_l_2) (0)) <= (CardFrequency (cards_l) (k))))) ”
  &&  ((( &( "cards" ) )) # Ptr  |-> cards)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "counts" ) )) # Ptr  |-> counts)
  **  ((( &( "kind" ) )) # Int  |-> kind_2)
  **  ((( &( "card" ) )) # Int  |-> card_2)
  **  (IntArray.full cards m cards_l )
  **  (IntArray.full counts 4 counts_l_2 )
) \/
(
forall (cards_l: (@list Z)) (m: Z) (counts_l: (@list Z)) (kind: Z) (card: Z) (value: Z)  (PreH1 : (((@Zlength Z) (((@replace_Znth Z) ((value - 1 )) (((Znth (value - 1 ) counts_l 0) + 1 )) (counts_l)))) = 4)) (PreH2 : (1 <= m)) (PreH3 : (m <= 120)) (PreH4 : (CardsAdmissible cards_l m )) (PreH5 : (kind = 4)) (PreH6 : (((@Zlength Z) (cards_l)) = m)) (PreH7 : (0 <= card)) (PreH8 : (card < m)) (PreH9 : (value = ((@Znth Z) (card) (cards_l) (0)))) (PreH10 : (1 <= value)) (PreH11 : (value <= 4)) (PreH12 : forall (k : Z), (((1 <= k) /\ (k <= 4)) -> (((((@Znth Z) ((k - 1 )) (counts_l) (0)) = (CardFrequency (((@sublist Z) (0) (card) (cards_l))) (k))) /\ (0 <= ((@Znth Z) ((k - 1 )) (counts_l) (0)))) /\ (((@Znth Z) ((k - 1 )) (counts_l) (0)) <= (CardFrequency (cards_l) (k)))))),
  TT && emp 
|--
  “ forall (k : Z), (((1 <= k) /\ (k <= 4)) -> (((((@Znth Z) ((k - 1 )) (((@replace_Znth Z) ((value - 1 )) (((Znth (value - 1 ) counts_l 0) + 1 )) (counts_l))) (0)) = (CardFrequency (((@sublist Z) (0) ((card + 1 )) (cards_l))) (k))) /\ (0 <= ((@Znth Z) ((k - 1 )) (((@replace_Znth Z) ((value - 1 )) (((Znth (value - 1 ) counts_l 0) + 1 )) (counts_l))) (0)))) /\ (((@Znth Z) ((k - 1 )) (((@replace_Znth Z) ((value - 1 )) (((Znth (value - 1 ) counts_l 0) + 1 )) (counts_l))) (0)) <= (CardFrequency (cards_l) (k))))) ”
  &&  emp
).

Definition count_cards_entail_wit_5_split_goal_1 :=
forall (cards_l: (@list Z)) (m: Z) (counts_l: (@list Z)) (kind: Z) (card: Z) (value: Z)  (PreH1 : (((@Zlength Z) (((@replace_Znth Z) ((value - 1 )) (((Znth (value - 1 ) counts_l 0) + 1 )) (counts_l)))) = 4)) (PreH2 : (1 <= m)) (PreH3 : (m <= 120)) (PreH4 : (CardsAdmissible cards_l m )) (PreH5 : (kind = 4)) (PreH6 : (((@Zlength Z) (cards_l)) = m)) (PreH7 : (0 <= card)) (PreH8 : (card < m)) (PreH9 : (value = ((@Znth Z) (card) (cards_l) (0)))) (PreH10 : (1 <= value)) (PreH11 : (value <= 4)) (PreH12 : forall (k : Z), (((1 <= k) /\ (k <= 4)) -> (((((@Znth Z) ((k - 1 )) (counts_l) (0)) = (CardFrequency (((@sublist Z) (0) (card) (cards_l))) (k))) /\ (0 <= ((@Znth Z) ((k - 1 )) (counts_l) (0)))) /\ (((@Znth Z) ((k - 1 )) (counts_l) (0)) <= (CardFrequency (cards_l) (k)))))),
  forall (k : Z), (((1 <= k) /\ (k <= 4)) -> (((((@Znth Z) ((k - 1 )) (((@replace_Znth Z) ((value - 1 )) (((Znth (value - 1 ) counts_l 0) + 1 )) (counts_l))) (0)) = (CardFrequency (((@sublist Z) (0) ((card + 1 )) (cards_l))) (k))) /\ (0 <= ((@Znth Z) ((k - 1 )) (((@replace_Znth Z) ((value - 1 )) (((Znth (value - 1 ) counts_l 0) + 1 )) (counts_l))) (0)))) /\ (((@Znth Z) ((k - 1 )) (((@replace_Znth Z) ((value - 1 )) (((Znth (value - 1 ) counts_l 0) + 1 )) (counts_l))) (0)) <= (CardFrequency (cards_l) (k)))))
.

Definition count_cards_return_wit_1 :=
(
forall (cards_l: (@list Z)) (cards: Z) (m: Z) (counts: Z) (counts_l: (@list Z)) (kind: Z) (card: Z)  (PreH1 : (card >= m)) (PreH2 : (1 <= m)) (PreH3 : (m <= 120)) (PreH4 : (CardsAdmissible cards_l m )) (PreH5 : (kind = 4)) (PreH6 : (((@Zlength Z) (cards_l)) = m)) (PreH7 : (0 <= card)) (PreH8 : (card <= m)) (PreH9 : forall (k : Z), (((1 <= k) /\ (k <= 4)) -> (((((@Znth Z) ((k - 1 )) (counts_l) (0)) = (CardFrequency (((@sublist Z) (0) (card) (cards_l))) (k))) /\ (0 <= ((@Znth Z) ((k - 1 )) (counts_l) (0)))) /\ (((@Znth Z) ((k - 1 )) (counts_l) (0)) <= (CardFrequency (cards_l) (k)))))),
  (IntArray.full cards m cards_l )
  **  (IntArray.full counts 4 counts_l )
|--
  EX (counts_l_2: (@list Z)) ,
  “ forall (k : Z), (((1 <= k) /\ (k <= 4)) -> (((@Znth Z) ((k - 1 )) (counts_l_2) (0)) = (CardFrequency (cards_l) (k)))) ”
  &&  (IntArray.full cards m cards_l )
  **  (IntArray.full counts 4 counts_l_2 )
) \/
(
forall (cards_l: (@list Z)) (m: Z) (counts_l: (@list Z)) (kind: Z) (card: Z)  (PreH1 : (card >= m)) (PreH2 : (1 <= m)) (PreH3 : (m <= 120)) (PreH4 : (CardsAdmissible cards_l m )) (PreH5 : (kind = 4)) (PreH6 : (((@Zlength Z) (cards_l)) = m)) (PreH7 : (0 <= card)) (PreH8 : (card <= m)) (PreH9 : forall (k : Z), (((1 <= k) /\ (k <= 4)) -> (((((@Znth Z) ((k - 1 )) (counts_l) (0)) = (CardFrequency (((@sublist Z) (0) (card) (cards_l))) (k))) /\ (0 <= ((@Znth Z) ((k - 1 )) (counts_l) (0)))) /\ (((@Znth Z) ((k - 1 )) (counts_l) (0)) <= (CardFrequency (cards_l) (k)))))),
  TT && emp 
|--
  “ forall (k : Z), (((1 <= k) /\ (k <= 4)) -> (((@Znth Z) ((k - 1 )) (counts_l) (0)) = (CardFrequency (cards_l) (k)))) ”
  &&  emp
).

Definition count_cards_return_wit_1_split_goal_1 :=
forall (cards_l: (@list Z)) (m: Z) (counts_l: (@list Z)) (kind: Z) (card: Z)  (PreH1 : (card >= m)) (PreH2 : (1 <= m)) (PreH3 : (m <= 120)) (PreH4 : (CardsAdmissible cards_l m )) (PreH5 : (kind = 4)) (PreH6 : (((@Zlength Z) (cards_l)) = m)) (PreH7 : (0 <= card)) (PreH8 : (card <= m)) (PreH9 : forall (k : Z), (((1 <= k) /\ (k <= 4)) -> (((((@Znth Z) ((k - 1 )) (counts_l) (0)) = (CardFrequency (((@sublist Z) (0) (card) (cards_l))) (k))) /\ (0 <= ((@Znth Z) ((k - 1 )) (counts_l) (0)))) /\ (((@Znth Z) ((k - 1 )) (counts_l) (0)) <= (CardFrequency (cards_l) (k)))))),
  forall (k : Z), (((1 <= k) /\ (k <= 4)) -> (((@Znth Z) ((k - 1 )) (counts_l) (0)) = (CardFrequency (cards_l) (k))))
.

Definition count_cards_partial_solve_wit_1 :=
forall (cards_l: (@list Z)) (cards: Z) (m: Z) (counts: Z) (counts_l: (@list Z)) (kind: Z)  (PreH1 : (kind < 4)) (PreH2 : (1 <= m)) (PreH3 : (m <= 120)) (PreH4 : (CardsAdmissible cards_l m )) (PreH5 : (0 <= kind)) (PreH6 : (kind <= 4)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < kind)) -> (((@Znth Z) (i) (counts_l) (0)) = 0))),
  (IntArray.full cards m cards_l )
  **  (IntArray.seg counts 0 kind counts_l )
  **  (IntArray.undef_seg counts kind 4 )
|--
  “ (kind < 4) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 120) ”
  &&  “ (CardsAdmissible cards_l m ) ”
  &&  “ (0 <= kind) ”
  &&  “ (kind <= 4) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < kind)) -> (((@Znth Z) (i) (counts_l) (0)) = 0)) ”
  &&  (((counts + (kind * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg counts (kind + 1 ) 4 )
  **  (IntArray.full cards m cards_l )
  **  (IntArray.seg counts 0 kind counts_l )
.

Definition count_cards_partial_solve_wit_2 :=
forall (cards_l: (@list Z)) (cards: Z) (m: Z) (counts: Z) (counts_l: (@list Z)) (kind: Z) (card: Z)  (PreH1 : (card < m)) (PreH2 : (1 <= m)) (PreH3 : (m <= 120)) (PreH4 : (CardsAdmissible cards_l m )) (PreH5 : (kind = 4)) (PreH6 : (((@Zlength Z) (cards_l)) = m)) (PreH7 : (0 <= card)) (PreH8 : (card <= m)) (PreH9 : forall (k : Z), (((1 <= k) /\ (k <= 4)) -> (((((@Znth Z) ((k - 1 )) (counts_l) (0)) = (CardFrequency (((@sublist Z) (0) (card) (cards_l))) (k))) /\ (0 <= ((@Znth Z) ((k - 1 )) (counts_l) (0)))) /\ (((@Znth Z) ((k - 1 )) (counts_l) (0)) <= (CardFrequency (cards_l) (k)))))),
  (IntArray.full cards m cards_l )
  **  (IntArray.full counts 4 counts_l )
|--
  “ (card < m) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 120) ”
  &&  “ (CardsAdmissible cards_l m ) ”
  &&  “ (kind = 4) ”
  &&  “ (((@Zlength Z) (cards_l)) = m) ”
  &&  “ (0 <= card) ”
  &&  “ (card <= m) ”
  &&  “ forall (k : Z), (((1 <= k) /\ (k <= 4)) -> (((((@Znth Z) ((k - 1 )) (counts_l) (0)) = (CardFrequency (((@sublist Z) (0) (card) (cards_l))) (k))) /\ (0 <= ((@Znth Z) ((k - 1 )) (counts_l) (0)))) /\ (((@Znth Z) ((k - 1 )) (counts_l) (0)) <= (CardFrequency (cards_l) (k))))) ”
  &&  (((cards + (card * sizeof(INT)))) # Int  |-> (Znth card cards_l 0))
  **  (IntArray.missing_i cards card 0 m cards_l )
  **  (IntArray.full counts 4 counts_l )
.

Definition count_cards_partial_solve_wit_3 :=
forall (cards_l: (@list Z)) (cards: Z) (m: Z) (counts: Z) (counts_l: (@list Z)) (kind: Z) (card: Z) (value: Z)  (PreH1 : (1 <= m)) (PreH2 : (m <= 120)) (PreH3 : (CardsAdmissible cards_l m )) (PreH4 : (kind = 4)) (PreH5 : (((@Zlength Z) (cards_l)) = m)) (PreH6 : (0 <= card)) (PreH7 : (card < m)) (PreH8 : (value = ((@Znth Z) (card) (cards_l) (0)))) (PreH9 : (1 <= value)) (PreH10 : (value <= 4)) (PreH11 : forall (k : Z), (((1 <= k) /\ (k <= 4)) -> (((((@Znth Z) ((k - 1 )) (counts_l) (0)) = (CardFrequency (((@sublist Z) (0) (card) (cards_l))) (k))) /\ (0 <= ((@Znth Z) ((k - 1 )) (counts_l) (0)))) /\ (((@Znth Z) ((k - 1 )) (counts_l) (0)) <= (CardFrequency (cards_l) (k)))))),
  (IntArray.full cards m cards_l )
  **  (IntArray.full counts 4 counts_l )
|--
  “ (1 <= m) ”
  &&  “ (m <= 120) ”
  &&  “ (CardsAdmissible cards_l m ) ”
  &&  “ (kind = 4) ”
  &&  “ (((@Zlength Z) (cards_l)) = m) ”
  &&  “ (0 <= card) ”
  &&  “ (card < m) ”
  &&  “ (value = ((@Znth Z) (card) (cards_l) (0))) ”
  &&  “ (1 <= value) ”
  &&  “ (value <= 4) ”
  &&  “ forall (k : Z), (((1 <= k) /\ (k <= 4)) -> (((((@Znth Z) ((k - 1 )) (counts_l) (0)) = (CardFrequency (((@sublist Z) (0) (card) (cards_l))) (k))) /\ (0 <= ((@Znth Z) ((k - 1 )) (counts_l) (0)))) /\ (((@Znth Z) ((k - 1 )) (counts_l) (0)) <= (CardFrequency (cards_l) (k))))) ”
  &&  (((counts + ((value - 1 ) * sizeof(INT)))) # Int  |-> (Znth (value - 1 ) counts_l 0))
  **  (IntArray.missing_i counts (value - 1 ) 0 4 counts_l )
  **  (IntArray.full cards m cards_l )
.

Definition count_cards_partial_solve_wit_4 :=
forall (cards_l: (@list Z)) (cards: Z) (m: Z) (counts: Z) (counts_l: (@list Z)) (kind: Z) (card: Z) (value: Z)  (PreH1 : (1 <= m)) (PreH2 : (m <= 120)) (PreH3 : (CardsAdmissible cards_l m )) (PreH4 : (kind = 4)) (PreH5 : (((@Zlength Z) (cards_l)) = m)) (PreH6 : (0 <= card)) (PreH7 : (card < m)) (PreH8 : (value = ((@Znth Z) (card) (cards_l) (0)))) (PreH9 : (1 <= value)) (PreH10 : (value <= 4)) (PreH11 : forall (k : Z), (((1 <= k) /\ (k <= 4)) -> (((((@Znth Z) ((k - 1 )) (counts_l) (0)) = (CardFrequency (((@sublist Z) (0) (card) (cards_l))) (k))) /\ (0 <= ((@Znth Z) ((k - 1 )) (counts_l) (0)))) /\ (((@Znth Z) ((k - 1 )) (counts_l) (0)) <= (CardFrequency (cards_l) (k)))))),
  (IntArray.full counts 4 counts_l )
  **  (IntArray.full cards m cards_l )
|--
  “ (1 <= m) ”
  &&  “ (m <= 120) ”
  &&  “ (CardsAdmissible cards_l m ) ”
  &&  “ (kind = 4) ”
  &&  “ (((@Zlength Z) (cards_l)) = m) ”
  &&  “ (0 <= card) ”
  &&  “ (card < m) ”
  &&  “ (value = ((@Znth Z) (card) (cards_l) (0))) ”
  &&  “ (1 <= value) ”
  &&  “ (value <= 4) ”
  &&  “ forall (k : Z), (((1 <= k) /\ (k <= 4)) -> (((((@Znth Z) ((k - 1 )) (counts_l) (0)) = (CardFrequency (((@sublist Z) (0) (card) (cards_l))) (k))) /\ (0 <= ((@Znth Z) ((k - 1 )) (counts_l) (0)))) /\ (((@Znth Z) ((k - 1 )) (counts_l) (0)) <= (CardFrequency (cards_l) (k))))) ”
  &&  (((counts + ((value - 1 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i counts (value - 1 ) 0 4 counts_l )
  **  (IntArray.full cards m cards_l )
.

(*----- Function turtle_predecessor -----*)

Definition turtle_predecessor_safety_wit_1 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride: Z) (count: Z)  (PreH1 : (1 <= total)) (PreH2 : (total <= 2825761)) (PreH3 : (0 <= index)) (PreH4 : (index < total)) (PreH5 : (1 <= stride)) (PreH6 : (stride <= 68921)) (PreH7 : (0 <= count)) (PreH8 : (count <= 40)) (PreH9 : ((0 < count) -> ((0 <= (index - stride )) /\ ((index - stride ) < index)))),
  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride" ) )) # Int  |-> stride)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (IntArray.full table total values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition turtle_predecessor_safety_wit_2 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride: Z) (count: Z)  (PreH1 : (count > 0)) (PreH2 : (1 <= total)) (PreH3 : (total <= 2825761)) (PreH4 : (0 <= index)) (PreH5 : (index < total)) (PreH6 : (1 <= stride)) (PreH7 : (stride <= 68921)) (PreH8 : (0 <= count)) (PreH9 : (count <= 40)) (PreH10 : ((0 < count) -> ((0 <= (index - stride )) /\ ((index - stride ) < index)))),
  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride" ) )) # Int  |-> stride)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (IntArray.full table total values )
|--
  “ ((index - stride ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (index - stride )) ”
.

Definition turtle_predecessor_safety_wit_3 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride: Z) (count: Z)  (PreH1 : (count <= 0)) (PreH2 : (1 <= total)) (PreH3 : (total <= 2825761)) (PreH4 : (0 <= index)) (PreH5 : (index < total)) (PreH6 : (1 <= stride)) (PreH7 : (stride <= 68921)) (PreH8 : (0 <= count)) (PreH9 : (count <= 40)) (PreH10 : ((0 < count) -> ((0 <= (index - stride )) /\ ((index - stride ) < index)))),
  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride" ) )) # Int  |-> stride)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (IntArray.full table total values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition turtle_predecessor_return_wit_1 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride: Z) (count: Z)  (PreH1 : (count <= 0)) (PreH2 : (1 <= total)) (PreH3 : (total <= 2825761)) (PreH4 : (0 <= index)) (PreH5 : (index < total)) (PreH6 : (1 <= stride)) (PreH7 : (stride <= 68921)) (PreH8 : (0 <= count)) (PreH9 : (count <= 40)) (PreH10 : ((0 < count) -> ((0 <= (index - stride )) /\ ((index - stride ) < index)))),
  (IntArray.full table total values )
|--
  “ ((0 < count) -> (0 = ((@Znth Z) ((index - stride )) (values) (0)))) ”
  &&  “ ((count = 0) -> (0 = 0)) ”
  &&  (IntArray.full table total values )
.

Definition turtle_predecessor_return_wit_2 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride: Z) (count: Z)  (PreH1 : (count > 0)) (PreH2 : (1 <= total)) (PreH3 : (total <= 2825761)) (PreH4 : (0 <= index)) (PreH5 : (index < total)) (PreH6 : (1 <= stride)) (PreH7 : (stride <= 68921)) (PreH8 : (0 <= count)) (PreH9 : (count <= 40)) (PreH10 : ((0 < count) -> ((0 <= (index - stride )) /\ ((index - stride ) < index)))),
  (IntArray.full table total values )
|--
  “ ((0 < count) -> ((Znth (index - stride ) values 0) = ((@Znth Z) ((index - stride )) (values) (0)))) ”
  &&  “ ((count = 0) -> ((Znth (index - stride ) values 0) = 0)) ”
  &&  (IntArray.full table total values )
.

Definition turtle_predecessor_partial_solve_wit_1 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride: Z) (count: Z)  (PreH1 : (count > 0)) (PreH2 : (1 <= total)) (PreH3 : (total <= 2825761)) (PreH4 : (0 <= index)) (PreH5 : (index < total)) (PreH6 : (1 <= stride)) (PreH7 : (stride <= 68921)) (PreH8 : (0 <= count)) (PreH9 : (count <= 40)) (PreH10 : ((0 < count) -> ((0 <= (index - stride )) /\ ((index - stride ) < index)))),
  (IntArray.full table total values )
|--
  “ (count > 0) ”
  &&  “ (1 <= total) ”
  &&  “ (total <= 2825761) ”
  &&  “ (0 <= index) ”
  &&  “ (index < total) ”
  &&  “ (1 <= stride) ”
  &&  “ (stride <= 68921) ”
  &&  “ (0 <= count) ”
  &&  “ (count <= 40) ”
  &&  “ ((0 < count) -> ((0 <= (index - stride )) /\ ((index - stride ) < index))) ”
  &&  (((table + ((index - stride ) * sizeof(INT)))) # Int  |-> (Znth (index - stride ) values 0))
  **  (IntArray.missing_i table (index - stride ) 0 total values )
.

(*----- Function turtle_cell -----*)

Definition turtle_cell_safety_wit_1 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z)  (PreH1 : (1 <= total)) (PreH2 : (total <= 2825761)) (PreH3 : (0 <= index)) (PreH4 : (index < total)) (PreH5 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH6 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH7 : (0 <= score)) (PreH8 : (score <= 100)) (PreH9 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
  **  (IntArray.full table total values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition turtle_cell_safety_wit_2 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 > retval_2)) (PreH2 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH3 : ((c = 0) -> (retval_3 = 0))) (PreH4 : (retval_2 > retval)) (PreH5 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH6 : ((b = 0) -> (retval_2 = 0))) (PreH7 : (retval > 0)) (PreH8 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH9 : ((a = 0) -> (retval = 0))) (PreH10 : (1 <= total)) (PreH11 : (total <= 2825761)) (PreH12 : (0 <= index)) (PreH13 : (index < total)) (PreH14 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH15 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH16 : (0 <= score)) (PreH17 : (score <= 100)) (PreH18 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_3)
  **  ((( &( "best" ) )) # Int  |-> retval_3)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition turtle_cell_safety_wit_3 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 > retval_2)) (PreH2 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH3 : ((c = 0) -> (retval_3 = 0))) (PreH4 : (retval_2 > 0)) (PreH5 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH6 : ((b = 0) -> (retval_2 = 0))) (PreH7 : (retval <= 0)) (PreH8 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH9 : ((a = 0) -> (retval = 0))) (PreH10 : (1 <= total)) (PreH11 : (total <= 2825761)) (PreH12 : (0 <= index)) (PreH13 : (index < total)) (PreH14 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH15 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH16 : (0 <= score)) (PreH17 : (score <= 100)) (PreH18 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_3)
  **  ((( &( "best" ) )) # Int  |-> retval_3)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition turtle_cell_safety_wit_4 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 > retval)) (PreH2 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH3 : ((c = 0) -> (retval_3 = 0))) (PreH4 : (retval_2 <= retval)) (PreH5 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH6 : ((b = 0) -> (retval_2 = 0))) (PreH7 : (retval > 0)) (PreH8 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH9 : ((a = 0) -> (retval = 0))) (PreH10 : (1 <= total)) (PreH11 : (total <= 2825761)) (PreH12 : (0 <= index)) (PreH13 : (index < total)) (PreH14 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH15 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH16 : (0 <= score)) (PreH17 : (score <= 100)) (PreH18 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_3)
  **  ((( &( "best" ) )) # Int  |-> retval_3)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition turtle_cell_safety_wit_5 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 > 0)) (PreH2 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH3 : ((c = 0) -> (retval_3 = 0))) (PreH4 : (retval_2 <= 0)) (PreH5 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH6 : ((b = 0) -> (retval_2 = 0))) (PreH7 : (retval <= 0)) (PreH8 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH9 : ((a = 0) -> (retval = 0))) (PreH10 : (1 <= total)) (PreH11 : (total <= 2825761)) (PreH12 : (0 <= index)) (PreH13 : (index < total)) (PreH14 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH15 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH16 : (0 <= score)) (PreH17 : (score <= 100)) (PreH18 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_3)
  **  ((( &( "best" ) )) # Int  |-> retval_3)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition turtle_cell_safety_wit_6 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <= retval_2)) (PreH2 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH3 : ((c = 0) -> (retval_3 = 0))) (PreH4 : (retval_2 > retval)) (PreH5 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH6 : ((b = 0) -> (retval_2 = 0))) (PreH7 : (retval > 0)) (PreH8 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH9 : ((a = 0) -> (retval = 0))) (PreH10 : (1 <= total)) (PreH11 : (total <= 2825761)) (PreH12 : (0 <= index)) (PreH13 : (index < total)) (PreH14 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH15 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH16 : (0 <= score)) (PreH17 : (score <= 100)) (PreH18 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_3)
  **  ((( &( "best" ) )) # Int  |-> retval_2)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition turtle_cell_safety_wit_7 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <= retval_2)) (PreH2 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH3 : ((c = 0) -> (retval_3 = 0))) (PreH4 : (retval_2 > 0)) (PreH5 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH6 : ((b = 0) -> (retval_2 = 0))) (PreH7 : (retval <= 0)) (PreH8 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH9 : ((a = 0) -> (retval = 0))) (PreH10 : (1 <= total)) (PreH11 : (total <= 2825761)) (PreH12 : (0 <= index)) (PreH13 : (index < total)) (PreH14 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH15 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH16 : (0 <= score)) (PreH17 : (score <= 100)) (PreH18 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_3)
  **  ((( &( "best" ) )) # Int  |-> retval_2)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition turtle_cell_safety_wit_8 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <= retval)) (PreH2 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH3 : ((c = 0) -> (retval_3 = 0))) (PreH4 : (retval_2 <= retval)) (PreH5 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH6 : ((b = 0) -> (retval_2 = 0))) (PreH7 : (retval > 0)) (PreH8 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH9 : ((a = 0) -> (retval = 0))) (PreH10 : (1 <= total)) (PreH11 : (total <= 2825761)) (PreH12 : (0 <= index)) (PreH13 : (index < total)) (PreH14 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH15 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH16 : (0 <= score)) (PreH17 : (score <= 100)) (PreH18 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_3)
  **  ((( &( "best" ) )) # Int  |-> retval)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition turtle_cell_safety_wit_9 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <= 0)) (PreH2 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH3 : ((c = 0) -> (retval_3 = 0))) (PreH4 : (retval_2 <= 0)) (PreH5 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH6 : ((b = 0) -> (retval_2 = 0))) (PreH7 : (retval <= 0)) (PreH8 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH9 : ((a = 0) -> (retval = 0))) (PreH10 : (1 <= total)) (PreH11 : (total <= 2825761)) (PreH12 : (0 <= index)) (PreH13 : (index < total)) (PreH14 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH15 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH16 : (0 <= score)) (PreH17 : (score <= 100)) (PreH18 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_3)
  **  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition turtle_cell_safety_wit_10 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <= 0)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 <= 0)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 <= 0)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval <= 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_4)
  **  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((0 + score ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (0 + score )) ”
.

Definition turtle_cell_safety_wit_11 :=
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <= retval)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 <= retval)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 <= retval)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval > 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_4)
  **  ((( &( "best" ) )) # Int  |-> retval)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((retval + score ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval + score )) ”
) \/
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <= retval)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 <= retval)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 <= retval)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval > 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_4)
  **  ((( &( "best" ) )) # Int  |-> retval)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((retval + score ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval + score )) ”
).

Definition turtle_cell_safety_wit_11_split_goal_1 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <= retval)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 <= retval)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 <= retval)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval > 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_4)
  **  ((( &( "best" ) )) # Int  |-> retval)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((retval + score ) <= INT_MAX) ”
.

Definition turtle_cell_safety_wit_11_split_goal_2 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <= retval)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 <= retval)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 <= retval)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval > 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_4)
  **  ((( &( "best" ) )) # Int  |-> retval)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((INT_MIN) <= (retval + score )) ”
.

Definition turtle_cell_safety_wit_12 :=
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <= retval_2)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 <= retval_2)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 > 0)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval <= 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_4)
  **  ((( &( "best" ) )) # Int  |-> retval_2)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((retval_2 + score ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval_2 + score )) ”
) \/
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <= retval_2)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 <= retval_2)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 > 0)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval <= 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_4)
  **  ((( &( "best" ) )) # Int  |-> retval_2)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((retval_2 + score ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval_2 + score )) ”
).

Definition turtle_cell_safety_wit_12_split_goal_1 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <= retval_2)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 <= retval_2)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 > 0)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval <= 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_4)
  **  ((( &( "best" ) )) # Int  |-> retval_2)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((retval_2 + score ) <= INT_MAX) ”
.

Definition turtle_cell_safety_wit_12_split_goal_2 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <= retval_2)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 <= retval_2)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 > 0)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval <= 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_4)
  **  ((( &( "best" ) )) # Int  |-> retval_2)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((INT_MIN) <= (retval_2 + score )) ”
.

Definition turtle_cell_safety_wit_13 :=
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <= retval_2)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 <= retval_2)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 > retval)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval > 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_4)
  **  ((( &( "best" ) )) # Int  |-> retval_2)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((retval_2 + score ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval_2 + score )) ”
) \/
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <= retval_2)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 <= retval_2)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 > retval)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval > 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_4)
  **  ((( &( "best" ) )) # Int  |-> retval_2)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((retval_2 + score ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval_2 + score )) ”
).

Definition turtle_cell_safety_wit_13_split_goal_1 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <= retval_2)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 <= retval_2)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 > retval)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval > 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_4)
  **  ((( &( "best" ) )) # Int  |-> retval_2)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((retval_2 + score ) <= INT_MAX) ”
.

Definition turtle_cell_safety_wit_13_split_goal_2 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <= retval_2)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 <= retval_2)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 > retval)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval > 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_4)
  **  ((( &( "best" ) )) # Int  |-> retval_2)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((INT_MIN) <= (retval_2 + score )) ”
.

Definition turtle_cell_safety_wit_14 :=
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <= retval_3)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 > 0)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 <= 0)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval <= 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_4)
  **  ((( &( "best" ) )) # Int  |-> retval_3)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((retval_3 + score ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval_3 + score )) ”
) \/
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <= retval_3)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 > 0)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 <= 0)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval <= 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_4)
  **  ((( &( "best" ) )) # Int  |-> retval_3)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((retval_3 + score ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval_3 + score )) ”
).

Definition turtle_cell_safety_wit_14_split_goal_1 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <= retval_3)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 > 0)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 <= 0)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval <= 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_4)
  **  ((( &( "best" ) )) # Int  |-> retval_3)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((retval_3 + score ) <= INT_MAX) ”
.

Definition turtle_cell_safety_wit_14_split_goal_2 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <= retval_3)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 > 0)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 <= 0)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval <= 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_4)
  **  ((( &( "best" ) )) # Int  |-> retval_3)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((INT_MIN) <= (retval_3 + score )) ”
.

Definition turtle_cell_safety_wit_15 :=
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <= retval_3)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 > retval)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 <= retval)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval > 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_4)
  **  ((( &( "best" ) )) # Int  |-> retval_3)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((retval_3 + score ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval_3 + score )) ”
) \/
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <= retval_3)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 > retval)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 <= retval)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval > 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_4)
  **  ((( &( "best" ) )) # Int  |-> retval_3)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((retval_3 + score ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval_3 + score )) ”
).

Definition turtle_cell_safety_wit_15_split_goal_1 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <= retval_3)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 > retval)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 <= retval)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval > 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_4)
  **  ((( &( "best" ) )) # Int  |-> retval_3)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((retval_3 + score ) <= INT_MAX) ”
.

Definition turtle_cell_safety_wit_15_split_goal_2 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <= retval_3)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 > retval)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 <= retval)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval > 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_4)
  **  ((( &( "best" ) )) # Int  |-> retval_3)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((INT_MIN) <= (retval_3 + score )) ”
.

Definition turtle_cell_safety_wit_16 :=
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <= retval_3)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 > retval_2)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 > 0)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval <= 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_4)
  **  ((( &( "best" ) )) # Int  |-> retval_3)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((retval_3 + score ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval_3 + score )) ”
) \/
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <= retval_3)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 > retval_2)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 > 0)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval <= 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_4)
  **  ((( &( "best" ) )) # Int  |-> retval_3)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((retval_3 + score ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval_3 + score )) ”
).

Definition turtle_cell_safety_wit_16_split_goal_1 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <= retval_3)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 > retval_2)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 > 0)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval <= 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_4)
  **  ((( &( "best" ) )) # Int  |-> retval_3)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((retval_3 + score ) <= INT_MAX) ”
.

Definition turtle_cell_safety_wit_16_split_goal_2 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <= retval_3)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 > retval_2)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 > 0)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval <= 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_4)
  **  ((( &( "best" ) )) # Int  |-> retval_3)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((INT_MIN) <= (retval_3 + score )) ”
.

Definition turtle_cell_safety_wit_17 :=
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <= retval_3)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 > retval_2)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 > retval)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval > 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_4)
  **  ((( &( "best" ) )) # Int  |-> retval_3)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((retval_3 + score ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval_3 + score )) ”
) \/
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <= retval_3)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 > retval_2)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 > retval)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval > 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_4)
  **  ((( &( "best" ) )) # Int  |-> retval_3)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((retval_3 + score ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval_3 + score )) ”
).

Definition turtle_cell_safety_wit_17_split_goal_1 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <= retval_3)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 > retval_2)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 > retval)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval > 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_4)
  **  ((( &( "best" ) )) # Int  |-> retval_3)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((retval_3 + score ) <= INT_MAX) ”
.

Definition turtle_cell_safety_wit_17_split_goal_2 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <= retval_3)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 > retval_2)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 > retval)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval > 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_4)
  **  ((( &( "best" ) )) # Int  |-> retval_3)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((INT_MIN) <= (retval_3 + score )) ”
.

Definition turtle_cell_safety_wit_18 :=
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 > 0)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 <= 0)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 <= 0)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval <= 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_4)
  **  ((( &( "best" ) )) # Int  |-> retval_4)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((retval_4 + score ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval_4 + score )) ”
) \/
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 > 0)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 <= 0)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 <= 0)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval <= 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_4)
  **  ((( &( "best" ) )) # Int  |-> retval_4)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((retval_4 + score ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval_4 + score )) ”
).

Definition turtle_cell_safety_wit_18_split_goal_1 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 > 0)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 <= 0)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 <= 0)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval <= 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_4)
  **  ((( &( "best" ) )) # Int  |-> retval_4)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((retval_4 + score ) <= INT_MAX) ”
.

Definition turtle_cell_safety_wit_18_split_goal_2 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 > 0)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 <= 0)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 <= 0)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval <= 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_4)
  **  ((( &( "best" ) )) # Int  |-> retval_4)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((INT_MIN) <= (retval_4 + score )) ”
.

Definition turtle_cell_safety_wit_19 :=
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 > retval)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 <= retval)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 <= retval)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval > 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_4)
  **  ((( &( "best" ) )) # Int  |-> retval_4)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((retval_4 + score ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval_4 + score )) ”
) \/
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 > retval)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 <= retval)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 <= retval)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval > 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_4)
  **  ((( &( "best" ) )) # Int  |-> retval_4)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((retval_4 + score ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval_4 + score )) ”
).

Definition turtle_cell_safety_wit_19_split_goal_1 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 > retval)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 <= retval)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 <= retval)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval > 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_4)
  **  ((( &( "best" ) )) # Int  |-> retval_4)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((retval_4 + score ) <= INT_MAX) ”
.

Definition turtle_cell_safety_wit_19_split_goal_2 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 > retval)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 <= retval)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 <= retval)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval > 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_4)
  **  ((( &( "best" ) )) # Int  |-> retval_4)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((INT_MIN) <= (retval_4 + score )) ”
.

Definition turtle_cell_safety_wit_20 :=
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 > retval_2)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 <= retval_2)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 > 0)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval <= 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_4)
  **  ((( &( "best" ) )) # Int  |-> retval_4)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((retval_4 + score ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval_4 + score )) ”
) \/
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 > retval_2)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 <= retval_2)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 > 0)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval <= 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_4)
  **  ((( &( "best" ) )) # Int  |-> retval_4)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((retval_4 + score ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval_4 + score )) ”
).

Definition turtle_cell_safety_wit_20_split_goal_1 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 > retval_2)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 <= retval_2)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 > 0)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval <= 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_4)
  **  ((( &( "best" ) )) # Int  |-> retval_4)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((retval_4 + score ) <= INT_MAX) ”
.

Definition turtle_cell_safety_wit_20_split_goal_2 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 > retval_2)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 <= retval_2)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 > 0)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval <= 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_4)
  **  ((( &( "best" ) )) # Int  |-> retval_4)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((INT_MIN) <= (retval_4 + score )) ”
.

Definition turtle_cell_safety_wit_21 :=
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 > retval_2)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 <= retval_2)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 > retval)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval > 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_4)
  **  ((( &( "best" ) )) # Int  |-> retval_4)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((retval_4 + score ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval_4 + score )) ”
) \/
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 > retval_2)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 <= retval_2)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 > retval)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval > 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_4)
  **  ((( &( "best" ) )) # Int  |-> retval_4)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((retval_4 + score ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval_4 + score )) ”
).

Definition turtle_cell_safety_wit_21_split_goal_1 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 > retval_2)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 <= retval_2)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 > retval)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval > 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_4)
  **  ((( &( "best" ) )) # Int  |-> retval_4)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((retval_4 + score ) <= INT_MAX) ”
.

Definition turtle_cell_safety_wit_21_split_goal_2 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 > retval_2)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 <= retval_2)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 > retval)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval > 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_4)
  **  ((( &( "best" ) )) # Int  |-> retval_4)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((INT_MIN) <= (retval_4 + score )) ”
.

Definition turtle_cell_safety_wit_22 :=
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 > retval_3)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 > 0)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 <= 0)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval <= 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_4)
  **  ((( &( "best" ) )) # Int  |-> retval_4)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((retval_4 + score ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval_4 + score )) ”
) \/
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 > retval_3)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 > 0)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 <= 0)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval <= 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_4)
  **  ((( &( "best" ) )) # Int  |-> retval_4)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((retval_4 + score ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval_4 + score )) ”
).

Definition turtle_cell_safety_wit_22_split_goal_1 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 > retval_3)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 > 0)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 <= 0)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval <= 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_4)
  **  ((( &( "best" ) )) # Int  |-> retval_4)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((retval_4 + score ) <= INT_MAX) ”
.

Definition turtle_cell_safety_wit_22_split_goal_2 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 > retval_3)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 > 0)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 <= 0)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval <= 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_4)
  **  ((( &( "best" ) )) # Int  |-> retval_4)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((INT_MIN) <= (retval_4 + score )) ”
.

Definition turtle_cell_safety_wit_23 :=
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 > retval_3)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 > retval)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 <= retval)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval > 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_4)
  **  ((( &( "best" ) )) # Int  |-> retval_4)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((retval_4 + score ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval_4 + score )) ”
) \/
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 > retval_3)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 > retval)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 <= retval)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval > 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_4)
  **  ((( &( "best" ) )) # Int  |-> retval_4)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((retval_4 + score ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval_4 + score )) ”
).

Definition turtle_cell_safety_wit_23_split_goal_1 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 > retval_3)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 > retval)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 <= retval)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval > 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_4)
  **  ((( &( "best" ) )) # Int  |-> retval_4)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((retval_4 + score ) <= INT_MAX) ”
.

Definition turtle_cell_safety_wit_23_split_goal_2 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 > retval_3)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 > retval)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 <= retval)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval > 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_4)
  **  ((( &( "best" ) )) # Int  |-> retval_4)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((INT_MIN) <= (retval_4 + score )) ”
.

Definition turtle_cell_safety_wit_24 :=
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 > retval_3)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 > retval_2)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 > 0)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval <= 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_4)
  **  ((( &( "best" ) )) # Int  |-> retval_4)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((retval_4 + score ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval_4 + score )) ”
) \/
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 > retval_3)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 > retval_2)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 > 0)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval <= 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_4)
  **  ((( &( "best" ) )) # Int  |-> retval_4)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((retval_4 + score ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval_4 + score )) ”
).

Definition turtle_cell_safety_wit_24_split_goal_1 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 > retval_3)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 > retval_2)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 > 0)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval <= 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_4)
  **  ((( &( "best" ) )) # Int  |-> retval_4)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((retval_4 + score ) <= INT_MAX) ”
.

Definition turtle_cell_safety_wit_24_split_goal_2 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 > retval_3)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 > retval_2)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 > 0)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval <= 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_4)
  **  ((( &( "best" ) )) # Int  |-> retval_4)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((INT_MIN) <= (retval_4 + score )) ”
.

Definition turtle_cell_safety_wit_25 :=
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 > retval_3)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 > retval_2)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 > retval)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval > 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_4)
  **  ((( &( "best" ) )) # Int  |-> retval_4)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((retval_4 + score ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval_4 + score )) ”
) \/
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 > retval_3)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 > retval_2)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 > retval)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval > 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_4)
  **  ((( &( "best" ) )) # Int  |-> retval_4)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((retval_4 + score ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval_4 + score )) ”
).

Definition turtle_cell_safety_wit_25_split_goal_1 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 > retval_3)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 > retval_2)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 > retval)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval > 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_4)
  **  ((( &( "best" ) )) # Int  |-> retval_4)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((retval_4 + score ) <= INT_MAX) ”
.

Definition turtle_cell_safety_wit_25_split_goal_2 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 > retval_3)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 > retval_2)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 > retval)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval > 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_4)
  **  ((( &( "best" ) )) # Int  |-> retval_4)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((INT_MIN) <= (retval_4 + score )) ”
.

Definition turtle_cell_return_wit_1 :=
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 > retval_3)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 > retval_2)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 > retval)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval > 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
|--
  EX (best: Z) ,
  “ (TurtlePredecessorMaximum values stride1 stride2 stride3 a b c d 4 best ) ”
  &&  “ ((retval_4 + score ) = (best + score )) ”
  &&  “ (0 <= (retval_4 + score )) ”
  &&  “ ((retval_4 + score ) <= (100 * ((((a + b ) + c ) + d ) + 1 ) )) ”
  &&  (IntArray.full table total values )
) \/
(
forall (values: (@list Z)) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 > retval_3)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 > retval_2)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 > retval)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval > 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  TT && emp 
|--
  “ ((retval_4 + score ) <= (100 * ((((a + b ) + c ) + d ) + 1 ) )) ”
  &&  “ (TurtlePredecessorMaximum values stride1 stride2 stride3 a b c d 4 retval_4 ) ”
  &&  emp
).

Definition turtle_cell_return_wit_1_split_goal_1 :=
forall (values: (@list Z)) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 > retval_3)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 > retval_2)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 > retval)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval > 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  ((retval_4 + score ) <= (100 * ((((a + b ) + c ) + d ) + 1 ) ))
.

Definition turtle_cell_return_wit_1_split_goal_2 :=
forall (values: (@list Z)) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 > retval_3)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 > retval_2)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 > retval)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval > 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (TurtlePredecessorMaximum values stride1 stride2 stride3 a b c d 4 retval_4 )
.

Definition turtle_cell_return_wit_2 :=
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 > retval_3)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 > retval_2)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 > 0)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval <= 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
|--
  EX (best: Z) ,
  “ (TurtlePredecessorMaximum values stride1 stride2 stride3 a b c d 4 best ) ”
  &&  “ ((retval_4 + score ) = (best + score )) ”
  &&  “ (0 <= (retval_4 + score )) ”
  &&  “ ((retval_4 + score ) <= (100 * ((((a + b ) + c ) + d ) + 1 ) )) ”
  &&  (IntArray.full table total values )
) \/
(
forall (values: (@list Z)) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 > retval_3)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 > retval_2)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 > 0)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval <= 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  TT && emp 
|--
  “ ((retval_4 + score ) <= (100 * ((((a + b ) + c ) + d ) + 1 ) )) ”
  &&  “ (TurtlePredecessorMaximum values stride1 stride2 stride3 a b c d 4 retval_4 ) ”
  &&  emp
).

Definition turtle_cell_return_wit_2_split_goal_1 :=
forall (values: (@list Z)) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 > retval_3)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 > retval_2)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 > 0)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval <= 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  ((retval_4 + score ) <= (100 * ((((a + b ) + c ) + d ) + 1 ) ))
.

Definition turtle_cell_return_wit_2_split_goal_2 :=
forall (values: (@list Z)) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 > retval_3)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 > retval_2)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 > 0)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval <= 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (TurtlePredecessorMaximum values stride1 stride2 stride3 a b c d 4 retval_4 )
.

Definition turtle_cell_return_wit_3 :=
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 > retval_3)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 > retval)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 <= retval)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval > 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
|--
  EX (best: Z) ,
  “ (TurtlePredecessorMaximum values stride1 stride2 stride3 a b c d 4 best ) ”
  &&  “ ((retval_4 + score ) = (best + score )) ”
  &&  “ (0 <= (retval_4 + score )) ”
  &&  “ ((retval_4 + score ) <= (100 * ((((a + b ) + c ) + d ) + 1 ) )) ”
  &&  (IntArray.full table total values )
) \/
(
forall (values: (@list Z)) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 > retval_3)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 > retval)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 <= retval)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval > 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  TT && emp 
|--
  “ ((retval_4 + score ) <= (100 * ((((a + b ) + c ) + d ) + 1 ) )) ”
  &&  “ (TurtlePredecessorMaximum values stride1 stride2 stride3 a b c d 4 retval_4 ) ”
  &&  emp
).

Definition turtle_cell_return_wit_3_split_goal_1 :=
forall (values: (@list Z)) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 > retval_3)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 > retval)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 <= retval)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval > 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  ((retval_4 + score ) <= (100 * ((((a + b ) + c ) + d ) + 1 ) ))
.

Definition turtle_cell_return_wit_3_split_goal_2 :=
forall (values: (@list Z)) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 > retval_3)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 > retval)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 <= retval)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval > 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (TurtlePredecessorMaximum values stride1 stride2 stride3 a b c d 4 retval_4 )
.

Definition turtle_cell_return_wit_4 :=
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 > retval_3)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 > 0)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 <= 0)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval <= 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
|--
  EX (best: Z) ,
  “ (TurtlePredecessorMaximum values stride1 stride2 stride3 a b c d 4 best ) ”
  &&  “ ((retval_4 + score ) = (best + score )) ”
  &&  “ (0 <= (retval_4 + score )) ”
  &&  “ ((retval_4 + score ) <= (100 * ((((a + b ) + c ) + d ) + 1 ) )) ”
  &&  (IntArray.full table total values )
) \/
(
forall (values: (@list Z)) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 > retval_3)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 > 0)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 <= 0)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval <= 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  TT && emp 
|--
  “ ((retval_4 + score ) <= (100 * ((((a + b ) + c ) + d ) + 1 ) )) ”
  &&  “ (TurtlePredecessorMaximum values stride1 stride2 stride3 a b c d 4 retval_4 ) ”
  &&  emp
).

Definition turtle_cell_return_wit_4_split_goal_1 :=
forall (values: (@list Z)) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 > retval_3)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 > 0)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 <= 0)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval <= 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  ((retval_4 + score ) <= (100 * ((((a + b ) + c ) + d ) + 1 ) ))
.

Definition turtle_cell_return_wit_4_split_goal_2 :=
forall (values: (@list Z)) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 > retval_3)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 > 0)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 <= 0)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval <= 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (TurtlePredecessorMaximum values stride1 stride2 stride3 a b c d 4 retval_4 )
.

Definition turtle_cell_return_wit_5 :=
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 > retval_2)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 <= retval_2)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 > retval)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval > 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
|--
  EX (best: Z) ,
  “ (TurtlePredecessorMaximum values stride1 stride2 stride3 a b c d 4 best ) ”
  &&  “ ((retval_4 + score ) = (best + score )) ”
  &&  “ (0 <= (retval_4 + score )) ”
  &&  “ ((retval_4 + score ) <= (100 * ((((a + b ) + c ) + d ) + 1 ) )) ”
  &&  (IntArray.full table total values )
) \/
(
forall (values: (@list Z)) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 > retval_2)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 <= retval_2)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 > retval)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval > 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  TT && emp 
|--
  “ ((retval_4 + score ) <= (100 * ((((a + b ) + c ) + d ) + 1 ) )) ”
  &&  “ (TurtlePredecessorMaximum values stride1 stride2 stride3 a b c d 4 retval_4 ) ”
  &&  emp
).

Definition turtle_cell_return_wit_5_split_goal_1 :=
forall (values: (@list Z)) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 > retval_2)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 <= retval_2)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 > retval)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval > 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  ((retval_4 + score ) <= (100 * ((((a + b ) + c ) + d ) + 1 ) ))
.

Definition turtle_cell_return_wit_5_split_goal_2 :=
forall (values: (@list Z)) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 > retval_2)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 <= retval_2)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 > retval)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval > 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (TurtlePredecessorMaximum values stride1 stride2 stride3 a b c d 4 retval_4 )
.

Definition turtle_cell_return_wit_6 :=
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 > retval_2)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 <= retval_2)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 > 0)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval <= 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
|--
  EX (best: Z) ,
  “ (TurtlePredecessorMaximum values stride1 stride2 stride3 a b c d 4 best ) ”
  &&  “ ((retval_4 + score ) = (best + score )) ”
  &&  “ (0 <= (retval_4 + score )) ”
  &&  “ ((retval_4 + score ) <= (100 * ((((a + b ) + c ) + d ) + 1 ) )) ”
  &&  (IntArray.full table total values )
) \/
(
forall (values: (@list Z)) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 > retval_2)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 <= retval_2)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 > 0)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval <= 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  TT && emp 
|--
  “ ((retval_4 + score ) <= (100 * ((((a + b ) + c ) + d ) + 1 ) )) ”
  &&  “ (TurtlePredecessorMaximum values stride1 stride2 stride3 a b c d 4 retval_4 ) ”
  &&  emp
).

Definition turtle_cell_return_wit_6_split_goal_1 :=
forall (values: (@list Z)) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 > retval_2)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 <= retval_2)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 > 0)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval <= 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  ((retval_4 + score ) <= (100 * ((((a + b ) + c ) + d ) + 1 ) ))
.

Definition turtle_cell_return_wit_6_split_goal_2 :=
forall (values: (@list Z)) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 > retval_2)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 <= retval_2)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 > 0)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval <= 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (TurtlePredecessorMaximum values stride1 stride2 stride3 a b c d 4 retval_4 )
.

Definition turtle_cell_return_wit_7 :=
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 > retval)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 <= retval)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 <= retval)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval > 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
|--
  EX (best: Z) ,
  “ (TurtlePredecessorMaximum values stride1 stride2 stride3 a b c d 4 best ) ”
  &&  “ ((retval_4 + score ) = (best + score )) ”
  &&  “ (0 <= (retval_4 + score )) ”
  &&  “ ((retval_4 + score ) <= (100 * ((((a + b ) + c ) + d ) + 1 ) )) ”
  &&  (IntArray.full table total values )
) \/
(
forall (values: (@list Z)) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 > retval)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 <= retval)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 <= retval)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval > 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  TT && emp 
|--
  “ ((retval_4 + score ) <= (100 * ((((a + b ) + c ) + d ) + 1 ) )) ”
  &&  “ (TurtlePredecessorMaximum values stride1 stride2 stride3 a b c d 4 retval_4 ) ”
  &&  emp
).

Definition turtle_cell_return_wit_7_split_goal_1 :=
forall (values: (@list Z)) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 > retval)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 <= retval)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 <= retval)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval > 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  ((retval_4 + score ) <= (100 * ((((a + b ) + c ) + d ) + 1 ) ))
.

Definition turtle_cell_return_wit_7_split_goal_2 :=
forall (values: (@list Z)) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 > retval)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 <= retval)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 <= retval)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval > 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (TurtlePredecessorMaximum values stride1 stride2 stride3 a b c d 4 retval_4 )
.

Definition turtle_cell_return_wit_8 :=
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 > 0)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 <= 0)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 <= 0)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval <= 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
|--
  EX (best: Z) ,
  “ (TurtlePredecessorMaximum values stride1 stride2 stride3 a b c d 4 best ) ”
  &&  “ ((retval_4 + score ) = (best + score )) ”
  &&  “ (0 <= (retval_4 + score )) ”
  &&  “ ((retval_4 + score ) <= (100 * ((((a + b ) + c ) + d ) + 1 ) )) ”
  &&  (IntArray.full table total values )
) \/
(
forall (values: (@list Z)) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 > 0)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 <= 0)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 <= 0)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval <= 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  TT && emp 
|--
  “ ((retval_4 + score ) <= (100 * ((((a + b ) + c ) + d ) + 1 ) )) ”
  &&  “ (TurtlePredecessorMaximum values stride1 stride2 stride3 a b c d 4 retval_4 ) ”
  &&  emp
).

Definition turtle_cell_return_wit_8_split_goal_1 :=
forall (values: (@list Z)) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 > 0)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 <= 0)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 <= 0)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval <= 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  ((retval_4 + score ) <= (100 * ((((a + b ) + c ) + d ) + 1 ) ))
.

Definition turtle_cell_return_wit_8_split_goal_2 :=
forall (values: (@list Z)) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 > 0)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 <= 0)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 <= 0)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval <= 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (TurtlePredecessorMaximum values stride1 stride2 stride3 a b c d 4 retval_4 )
.

Definition turtle_cell_return_wit_9 :=
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <= retval_3)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 > retval_2)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 > retval)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval > 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
|--
  EX (best: Z) ,
  “ (TurtlePredecessorMaximum values stride1 stride2 stride3 a b c d 4 best ) ”
  &&  “ ((retval_3 + score ) = (best + score )) ”
  &&  “ (0 <= (retval_3 + score )) ”
  &&  “ ((retval_3 + score ) <= (100 * ((((a + b ) + c ) + d ) + 1 ) )) ”
  &&  (IntArray.full table total values )
) \/
(
forall (values: (@list Z)) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <= retval_3)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 > retval_2)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 > retval)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval > 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  TT && emp 
|--
  “ ((retval_3 + score ) <= (100 * ((((a + b ) + c ) + d ) + 1 ) )) ”
  &&  “ (TurtlePredecessorMaximum values stride1 stride2 stride3 a b c d 4 retval_3 ) ”
  &&  emp
).

Definition turtle_cell_return_wit_9_split_goal_1 :=
forall (values: (@list Z)) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <= retval_3)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 > retval_2)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 > retval)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval > 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  ((retval_3 + score ) <= (100 * ((((a + b ) + c ) + d ) + 1 ) ))
.

Definition turtle_cell_return_wit_9_split_goal_2 :=
forall (values: (@list Z)) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <= retval_3)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 > retval_2)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 > retval)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval > 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (TurtlePredecessorMaximum values stride1 stride2 stride3 a b c d 4 retval_3 )
.

Definition turtle_cell_return_wit_10 :=
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <= retval_3)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 > retval_2)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 > 0)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval <= 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
|--
  EX (best: Z) ,
  “ (TurtlePredecessorMaximum values stride1 stride2 stride3 a b c d 4 best ) ”
  &&  “ ((retval_3 + score ) = (best + score )) ”
  &&  “ (0 <= (retval_3 + score )) ”
  &&  “ ((retval_3 + score ) <= (100 * ((((a + b ) + c ) + d ) + 1 ) )) ”
  &&  (IntArray.full table total values )
) \/
(
forall (values: (@list Z)) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <= retval_3)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 > retval_2)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 > 0)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval <= 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  TT && emp 
|--
  “ ((retval_3 + score ) <= (100 * ((((a + b ) + c ) + d ) + 1 ) )) ”
  &&  “ (TurtlePredecessorMaximum values stride1 stride2 stride3 a b c d 4 retval_3 ) ”
  &&  emp
).

Definition turtle_cell_return_wit_10_split_goal_1 :=
forall (values: (@list Z)) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <= retval_3)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 > retval_2)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 > 0)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval <= 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  ((retval_3 + score ) <= (100 * ((((a + b ) + c ) + d ) + 1 ) ))
.

Definition turtle_cell_return_wit_10_split_goal_2 :=
forall (values: (@list Z)) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <= retval_3)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 > retval_2)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 > 0)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval <= 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (TurtlePredecessorMaximum values stride1 stride2 stride3 a b c d 4 retval_3 )
.

Definition turtle_cell_return_wit_11 :=
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <= retval_3)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 > retval)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 <= retval)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval > 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
|--
  EX (best: Z) ,
  “ (TurtlePredecessorMaximum values stride1 stride2 stride3 a b c d 4 best ) ”
  &&  “ ((retval_3 + score ) = (best + score )) ”
  &&  “ (0 <= (retval_3 + score )) ”
  &&  “ ((retval_3 + score ) <= (100 * ((((a + b ) + c ) + d ) + 1 ) )) ”
  &&  (IntArray.full table total values )
) \/
(
forall (values: (@list Z)) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <= retval_3)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 > retval)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 <= retval)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval > 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  TT && emp 
|--
  “ ((retval_3 + score ) <= (100 * ((((a + b ) + c ) + d ) + 1 ) )) ”
  &&  “ (TurtlePredecessorMaximum values stride1 stride2 stride3 a b c d 4 retval_3 ) ”
  &&  emp
).

Definition turtle_cell_return_wit_11_split_goal_1 :=
forall (values: (@list Z)) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <= retval_3)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 > retval)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 <= retval)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval > 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  ((retval_3 + score ) <= (100 * ((((a + b ) + c ) + d ) + 1 ) ))
.

Definition turtle_cell_return_wit_11_split_goal_2 :=
forall (values: (@list Z)) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <= retval_3)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 > retval)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 <= retval)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval > 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (TurtlePredecessorMaximum values stride1 stride2 stride3 a b c d 4 retval_3 )
.

Definition turtle_cell_return_wit_12 :=
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <= retval_3)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 > 0)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 <= 0)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval <= 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
|--
  EX (best: Z) ,
  “ (TurtlePredecessorMaximum values stride1 stride2 stride3 a b c d 4 best ) ”
  &&  “ ((retval_3 + score ) = (best + score )) ”
  &&  “ (0 <= (retval_3 + score )) ”
  &&  “ ((retval_3 + score ) <= (100 * ((((a + b ) + c ) + d ) + 1 ) )) ”
  &&  (IntArray.full table total values )
) \/
(
forall (values: (@list Z)) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <= retval_3)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 > 0)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 <= 0)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval <= 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  TT && emp 
|--
  “ ((retval_3 + score ) <= (100 * ((((a + b ) + c ) + d ) + 1 ) )) ”
  &&  “ (TurtlePredecessorMaximum values stride1 stride2 stride3 a b c d 4 retval_3 ) ”
  &&  emp
).

Definition turtle_cell_return_wit_12_split_goal_1 :=
forall (values: (@list Z)) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <= retval_3)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 > 0)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 <= 0)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval <= 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  ((retval_3 + score ) <= (100 * ((((a + b ) + c ) + d ) + 1 ) ))
.

Definition turtle_cell_return_wit_12_split_goal_2 :=
forall (values: (@list Z)) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <= retval_3)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 > 0)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 <= 0)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval <= 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (TurtlePredecessorMaximum values stride1 stride2 stride3 a b c d 4 retval_3 )
.

Definition turtle_cell_return_wit_13 :=
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <= retval_2)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 <= retval_2)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 > retval)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval > 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
|--
  EX (best: Z) ,
  “ (TurtlePredecessorMaximum values stride1 stride2 stride3 a b c d 4 best ) ”
  &&  “ ((retval_2 + score ) = (best + score )) ”
  &&  “ (0 <= (retval_2 + score )) ”
  &&  “ ((retval_2 + score ) <= (100 * ((((a + b ) + c ) + d ) + 1 ) )) ”
  &&  (IntArray.full table total values )
) \/
(
forall (values: (@list Z)) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <= retval_2)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 <= retval_2)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 > retval)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval > 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  TT && emp 
|--
  “ ((retval_2 + score ) <= (100 * ((((a + b ) + c ) + d ) + 1 ) )) ”
  &&  “ (TurtlePredecessorMaximum values stride1 stride2 stride3 a b c d 4 retval_2 ) ”
  &&  emp
).

Definition turtle_cell_return_wit_13_split_goal_1 :=
forall (values: (@list Z)) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <= retval_2)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 <= retval_2)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 > retval)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval > 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  ((retval_2 + score ) <= (100 * ((((a + b ) + c ) + d ) + 1 ) ))
.

Definition turtle_cell_return_wit_13_split_goal_2 :=
forall (values: (@list Z)) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <= retval_2)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 <= retval_2)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 > retval)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval > 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (TurtlePredecessorMaximum values stride1 stride2 stride3 a b c d 4 retval_2 )
.

Definition turtle_cell_return_wit_14 :=
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <= retval_2)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 <= retval_2)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 > 0)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval <= 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
|--
  EX (best: Z) ,
  “ (TurtlePredecessorMaximum values stride1 stride2 stride3 a b c d 4 best ) ”
  &&  “ ((retval_2 + score ) = (best + score )) ”
  &&  “ (0 <= (retval_2 + score )) ”
  &&  “ ((retval_2 + score ) <= (100 * ((((a + b ) + c ) + d ) + 1 ) )) ”
  &&  (IntArray.full table total values )
) \/
(
forall (values: (@list Z)) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <= retval_2)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 <= retval_2)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 > 0)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval <= 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  TT && emp 
|--
  “ ((retval_2 + score ) <= (100 * ((((a + b ) + c ) + d ) + 1 ) )) ”
  &&  “ (TurtlePredecessorMaximum values stride1 stride2 stride3 a b c d 4 retval_2 ) ”
  &&  emp
).

Definition turtle_cell_return_wit_14_split_goal_1 :=
forall (values: (@list Z)) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <= retval_2)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 <= retval_2)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 > 0)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval <= 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  ((retval_2 + score ) <= (100 * ((((a + b ) + c ) + d ) + 1 ) ))
.

Definition turtle_cell_return_wit_14_split_goal_2 :=
forall (values: (@list Z)) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <= retval_2)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 <= retval_2)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 > 0)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval <= 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (TurtlePredecessorMaximum values stride1 stride2 stride3 a b c d 4 retval_2 )
.

Definition turtle_cell_return_wit_15 :=
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <= retval)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 <= retval)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 <= retval)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval > 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
|--
  EX (best: Z) ,
  “ (TurtlePredecessorMaximum values stride1 stride2 stride3 a b c d 4 best ) ”
  &&  “ ((retval + score ) = (best + score )) ”
  &&  “ (0 <= (retval + score )) ”
  &&  “ ((retval + score ) <= (100 * ((((a + b ) + c ) + d ) + 1 ) )) ”
  &&  (IntArray.full table total values )
) \/
(
forall (values: (@list Z)) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <= retval)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 <= retval)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 <= retval)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval > 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  TT && emp 
|--
  “ ((retval + score ) <= (100 * ((((a + b ) + c ) + d ) + 1 ) )) ”
  &&  “ (TurtlePredecessorMaximum values stride1 stride2 stride3 a b c d 4 retval ) ”
  &&  emp
).

Definition turtle_cell_return_wit_15_split_goal_1 :=
forall (values: (@list Z)) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <= retval)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 <= retval)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 <= retval)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval > 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  ((retval + score ) <= (100 * ((((a + b ) + c ) + d ) + 1 ) ))
.

Definition turtle_cell_return_wit_15_split_goal_2 :=
forall (values: (@list Z)) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <= retval)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 <= retval)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 <= retval)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval > 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (TurtlePredecessorMaximum values stride1 stride2 stride3 a b c d 4 retval )
.

Definition turtle_cell_return_wit_16 :=
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <= 0)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 <= 0)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 <= 0)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval <= 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
|--
  EX (best: Z) ,
  “ (TurtlePredecessorMaximum values stride1 stride2 stride3 a b c d 4 best ) ”
  &&  “ ((0 + score ) = (best + score )) ”
  &&  “ (0 <= (0 + score )) ”
  &&  “ ((0 + score ) <= (100 * ((((a + b ) + c ) + d ) + 1 ) )) ”
  &&  (IntArray.full table total values )
) \/
(
forall (values: (@list Z)) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <= 0)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 <= 0)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 <= 0)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval <= 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  TT && emp 
|--
  “ ((0 + score ) <= (100 * ((((a + b ) + c ) + d ) + 1 ) )) ”
  &&  “ (TurtlePredecessorMaximum values stride1 stride2 stride3 a b c d 4 0 ) ”
  &&  emp
).

Definition turtle_cell_return_wit_16_split_goal_1 :=
forall (values: (@list Z)) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <= 0)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 <= 0)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 <= 0)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval <= 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  ((0 + score ) <= (100 * ((((a + b ) + c ) + d ) + 1 ) ))
.

Definition turtle_cell_return_wit_16_split_goal_2 :=
forall (values: (@list Z)) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <= 0)) (PreH2 : ((0 < d) -> (retval_4 = ((@Znth Z) ((index - 1 )) (values) (0))))) (PreH3 : ((d = 0) -> (retval_4 = 0))) (PreH4 : (retval_3 <= 0)) (PreH5 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH6 : ((c = 0) -> (retval_3 = 0))) (PreH7 : (retval_2 <= 0)) (PreH8 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH9 : ((b = 0) -> (retval_2 = 0))) (PreH10 : (retval <= 0)) (PreH11 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH12 : ((a = 0) -> (retval = 0))) (PreH13 : (1 <= total)) (PreH14 : (total <= 2825761)) (PreH15 : (0 <= index)) (PreH16 : (index < total)) (PreH17 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH18 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH19 : (0 <= score)) (PreH20 : (score <= 100)) (PreH21 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (TurtlePredecessorMaximum values stride1 stride2 stride3 a b c d 4 0 )
.

Definition turtle_cell_partial_solve_wit_1_pure :=
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z)  (PreH1 : (1 <= total)) (PreH2 : (total <= 2825761)) (PreH3 : (0 <= index)) (PreH4 : (index < total)) (PreH5 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH6 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH7 : (0 <= score)) (PreH8 : (score <= 100)) (PreH9 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
  **  (IntArray.full table total values )
|--
  “ ((0 < a) -> ((0 <= (((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - stride1 )) /\ ((((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - stride1 ) < ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d )))) ”
  &&  “ (a <= 40) ”
  &&  “ (0 <= a) ”
  &&  “ (stride1 <= 68921) ”
  &&  “ (1 <= stride1) ”
) \/
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (0 <= INT_MAX)) (PreH12 : (score >= INT_MIN)) (PreH13 : (d >= INT_MIN)) (PreH14 : (c >= INT_MIN)) (PreH15 : (b >= INT_MIN)) (PreH16 : (a >= INT_MIN)) (PreH17 : (stride3 >= INT_MIN)) (PreH18 : (stride2 >= INT_MIN)) (PreH19 : (stride1 >= INT_MIN)) (PreH20 : (index >= INT_MIN)) (PreH21 : (total >= INT_MIN)) (PreH22 : (0 >= INT_MIN)) (PreH23 : (1 <= total)) (PreH24 : (total <= 2825761)) (PreH25 : (0 <= index)) (PreH26 : (index < total)) (PreH27 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH28 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH29 : (0 <= score)) (PreH30 : (score <= 100)) (PreH31 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
  **  (IntArray.full table total values )
|--
  “ (1 <= stride1) ”
  &&  “ (stride1 <= 68921) ”
  &&  “ (0 <= a) ”
  &&  “ (a <= 40) ”
  &&  “ ((0 < a) -> ((0 <= (((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - stride1 )) /\ ((((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - stride1 ) < ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d )))) ”
).

Definition turtle_cell_partial_solve_wit_1_pure_split_goal_1 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (0 <= INT_MAX)) (PreH12 : (score >= INT_MIN)) (PreH13 : (d >= INT_MIN)) (PreH14 : (c >= INT_MIN)) (PreH15 : (b >= INT_MIN)) (PreH16 : (a >= INT_MIN)) (PreH17 : (stride3 >= INT_MIN)) (PreH18 : (stride2 >= INT_MIN)) (PreH19 : (stride1 >= INT_MIN)) (PreH20 : (index >= INT_MIN)) (PreH21 : (total >= INT_MIN)) (PreH22 : (0 >= INT_MIN)) (PreH23 : (1 <= total)) (PreH24 : (total <= 2825761)) (PreH25 : (0 <= index)) (PreH26 : (index < total)) (PreH27 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH28 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH29 : (0 <= score)) (PreH30 : (score <= 100)) (PreH31 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
  **  (IntArray.full table total values )
|--
  “ (1 <= stride1) ”
.

Definition turtle_cell_partial_solve_wit_1_pure_split_goal_2 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (0 <= INT_MAX)) (PreH12 : (score >= INT_MIN)) (PreH13 : (d >= INT_MIN)) (PreH14 : (c >= INT_MIN)) (PreH15 : (b >= INT_MIN)) (PreH16 : (a >= INT_MIN)) (PreH17 : (stride3 >= INT_MIN)) (PreH18 : (stride2 >= INT_MIN)) (PreH19 : (stride1 >= INT_MIN)) (PreH20 : (index >= INT_MIN)) (PreH21 : (total >= INT_MIN)) (PreH22 : (0 >= INT_MIN)) (PreH23 : (1 <= total)) (PreH24 : (total <= 2825761)) (PreH25 : (0 <= index)) (PreH26 : (index < total)) (PreH27 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH28 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH29 : (0 <= score)) (PreH30 : (score <= 100)) (PreH31 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
  **  (IntArray.full table total values )
|--
  “ (stride1 <= 68921) ”
.

Definition turtle_cell_partial_solve_wit_1_pure_split_goal_3 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (0 <= INT_MAX)) (PreH12 : (score >= INT_MIN)) (PreH13 : (d >= INT_MIN)) (PreH14 : (c >= INT_MIN)) (PreH15 : (b >= INT_MIN)) (PreH16 : (a >= INT_MIN)) (PreH17 : (stride3 >= INT_MIN)) (PreH18 : (stride2 >= INT_MIN)) (PreH19 : (stride1 >= INT_MIN)) (PreH20 : (index >= INT_MIN)) (PreH21 : (total >= INT_MIN)) (PreH22 : (0 >= INT_MIN)) (PreH23 : (1 <= total)) (PreH24 : (total <= 2825761)) (PreH25 : (0 <= index)) (PreH26 : (index < total)) (PreH27 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH28 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH29 : (0 <= score)) (PreH30 : (score <= 100)) (PreH31 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
  **  (IntArray.full table total values )
|--
  “ (0 <= a) ”
.

Definition turtle_cell_partial_solve_wit_1_pure_split_goal_4 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (0 <= INT_MAX)) (PreH12 : (score >= INT_MIN)) (PreH13 : (d >= INT_MIN)) (PreH14 : (c >= INT_MIN)) (PreH15 : (b >= INT_MIN)) (PreH16 : (a >= INT_MIN)) (PreH17 : (stride3 >= INT_MIN)) (PreH18 : (stride2 >= INT_MIN)) (PreH19 : (stride1 >= INT_MIN)) (PreH20 : (index >= INT_MIN)) (PreH21 : (total >= INT_MIN)) (PreH22 : (0 >= INT_MIN)) (PreH23 : (1 <= total)) (PreH24 : (total <= 2825761)) (PreH25 : (0 <= index)) (PreH26 : (index < total)) (PreH27 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH28 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH29 : (0 <= score)) (PreH30 : (score <= 100)) (PreH31 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
  **  (IntArray.full table total values )
|--
  “ (a <= 40) ”
.

Definition turtle_cell_partial_solve_wit_1_pure_split_goal_5 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (0 <= INT_MAX)) (PreH12 : (score >= INT_MIN)) (PreH13 : (d >= INT_MIN)) (PreH14 : (c >= INT_MIN)) (PreH15 : (b >= INT_MIN)) (PreH16 : (a >= INT_MIN)) (PreH17 : (stride3 >= INT_MIN)) (PreH18 : (stride2 >= INT_MIN)) (PreH19 : (stride1 >= INT_MIN)) (PreH20 : (index >= INT_MIN)) (PreH21 : (total >= INT_MIN)) (PreH22 : (0 >= INT_MIN)) (PreH23 : (1 <= total)) (PreH24 : (total <= 2825761)) (PreH25 : (0 <= index)) (PreH26 : (index < total)) (PreH27 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH28 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH29 : (0 <= score)) (PreH30 : (score <= 100)) (PreH31 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
  **  (IntArray.full table total values )
|--
  “ ((0 < a) -> ((0 <= (((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - stride1 )) /\ ((((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - stride1 ) < ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d )))) ”
.

Definition turtle_cell_partial_solve_wit_1_aux :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z)  (PreH1 : (1 <= total)) (PreH2 : (total <= 2825761)) (PreH3 : (0 <= index)) (PreH4 : (index < total)) (PreH5 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH6 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH7 : (0 <= score)) (PreH8 : (score <= 100)) (PreH9 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
|--
  “ (1 <= total) ”
  &&  “ (total <= 2825761) ”
  &&  “ (0 <= index) ”
  &&  “ (index < total) ”
  &&  “ (1 <= stride1) ”
  &&  “ (stride1 <= 68921) ”
  &&  “ (0 <= a) ”
  &&  “ (a <= 40) ”
  &&  “ ((0 < a) -> ((0 <= (index - stride1 )) /\ ((index - stride1 ) < index))) ”
  &&  “ (1 <= total) ”
  &&  “ (total <= 2825761) ”
  &&  “ (0 <= index) ”
  &&  “ (index < total) ”
  &&  “ (TurtleCellShape stride1 stride2 stride3 a b c d ) ”
  &&  “ (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d )) ”
  &&  “ (0 <= score) ”
  &&  “ (score <= 100) ”
  &&  “ (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d ) ”
  &&  (IntArray.full table total values )
.

Definition turtle_cell_partial_solve_wit_1 := turtle_cell_partial_solve_wit_1_pure -> turtle_cell_partial_solve_wit_1_aux.

Definition turtle_cell_partial_solve_wit_2_pure :=
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z)  (PreH1 : (retval > 0)) (PreH2 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH3 : ((a = 0) -> (retval = 0))) (PreH4 : (1 <= total)) (PreH5 : (total <= 2825761)) (PreH6 : (0 <= index)) (PreH7 : (index < total)) (PreH8 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH9 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH10 : (0 <= score)) (PreH11 : (score <= 100)) (PreH12 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval)
  **  ((( &( "best" ) )) # Int  |-> retval)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((0 < b) -> ((0 <= (((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - stride2 )) /\ ((((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - stride2 ) < ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d )))) ”
  &&  “ (b <= 40) ”
  &&  “ (0 <= b) ”
  &&  “ (stride2 <= 68921) ”
  &&  “ (1 <= stride2) ”
) \/
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (retval <= INT_MAX)) (PreH12 : (score >= INT_MIN)) (PreH13 : (d >= INT_MIN)) (PreH14 : (c >= INT_MIN)) (PreH15 : (b >= INT_MIN)) (PreH16 : (a >= INT_MIN)) (PreH17 : (stride3 >= INT_MIN)) (PreH18 : (stride2 >= INT_MIN)) (PreH19 : (stride1 >= INT_MIN)) (PreH20 : (index >= INT_MIN)) (PreH21 : (total >= INT_MIN)) (PreH22 : (retval >= INT_MIN)) (PreH23 : (retval > 0)) (PreH24 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH25 : ((a = 0) -> (retval = 0))) (PreH26 : (1 <= total)) (PreH27 : (total <= 2825761)) (PreH28 : (0 <= index)) (PreH29 : (index < total)) (PreH30 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH31 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH32 : (0 <= score)) (PreH33 : (score <= 100)) (PreH34 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval)
  **  ((( &( "best" ) )) # Int  |-> retval)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (1 <= stride2) ”
  &&  “ (stride2 <= 68921) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 40) ”
  &&  “ ((0 < b) -> ((0 <= (((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - stride2 )) /\ ((((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - stride2 ) < ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d )))) ”
).

Definition turtle_cell_partial_solve_wit_2_pure_split_goal_1 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (retval <= INT_MAX)) (PreH12 : (score >= INT_MIN)) (PreH13 : (d >= INT_MIN)) (PreH14 : (c >= INT_MIN)) (PreH15 : (b >= INT_MIN)) (PreH16 : (a >= INT_MIN)) (PreH17 : (stride3 >= INT_MIN)) (PreH18 : (stride2 >= INT_MIN)) (PreH19 : (stride1 >= INT_MIN)) (PreH20 : (index >= INT_MIN)) (PreH21 : (total >= INT_MIN)) (PreH22 : (retval >= INT_MIN)) (PreH23 : (retval > 0)) (PreH24 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH25 : ((a = 0) -> (retval = 0))) (PreH26 : (1 <= total)) (PreH27 : (total <= 2825761)) (PreH28 : (0 <= index)) (PreH29 : (index < total)) (PreH30 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH31 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH32 : (0 <= score)) (PreH33 : (score <= 100)) (PreH34 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval)
  **  ((( &( "best" ) )) # Int  |-> retval)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (1 <= stride2) ”
.

Definition turtle_cell_partial_solve_wit_2_pure_split_goal_2 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (retval <= INT_MAX)) (PreH12 : (score >= INT_MIN)) (PreH13 : (d >= INT_MIN)) (PreH14 : (c >= INT_MIN)) (PreH15 : (b >= INT_MIN)) (PreH16 : (a >= INT_MIN)) (PreH17 : (stride3 >= INT_MIN)) (PreH18 : (stride2 >= INT_MIN)) (PreH19 : (stride1 >= INT_MIN)) (PreH20 : (index >= INT_MIN)) (PreH21 : (total >= INT_MIN)) (PreH22 : (retval >= INT_MIN)) (PreH23 : (retval > 0)) (PreH24 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH25 : ((a = 0) -> (retval = 0))) (PreH26 : (1 <= total)) (PreH27 : (total <= 2825761)) (PreH28 : (0 <= index)) (PreH29 : (index < total)) (PreH30 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH31 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH32 : (0 <= score)) (PreH33 : (score <= 100)) (PreH34 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval)
  **  ((( &( "best" ) )) # Int  |-> retval)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (stride2 <= 68921) ”
.

Definition turtle_cell_partial_solve_wit_2_pure_split_goal_3 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (retval <= INT_MAX)) (PreH12 : (score >= INT_MIN)) (PreH13 : (d >= INT_MIN)) (PreH14 : (c >= INT_MIN)) (PreH15 : (b >= INT_MIN)) (PreH16 : (a >= INT_MIN)) (PreH17 : (stride3 >= INT_MIN)) (PreH18 : (stride2 >= INT_MIN)) (PreH19 : (stride1 >= INT_MIN)) (PreH20 : (index >= INT_MIN)) (PreH21 : (total >= INT_MIN)) (PreH22 : (retval >= INT_MIN)) (PreH23 : (retval > 0)) (PreH24 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH25 : ((a = 0) -> (retval = 0))) (PreH26 : (1 <= total)) (PreH27 : (total <= 2825761)) (PreH28 : (0 <= index)) (PreH29 : (index < total)) (PreH30 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH31 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH32 : (0 <= score)) (PreH33 : (score <= 100)) (PreH34 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval)
  **  ((( &( "best" ) )) # Int  |-> retval)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (0 <= b) ”
.

Definition turtle_cell_partial_solve_wit_2_pure_split_goal_4 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (retval <= INT_MAX)) (PreH12 : (score >= INT_MIN)) (PreH13 : (d >= INT_MIN)) (PreH14 : (c >= INT_MIN)) (PreH15 : (b >= INT_MIN)) (PreH16 : (a >= INT_MIN)) (PreH17 : (stride3 >= INT_MIN)) (PreH18 : (stride2 >= INT_MIN)) (PreH19 : (stride1 >= INT_MIN)) (PreH20 : (index >= INT_MIN)) (PreH21 : (total >= INT_MIN)) (PreH22 : (retval >= INT_MIN)) (PreH23 : (retval > 0)) (PreH24 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH25 : ((a = 0) -> (retval = 0))) (PreH26 : (1 <= total)) (PreH27 : (total <= 2825761)) (PreH28 : (0 <= index)) (PreH29 : (index < total)) (PreH30 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH31 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH32 : (0 <= score)) (PreH33 : (score <= 100)) (PreH34 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval)
  **  ((( &( "best" ) )) # Int  |-> retval)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (b <= 40) ”
.

Definition turtle_cell_partial_solve_wit_2_pure_split_goal_5 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (retval <= INT_MAX)) (PreH12 : (score >= INT_MIN)) (PreH13 : (d >= INT_MIN)) (PreH14 : (c >= INT_MIN)) (PreH15 : (b >= INT_MIN)) (PreH16 : (a >= INT_MIN)) (PreH17 : (stride3 >= INT_MIN)) (PreH18 : (stride2 >= INT_MIN)) (PreH19 : (stride1 >= INT_MIN)) (PreH20 : (index >= INT_MIN)) (PreH21 : (total >= INT_MIN)) (PreH22 : (retval >= INT_MIN)) (PreH23 : (retval > 0)) (PreH24 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH25 : ((a = 0) -> (retval = 0))) (PreH26 : (1 <= total)) (PreH27 : (total <= 2825761)) (PreH28 : (0 <= index)) (PreH29 : (index < total)) (PreH30 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH31 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH32 : (0 <= score)) (PreH33 : (score <= 100)) (PreH34 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval)
  **  ((( &( "best" ) )) # Int  |-> retval)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((0 < b) -> ((0 <= (((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - stride2 )) /\ ((((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - stride2 ) < ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d )))) ”
.

Definition turtle_cell_partial_solve_wit_2_aux :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z)  (PreH1 : (retval > 0)) (PreH2 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH3 : ((a = 0) -> (retval = 0))) (PreH4 : (1 <= total)) (PreH5 : (total <= 2825761)) (PreH6 : (0 <= index)) (PreH7 : (index < total)) (PreH8 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH9 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH10 : (0 <= score)) (PreH11 : (score <= 100)) (PreH12 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
|--
  “ (1 <= total) ”
  &&  “ (total <= 2825761) ”
  &&  “ (0 <= index) ”
  &&  “ (index < total) ”
  &&  “ (1 <= stride2) ”
  &&  “ (stride2 <= 68921) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 40) ”
  &&  “ ((0 < b) -> ((0 <= (index - stride2 )) /\ ((index - stride2 ) < index))) ”
  &&  “ (retval > 0) ”
  &&  “ ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0)))) ”
  &&  “ ((a = 0) -> (retval = 0)) ”
  &&  “ (1 <= total) ”
  &&  “ (total <= 2825761) ”
  &&  “ (0 <= index) ”
  &&  “ (index < total) ”
  &&  “ (TurtleCellShape stride1 stride2 stride3 a b c d ) ”
  &&  “ (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d )) ”
  &&  “ (0 <= score) ”
  &&  “ (score <= 100) ”
  &&  “ (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d ) ”
  &&  (IntArray.full table total values )
.

Definition turtle_cell_partial_solve_wit_2 := turtle_cell_partial_solve_wit_2_pure -> turtle_cell_partial_solve_wit_2_aux.

Definition turtle_cell_partial_solve_wit_3_pure :=
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z)  (PreH1 : (retval <= 0)) (PreH2 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH3 : ((a = 0) -> (retval = 0))) (PreH4 : (1 <= total)) (PreH5 : (total <= 2825761)) (PreH6 : (0 <= index)) (PreH7 : (index < total)) (PreH8 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH9 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH10 : (0 <= score)) (PreH11 : (score <= 100)) (PreH12 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval)
  **  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((0 < b) -> ((0 <= (((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - stride2 )) /\ ((((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - stride2 ) < ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d )))) ”
  &&  “ (b <= 40) ”
  &&  “ (0 <= b) ”
  &&  “ (stride2 <= 68921) ”
  &&  “ (1 <= stride2) ”
) \/
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (0 <= INT_MAX)) (PreH12 : (retval <= INT_MAX)) (PreH13 : (score >= INT_MIN)) (PreH14 : (d >= INT_MIN)) (PreH15 : (c >= INT_MIN)) (PreH16 : (b >= INT_MIN)) (PreH17 : (a >= INT_MIN)) (PreH18 : (stride3 >= INT_MIN)) (PreH19 : (stride2 >= INT_MIN)) (PreH20 : (stride1 >= INT_MIN)) (PreH21 : (index >= INT_MIN)) (PreH22 : (total >= INT_MIN)) (PreH23 : (0 >= INT_MIN)) (PreH24 : (retval >= INT_MIN)) (PreH25 : (retval <= 0)) (PreH26 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH27 : ((a = 0) -> (retval = 0))) (PreH28 : (1 <= total)) (PreH29 : (total <= 2825761)) (PreH30 : (0 <= index)) (PreH31 : (index < total)) (PreH32 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH33 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH34 : (0 <= score)) (PreH35 : (score <= 100)) (PreH36 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval)
  **  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (1 <= stride2) ”
  &&  “ (stride2 <= 68921) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 40) ”
  &&  “ ((0 < b) -> ((0 <= (((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - stride2 )) /\ ((((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - stride2 ) < ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d )))) ”
).

Definition turtle_cell_partial_solve_wit_3_pure_split_goal_1 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (0 <= INT_MAX)) (PreH12 : (retval <= INT_MAX)) (PreH13 : (score >= INT_MIN)) (PreH14 : (d >= INT_MIN)) (PreH15 : (c >= INT_MIN)) (PreH16 : (b >= INT_MIN)) (PreH17 : (a >= INT_MIN)) (PreH18 : (stride3 >= INT_MIN)) (PreH19 : (stride2 >= INT_MIN)) (PreH20 : (stride1 >= INT_MIN)) (PreH21 : (index >= INT_MIN)) (PreH22 : (total >= INT_MIN)) (PreH23 : (0 >= INT_MIN)) (PreH24 : (retval >= INT_MIN)) (PreH25 : (retval <= 0)) (PreH26 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH27 : ((a = 0) -> (retval = 0))) (PreH28 : (1 <= total)) (PreH29 : (total <= 2825761)) (PreH30 : (0 <= index)) (PreH31 : (index < total)) (PreH32 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH33 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH34 : (0 <= score)) (PreH35 : (score <= 100)) (PreH36 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval)
  **  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (1 <= stride2) ”
.

Definition turtle_cell_partial_solve_wit_3_pure_split_goal_2 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (0 <= INT_MAX)) (PreH12 : (retval <= INT_MAX)) (PreH13 : (score >= INT_MIN)) (PreH14 : (d >= INT_MIN)) (PreH15 : (c >= INT_MIN)) (PreH16 : (b >= INT_MIN)) (PreH17 : (a >= INT_MIN)) (PreH18 : (stride3 >= INT_MIN)) (PreH19 : (stride2 >= INT_MIN)) (PreH20 : (stride1 >= INT_MIN)) (PreH21 : (index >= INT_MIN)) (PreH22 : (total >= INT_MIN)) (PreH23 : (0 >= INT_MIN)) (PreH24 : (retval >= INT_MIN)) (PreH25 : (retval <= 0)) (PreH26 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH27 : ((a = 0) -> (retval = 0))) (PreH28 : (1 <= total)) (PreH29 : (total <= 2825761)) (PreH30 : (0 <= index)) (PreH31 : (index < total)) (PreH32 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH33 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH34 : (0 <= score)) (PreH35 : (score <= 100)) (PreH36 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval)
  **  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (stride2 <= 68921) ”
.

Definition turtle_cell_partial_solve_wit_3_pure_split_goal_3 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (0 <= INT_MAX)) (PreH12 : (retval <= INT_MAX)) (PreH13 : (score >= INT_MIN)) (PreH14 : (d >= INT_MIN)) (PreH15 : (c >= INT_MIN)) (PreH16 : (b >= INT_MIN)) (PreH17 : (a >= INT_MIN)) (PreH18 : (stride3 >= INT_MIN)) (PreH19 : (stride2 >= INT_MIN)) (PreH20 : (stride1 >= INT_MIN)) (PreH21 : (index >= INT_MIN)) (PreH22 : (total >= INT_MIN)) (PreH23 : (0 >= INT_MIN)) (PreH24 : (retval >= INT_MIN)) (PreH25 : (retval <= 0)) (PreH26 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH27 : ((a = 0) -> (retval = 0))) (PreH28 : (1 <= total)) (PreH29 : (total <= 2825761)) (PreH30 : (0 <= index)) (PreH31 : (index < total)) (PreH32 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH33 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH34 : (0 <= score)) (PreH35 : (score <= 100)) (PreH36 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval)
  **  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (0 <= b) ”
.

Definition turtle_cell_partial_solve_wit_3_pure_split_goal_4 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (0 <= INT_MAX)) (PreH12 : (retval <= INT_MAX)) (PreH13 : (score >= INT_MIN)) (PreH14 : (d >= INT_MIN)) (PreH15 : (c >= INT_MIN)) (PreH16 : (b >= INT_MIN)) (PreH17 : (a >= INT_MIN)) (PreH18 : (stride3 >= INT_MIN)) (PreH19 : (stride2 >= INT_MIN)) (PreH20 : (stride1 >= INT_MIN)) (PreH21 : (index >= INT_MIN)) (PreH22 : (total >= INT_MIN)) (PreH23 : (0 >= INT_MIN)) (PreH24 : (retval >= INT_MIN)) (PreH25 : (retval <= 0)) (PreH26 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH27 : ((a = 0) -> (retval = 0))) (PreH28 : (1 <= total)) (PreH29 : (total <= 2825761)) (PreH30 : (0 <= index)) (PreH31 : (index < total)) (PreH32 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH33 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH34 : (0 <= score)) (PreH35 : (score <= 100)) (PreH36 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval)
  **  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (b <= 40) ”
.

Definition turtle_cell_partial_solve_wit_3_pure_split_goal_5 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (0 <= INT_MAX)) (PreH12 : (retval <= INT_MAX)) (PreH13 : (score >= INT_MIN)) (PreH14 : (d >= INT_MIN)) (PreH15 : (c >= INT_MIN)) (PreH16 : (b >= INT_MIN)) (PreH17 : (a >= INT_MIN)) (PreH18 : (stride3 >= INT_MIN)) (PreH19 : (stride2 >= INT_MIN)) (PreH20 : (stride1 >= INT_MIN)) (PreH21 : (index >= INT_MIN)) (PreH22 : (total >= INT_MIN)) (PreH23 : (0 >= INT_MIN)) (PreH24 : (retval >= INT_MIN)) (PreH25 : (retval <= 0)) (PreH26 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH27 : ((a = 0) -> (retval = 0))) (PreH28 : (1 <= total)) (PreH29 : (total <= 2825761)) (PreH30 : (0 <= index)) (PreH31 : (index < total)) (PreH32 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH33 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH34 : (0 <= score)) (PreH35 : (score <= 100)) (PreH36 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval)
  **  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((0 < b) -> ((0 <= (((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - stride2 )) /\ ((((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - stride2 ) < ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d )))) ”
.

Definition turtle_cell_partial_solve_wit_3_aux :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z)  (PreH1 : (retval <= 0)) (PreH2 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH3 : ((a = 0) -> (retval = 0))) (PreH4 : (1 <= total)) (PreH5 : (total <= 2825761)) (PreH6 : (0 <= index)) (PreH7 : (index < total)) (PreH8 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH9 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH10 : (0 <= score)) (PreH11 : (score <= 100)) (PreH12 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
|--
  “ (1 <= total) ”
  &&  “ (total <= 2825761) ”
  &&  “ (0 <= index) ”
  &&  “ (index < total) ”
  &&  “ (1 <= stride2) ”
  &&  “ (stride2 <= 68921) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 40) ”
  &&  “ ((0 < b) -> ((0 <= (index - stride2 )) /\ ((index - stride2 ) < index))) ”
  &&  “ (retval <= 0) ”
  &&  “ ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0)))) ”
  &&  “ ((a = 0) -> (retval = 0)) ”
  &&  “ (1 <= total) ”
  &&  “ (total <= 2825761) ”
  &&  “ (0 <= index) ”
  &&  “ (index < total) ”
  &&  “ (TurtleCellShape stride1 stride2 stride3 a b c d ) ”
  &&  “ (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d )) ”
  &&  “ (0 <= score) ”
  &&  “ (score <= 100) ”
  &&  “ (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d ) ”
  &&  (IntArray.full table total values )
.

Definition turtle_cell_partial_solve_wit_3 := turtle_cell_partial_solve_wit_3_pure -> turtle_cell_partial_solve_wit_3_aux.

Definition turtle_cell_partial_solve_wit_4_pure :=
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 > retval)) (PreH2 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH3 : ((b = 0) -> (retval_2 = 0))) (PreH4 : (retval > 0)) (PreH5 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH6 : ((a = 0) -> (retval = 0))) (PreH7 : (1 <= total)) (PreH8 : (total <= 2825761)) (PreH9 : (0 <= index)) (PreH10 : (index < total)) (PreH11 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH12 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH13 : (0 <= score)) (PreH14 : (score <= 100)) (PreH15 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_2)
  **  ((( &( "best" ) )) # Int  |-> retval_2)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((0 < c) -> ((0 <= (((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - stride3 )) /\ ((((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - stride3 ) < ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d )))) ”
  &&  “ (c <= 40) ”
  &&  “ (0 <= c) ”
  &&  “ (stride3 <= 68921) ”
  &&  “ (1 <= stride3) ”
) \/
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (retval_2 <= INT_MAX)) (PreH12 : (score >= INT_MIN)) (PreH13 : (d >= INT_MIN)) (PreH14 : (c >= INT_MIN)) (PreH15 : (b >= INT_MIN)) (PreH16 : (a >= INT_MIN)) (PreH17 : (stride3 >= INT_MIN)) (PreH18 : (stride2 >= INT_MIN)) (PreH19 : (stride1 >= INT_MIN)) (PreH20 : (index >= INT_MIN)) (PreH21 : (total >= INT_MIN)) (PreH22 : (retval_2 >= INT_MIN)) (PreH23 : (retval_2 > retval)) (PreH24 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH25 : ((b = 0) -> (retval_2 = 0))) (PreH26 : (retval > 0)) (PreH27 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH28 : ((a = 0) -> (retval = 0))) (PreH29 : (1 <= total)) (PreH30 : (total <= 2825761)) (PreH31 : (0 <= index)) (PreH32 : (index < total)) (PreH33 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH34 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH35 : (0 <= score)) (PreH36 : (score <= 100)) (PreH37 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_2)
  **  ((( &( "best" ) )) # Int  |-> retval_2)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (1 <= stride3) ”
  &&  “ (stride3 <= 68921) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= 40) ”
  &&  “ ((0 < c) -> ((0 <= (((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - stride3 )) /\ ((((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - stride3 ) < ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d )))) ”
).

Definition turtle_cell_partial_solve_wit_4_pure_split_goal_1 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (retval_2 <= INT_MAX)) (PreH12 : (score >= INT_MIN)) (PreH13 : (d >= INT_MIN)) (PreH14 : (c >= INT_MIN)) (PreH15 : (b >= INT_MIN)) (PreH16 : (a >= INT_MIN)) (PreH17 : (stride3 >= INT_MIN)) (PreH18 : (stride2 >= INT_MIN)) (PreH19 : (stride1 >= INT_MIN)) (PreH20 : (index >= INT_MIN)) (PreH21 : (total >= INT_MIN)) (PreH22 : (retval_2 >= INT_MIN)) (PreH23 : (retval_2 > retval)) (PreH24 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH25 : ((b = 0) -> (retval_2 = 0))) (PreH26 : (retval > 0)) (PreH27 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH28 : ((a = 0) -> (retval = 0))) (PreH29 : (1 <= total)) (PreH30 : (total <= 2825761)) (PreH31 : (0 <= index)) (PreH32 : (index < total)) (PreH33 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH34 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH35 : (0 <= score)) (PreH36 : (score <= 100)) (PreH37 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_2)
  **  ((( &( "best" ) )) # Int  |-> retval_2)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (1 <= stride3) ”
.

Definition turtle_cell_partial_solve_wit_4_pure_split_goal_2 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (retval_2 <= INT_MAX)) (PreH12 : (score >= INT_MIN)) (PreH13 : (d >= INT_MIN)) (PreH14 : (c >= INT_MIN)) (PreH15 : (b >= INT_MIN)) (PreH16 : (a >= INT_MIN)) (PreH17 : (stride3 >= INT_MIN)) (PreH18 : (stride2 >= INT_MIN)) (PreH19 : (stride1 >= INT_MIN)) (PreH20 : (index >= INT_MIN)) (PreH21 : (total >= INT_MIN)) (PreH22 : (retval_2 >= INT_MIN)) (PreH23 : (retval_2 > retval)) (PreH24 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH25 : ((b = 0) -> (retval_2 = 0))) (PreH26 : (retval > 0)) (PreH27 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH28 : ((a = 0) -> (retval = 0))) (PreH29 : (1 <= total)) (PreH30 : (total <= 2825761)) (PreH31 : (0 <= index)) (PreH32 : (index < total)) (PreH33 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH34 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH35 : (0 <= score)) (PreH36 : (score <= 100)) (PreH37 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_2)
  **  ((( &( "best" ) )) # Int  |-> retval_2)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (stride3 <= 68921) ”
.

Definition turtle_cell_partial_solve_wit_4_pure_split_goal_3 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (retval_2 <= INT_MAX)) (PreH12 : (score >= INT_MIN)) (PreH13 : (d >= INT_MIN)) (PreH14 : (c >= INT_MIN)) (PreH15 : (b >= INT_MIN)) (PreH16 : (a >= INT_MIN)) (PreH17 : (stride3 >= INT_MIN)) (PreH18 : (stride2 >= INT_MIN)) (PreH19 : (stride1 >= INT_MIN)) (PreH20 : (index >= INT_MIN)) (PreH21 : (total >= INT_MIN)) (PreH22 : (retval_2 >= INT_MIN)) (PreH23 : (retval_2 > retval)) (PreH24 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH25 : ((b = 0) -> (retval_2 = 0))) (PreH26 : (retval > 0)) (PreH27 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH28 : ((a = 0) -> (retval = 0))) (PreH29 : (1 <= total)) (PreH30 : (total <= 2825761)) (PreH31 : (0 <= index)) (PreH32 : (index < total)) (PreH33 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH34 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH35 : (0 <= score)) (PreH36 : (score <= 100)) (PreH37 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_2)
  **  ((( &( "best" ) )) # Int  |-> retval_2)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (0 <= c) ”
.

Definition turtle_cell_partial_solve_wit_4_pure_split_goal_4 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (retval_2 <= INT_MAX)) (PreH12 : (score >= INT_MIN)) (PreH13 : (d >= INT_MIN)) (PreH14 : (c >= INT_MIN)) (PreH15 : (b >= INT_MIN)) (PreH16 : (a >= INT_MIN)) (PreH17 : (stride3 >= INT_MIN)) (PreH18 : (stride2 >= INT_MIN)) (PreH19 : (stride1 >= INT_MIN)) (PreH20 : (index >= INT_MIN)) (PreH21 : (total >= INT_MIN)) (PreH22 : (retval_2 >= INT_MIN)) (PreH23 : (retval_2 > retval)) (PreH24 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH25 : ((b = 0) -> (retval_2 = 0))) (PreH26 : (retval > 0)) (PreH27 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH28 : ((a = 0) -> (retval = 0))) (PreH29 : (1 <= total)) (PreH30 : (total <= 2825761)) (PreH31 : (0 <= index)) (PreH32 : (index < total)) (PreH33 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH34 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH35 : (0 <= score)) (PreH36 : (score <= 100)) (PreH37 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_2)
  **  ((( &( "best" ) )) # Int  |-> retval_2)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (c <= 40) ”
.

Definition turtle_cell_partial_solve_wit_4_pure_split_goal_5 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (retval_2 <= INT_MAX)) (PreH12 : (score >= INT_MIN)) (PreH13 : (d >= INT_MIN)) (PreH14 : (c >= INT_MIN)) (PreH15 : (b >= INT_MIN)) (PreH16 : (a >= INT_MIN)) (PreH17 : (stride3 >= INT_MIN)) (PreH18 : (stride2 >= INT_MIN)) (PreH19 : (stride1 >= INT_MIN)) (PreH20 : (index >= INT_MIN)) (PreH21 : (total >= INT_MIN)) (PreH22 : (retval_2 >= INT_MIN)) (PreH23 : (retval_2 > retval)) (PreH24 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH25 : ((b = 0) -> (retval_2 = 0))) (PreH26 : (retval > 0)) (PreH27 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH28 : ((a = 0) -> (retval = 0))) (PreH29 : (1 <= total)) (PreH30 : (total <= 2825761)) (PreH31 : (0 <= index)) (PreH32 : (index < total)) (PreH33 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH34 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH35 : (0 <= score)) (PreH36 : (score <= 100)) (PreH37 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_2)
  **  ((( &( "best" ) )) # Int  |-> retval_2)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((0 < c) -> ((0 <= (((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - stride3 )) /\ ((((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - stride3 ) < ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d )))) ”
.

Definition turtle_cell_partial_solve_wit_4_aux :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 > retval)) (PreH2 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH3 : ((b = 0) -> (retval_2 = 0))) (PreH4 : (retval > 0)) (PreH5 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH6 : ((a = 0) -> (retval = 0))) (PreH7 : (1 <= total)) (PreH8 : (total <= 2825761)) (PreH9 : (0 <= index)) (PreH10 : (index < total)) (PreH11 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH12 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH13 : (0 <= score)) (PreH14 : (score <= 100)) (PreH15 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
|--
  “ (1 <= total) ”
  &&  “ (total <= 2825761) ”
  &&  “ (0 <= index) ”
  &&  “ (index < total) ”
  &&  “ (1 <= stride3) ”
  &&  “ (stride3 <= 68921) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= 40) ”
  &&  “ ((0 < c) -> ((0 <= (index - stride3 )) /\ ((index - stride3 ) < index))) ”
  &&  “ (retval_2 > retval) ”
  &&  “ ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0)))) ”
  &&  “ ((b = 0) -> (retval_2 = 0)) ”
  &&  “ (retval > 0) ”
  &&  “ ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0)))) ”
  &&  “ ((a = 0) -> (retval = 0)) ”
  &&  “ (1 <= total) ”
  &&  “ (total <= 2825761) ”
  &&  “ (0 <= index) ”
  &&  “ (index < total) ”
  &&  “ (TurtleCellShape stride1 stride2 stride3 a b c d ) ”
  &&  “ (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d )) ”
  &&  “ (0 <= score) ”
  &&  “ (score <= 100) ”
  &&  “ (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d ) ”
  &&  (IntArray.full table total values )
.

Definition turtle_cell_partial_solve_wit_4 := turtle_cell_partial_solve_wit_4_pure -> turtle_cell_partial_solve_wit_4_aux.

Definition turtle_cell_partial_solve_wit_5_pure :=
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 > 0)) (PreH2 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH3 : ((b = 0) -> (retval_2 = 0))) (PreH4 : (retval <= 0)) (PreH5 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH6 : ((a = 0) -> (retval = 0))) (PreH7 : (1 <= total)) (PreH8 : (total <= 2825761)) (PreH9 : (0 <= index)) (PreH10 : (index < total)) (PreH11 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH12 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH13 : (0 <= score)) (PreH14 : (score <= 100)) (PreH15 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_2)
  **  ((( &( "best" ) )) # Int  |-> retval_2)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((0 < c) -> ((0 <= (((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - stride3 )) /\ ((((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - stride3 ) < ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d )))) ”
  &&  “ (c <= 40) ”
  &&  “ (0 <= c) ”
  &&  “ (stride3 <= 68921) ”
  &&  “ (1 <= stride3) ”
) \/
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (retval_2 <= INT_MAX)) (PreH12 : (score >= INT_MIN)) (PreH13 : (d >= INT_MIN)) (PreH14 : (c >= INT_MIN)) (PreH15 : (b >= INT_MIN)) (PreH16 : (a >= INT_MIN)) (PreH17 : (stride3 >= INT_MIN)) (PreH18 : (stride2 >= INT_MIN)) (PreH19 : (stride1 >= INT_MIN)) (PreH20 : (index >= INT_MIN)) (PreH21 : (total >= INT_MIN)) (PreH22 : (retval_2 >= INT_MIN)) (PreH23 : (retval_2 > 0)) (PreH24 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH25 : ((b = 0) -> (retval_2 = 0))) (PreH26 : (retval <= 0)) (PreH27 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH28 : ((a = 0) -> (retval = 0))) (PreH29 : (1 <= total)) (PreH30 : (total <= 2825761)) (PreH31 : (0 <= index)) (PreH32 : (index < total)) (PreH33 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH34 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH35 : (0 <= score)) (PreH36 : (score <= 100)) (PreH37 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_2)
  **  ((( &( "best" ) )) # Int  |-> retval_2)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (1 <= stride3) ”
  &&  “ (stride3 <= 68921) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= 40) ”
  &&  “ ((0 < c) -> ((0 <= (((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - stride3 )) /\ ((((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - stride3 ) < ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d )))) ”
).

Definition turtle_cell_partial_solve_wit_5_pure_split_goal_1 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (retval_2 <= INT_MAX)) (PreH12 : (score >= INT_MIN)) (PreH13 : (d >= INT_MIN)) (PreH14 : (c >= INT_MIN)) (PreH15 : (b >= INT_MIN)) (PreH16 : (a >= INT_MIN)) (PreH17 : (stride3 >= INT_MIN)) (PreH18 : (stride2 >= INT_MIN)) (PreH19 : (stride1 >= INT_MIN)) (PreH20 : (index >= INT_MIN)) (PreH21 : (total >= INT_MIN)) (PreH22 : (retval_2 >= INT_MIN)) (PreH23 : (retval_2 > 0)) (PreH24 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH25 : ((b = 0) -> (retval_2 = 0))) (PreH26 : (retval <= 0)) (PreH27 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH28 : ((a = 0) -> (retval = 0))) (PreH29 : (1 <= total)) (PreH30 : (total <= 2825761)) (PreH31 : (0 <= index)) (PreH32 : (index < total)) (PreH33 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH34 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH35 : (0 <= score)) (PreH36 : (score <= 100)) (PreH37 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_2)
  **  ((( &( "best" ) )) # Int  |-> retval_2)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (1 <= stride3) ”
.

Definition turtle_cell_partial_solve_wit_5_pure_split_goal_2 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (retval_2 <= INT_MAX)) (PreH12 : (score >= INT_MIN)) (PreH13 : (d >= INT_MIN)) (PreH14 : (c >= INT_MIN)) (PreH15 : (b >= INT_MIN)) (PreH16 : (a >= INT_MIN)) (PreH17 : (stride3 >= INT_MIN)) (PreH18 : (stride2 >= INT_MIN)) (PreH19 : (stride1 >= INT_MIN)) (PreH20 : (index >= INT_MIN)) (PreH21 : (total >= INT_MIN)) (PreH22 : (retval_2 >= INT_MIN)) (PreH23 : (retval_2 > 0)) (PreH24 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH25 : ((b = 0) -> (retval_2 = 0))) (PreH26 : (retval <= 0)) (PreH27 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH28 : ((a = 0) -> (retval = 0))) (PreH29 : (1 <= total)) (PreH30 : (total <= 2825761)) (PreH31 : (0 <= index)) (PreH32 : (index < total)) (PreH33 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH34 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH35 : (0 <= score)) (PreH36 : (score <= 100)) (PreH37 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_2)
  **  ((( &( "best" ) )) # Int  |-> retval_2)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (stride3 <= 68921) ”
.

Definition turtle_cell_partial_solve_wit_5_pure_split_goal_3 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (retval_2 <= INT_MAX)) (PreH12 : (score >= INT_MIN)) (PreH13 : (d >= INT_MIN)) (PreH14 : (c >= INT_MIN)) (PreH15 : (b >= INT_MIN)) (PreH16 : (a >= INT_MIN)) (PreH17 : (stride3 >= INT_MIN)) (PreH18 : (stride2 >= INT_MIN)) (PreH19 : (stride1 >= INT_MIN)) (PreH20 : (index >= INT_MIN)) (PreH21 : (total >= INT_MIN)) (PreH22 : (retval_2 >= INT_MIN)) (PreH23 : (retval_2 > 0)) (PreH24 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH25 : ((b = 0) -> (retval_2 = 0))) (PreH26 : (retval <= 0)) (PreH27 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH28 : ((a = 0) -> (retval = 0))) (PreH29 : (1 <= total)) (PreH30 : (total <= 2825761)) (PreH31 : (0 <= index)) (PreH32 : (index < total)) (PreH33 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH34 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH35 : (0 <= score)) (PreH36 : (score <= 100)) (PreH37 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_2)
  **  ((( &( "best" ) )) # Int  |-> retval_2)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (0 <= c) ”
.

Definition turtle_cell_partial_solve_wit_5_pure_split_goal_4 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (retval_2 <= INT_MAX)) (PreH12 : (score >= INT_MIN)) (PreH13 : (d >= INT_MIN)) (PreH14 : (c >= INT_MIN)) (PreH15 : (b >= INT_MIN)) (PreH16 : (a >= INT_MIN)) (PreH17 : (stride3 >= INT_MIN)) (PreH18 : (stride2 >= INT_MIN)) (PreH19 : (stride1 >= INT_MIN)) (PreH20 : (index >= INT_MIN)) (PreH21 : (total >= INT_MIN)) (PreH22 : (retval_2 >= INT_MIN)) (PreH23 : (retval_2 > 0)) (PreH24 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH25 : ((b = 0) -> (retval_2 = 0))) (PreH26 : (retval <= 0)) (PreH27 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH28 : ((a = 0) -> (retval = 0))) (PreH29 : (1 <= total)) (PreH30 : (total <= 2825761)) (PreH31 : (0 <= index)) (PreH32 : (index < total)) (PreH33 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH34 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH35 : (0 <= score)) (PreH36 : (score <= 100)) (PreH37 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_2)
  **  ((( &( "best" ) )) # Int  |-> retval_2)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (c <= 40) ”
.

Definition turtle_cell_partial_solve_wit_5_pure_split_goal_5 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (retval_2 <= INT_MAX)) (PreH12 : (score >= INT_MIN)) (PreH13 : (d >= INT_MIN)) (PreH14 : (c >= INT_MIN)) (PreH15 : (b >= INT_MIN)) (PreH16 : (a >= INT_MIN)) (PreH17 : (stride3 >= INT_MIN)) (PreH18 : (stride2 >= INT_MIN)) (PreH19 : (stride1 >= INT_MIN)) (PreH20 : (index >= INT_MIN)) (PreH21 : (total >= INT_MIN)) (PreH22 : (retval_2 >= INT_MIN)) (PreH23 : (retval_2 > 0)) (PreH24 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH25 : ((b = 0) -> (retval_2 = 0))) (PreH26 : (retval <= 0)) (PreH27 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH28 : ((a = 0) -> (retval = 0))) (PreH29 : (1 <= total)) (PreH30 : (total <= 2825761)) (PreH31 : (0 <= index)) (PreH32 : (index < total)) (PreH33 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH34 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH35 : (0 <= score)) (PreH36 : (score <= 100)) (PreH37 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_2)
  **  ((( &( "best" ) )) # Int  |-> retval_2)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((0 < c) -> ((0 <= (((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - stride3 )) /\ ((((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - stride3 ) < ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d )))) ”
.

Definition turtle_cell_partial_solve_wit_5_aux :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 > 0)) (PreH2 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH3 : ((b = 0) -> (retval_2 = 0))) (PreH4 : (retval <= 0)) (PreH5 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH6 : ((a = 0) -> (retval = 0))) (PreH7 : (1 <= total)) (PreH8 : (total <= 2825761)) (PreH9 : (0 <= index)) (PreH10 : (index < total)) (PreH11 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH12 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH13 : (0 <= score)) (PreH14 : (score <= 100)) (PreH15 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
|--
  “ (1 <= total) ”
  &&  “ (total <= 2825761) ”
  &&  “ (0 <= index) ”
  &&  “ (index < total) ”
  &&  “ (1 <= stride3) ”
  &&  “ (stride3 <= 68921) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= 40) ”
  &&  “ ((0 < c) -> ((0 <= (index - stride3 )) /\ ((index - stride3 ) < index))) ”
  &&  “ (retval_2 > 0) ”
  &&  “ ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0)))) ”
  &&  “ ((b = 0) -> (retval_2 = 0)) ”
  &&  “ (retval <= 0) ”
  &&  “ ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0)))) ”
  &&  “ ((a = 0) -> (retval = 0)) ”
  &&  “ (1 <= total) ”
  &&  “ (total <= 2825761) ”
  &&  “ (0 <= index) ”
  &&  “ (index < total) ”
  &&  “ (TurtleCellShape stride1 stride2 stride3 a b c d ) ”
  &&  “ (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d )) ”
  &&  “ (0 <= score) ”
  &&  “ (score <= 100) ”
  &&  “ (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d ) ”
  &&  (IntArray.full table total values )
.

Definition turtle_cell_partial_solve_wit_5 := turtle_cell_partial_solve_wit_5_pure -> turtle_cell_partial_solve_wit_5_aux.

Definition turtle_cell_partial_solve_wit_6_pure :=
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <= retval)) (PreH2 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH3 : ((b = 0) -> (retval_2 = 0))) (PreH4 : (retval > 0)) (PreH5 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH6 : ((a = 0) -> (retval = 0))) (PreH7 : (1 <= total)) (PreH8 : (total <= 2825761)) (PreH9 : (0 <= index)) (PreH10 : (index < total)) (PreH11 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH12 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH13 : (0 <= score)) (PreH14 : (score <= 100)) (PreH15 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_2)
  **  ((( &( "best" ) )) # Int  |-> retval)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((0 < c) -> ((0 <= (((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - stride3 )) /\ ((((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - stride3 ) < ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d )))) ”
  &&  “ (c <= 40) ”
  &&  “ (0 <= c) ”
  &&  “ (stride3 <= 68921) ”
  &&  “ (1 <= stride3) ”
) \/
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (retval <= INT_MAX)) (PreH12 : (retval_2 <= INT_MAX)) (PreH13 : (score >= INT_MIN)) (PreH14 : (d >= INT_MIN)) (PreH15 : (c >= INT_MIN)) (PreH16 : (b >= INT_MIN)) (PreH17 : (a >= INT_MIN)) (PreH18 : (stride3 >= INT_MIN)) (PreH19 : (stride2 >= INT_MIN)) (PreH20 : (stride1 >= INT_MIN)) (PreH21 : (index >= INT_MIN)) (PreH22 : (total >= INT_MIN)) (PreH23 : (retval >= INT_MIN)) (PreH24 : (retval_2 >= INT_MIN)) (PreH25 : (retval_2 <= retval)) (PreH26 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH27 : ((b = 0) -> (retval_2 = 0))) (PreH28 : (retval > 0)) (PreH29 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH30 : ((a = 0) -> (retval = 0))) (PreH31 : (1 <= total)) (PreH32 : (total <= 2825761)) (PreH33 : (0 <= index)) (PreH34 : (index < total)) (PreH35 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH36 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH37 : (0 <= score)) (PreH38 : (score <= 100)) (PreH39 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_2)
  **  ((( &( "best" ) )) # Int  |-> retval)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (1 <= stride3) ”
  &&  “ (stride3 <= 68921) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= 40) ”
  &&  “ ((0 < c) -> ((0 <= (((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - stride3 )) /\ ((((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - stride3 ) < ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d )))) ”
).

Definition turtle_cell_partial_solve_wit_6_pure_split_goal_1 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (retval <= INT_MAX)) (PreH12 : (retval_2 <= INT_MAX)) (PreH13 : (score >= INT_MIN)) (PreH14 : (d >= INT_MIN)) (PreH15 : (c >= INT_MIN)) (PreH16 : (b >= INT_MIN)) (PreH17 : (a >= INT_MIN)) (PreH18 : (stride3 >= INT_MIN)) (PreH19 : (stride2 >= INT_MIN)) (PreH20 : (stride1 >= INT_MIN)) (PreH21 : (index >= INT_MIN)) (PreH22 : (total >= INT_MIN)) (PreH23 : (retval >= INT_MIN)) (PreH24 : (retval_2 >= INT_MIN)) (PreH25 : (retval_2 <= retval)) (PreH26 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH27 : ((b = 0) -> (retval_2 = 0))) (PreH28 : (retval > 0)) (PreH29 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH30 : ((a = 0) -> (retval = 0))) (PreH31 : (1 <= total)) (PreH32 : (total <= 2825761)) (PreH33 : (0 <= index)) (PreH34 : (index < total)) (PreH35 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH36 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH37 : (0 <= score)) (PreH38 : (score <= 100)) (PreH39 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_2)
  **  ((( &( "best" ) )) # Int  |-> retval)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (1 <= stride3) ”
.

Definition turtle_cell_partial_solve_wit_6_pure_split_goal_2 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (retval <= INT_MAX)) (PreH12 : (retval_2 <= INT_MAX)) (PreH13 : (score >= INT_MIN)) (PreH14 : (d >= INT_MIN)) (PreH15 : (c >= INT_MIN)) (PreH16 : (b >= INT_MIN)) (PreH17 : (a >= INT_MIN)) (PreH18 : (stride3 >= INT_MIN)) (PreH19 : (stride2 >= INT_MIN)) (PreH20 : (stride1 >= INT_MIN)) (PreH21 : (index >= INT_MIN)) (PreH22 : (total >= INT_MIN)) (PreH23 : (retval >= INT_MIN)) (PreH24 : (retval_2 >= INT_MIN)) (PreH25 : (retval_2 <= retval)) (PreH26 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH27 : ((b = 0) -> (retval_2 = 0))) (PreH28 : (retval > 0)) (PreH29 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH30 : ((a = 0) -> (retval = 0))) (PreH31 : (1 <= total)) (PreH32 : (total <= 2825761)) (PreH33 : (0 <= index)) (PreH34 : (index < total)) (PreH35 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH36 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH37 : (0 <= score)) (PreH38 : (score <= 100)) (PreH39 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_2)
  **  ((( &( "best" ) )) # Int  |-> retval)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (stride3 <= 68921) ”
.

Definition turtle_cell_partial_solve_wit_6_pure_split_goal_3 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (retval <= INT_MAX)) (PreH12 : (retval_2 <= INT_MAX)) (PreH13 : (score >= INT_MIN)) (PreH14 : (d >= INT_MIN)) (PreH15 : (c >= INT_MIN)) (PreH16 : (b >= INT_MIN)) (PreH17 : (a >= INT_MIN)) (PreH18 : (stride3 >= INT_MIN)) (PreH19 : (stride2 >= INT_MIN)) (PreH20 : (stride1 >= INT_MIN)) (PreH21 : (index >= INT_MIN)) (PreH22 : (total >= INT_MIN)) (PreH23 : (retval >= INT_MIN)) (PreH24 : (retval_2 >= INT_MIN)) (PreH25 : (retval_2 <= retval)) (PreH26 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH27 : ((b = 0) -> (retval_2 = 0))) (PreH28 : (retval > 0)) (PreH29 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH30 : ((a = 0) -> (retval = 0))) (PreH31 : (1 <= total)) (PreH32 : (total <= 2825761)) (PreH33 : (0 <= index)) (PreH34 : (index < total)) (PreH35 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH36 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH37 : (0 <= score)) (PreH38 : (score <= 100)) (PreH39 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_2)
  **  ((( &( "best" ) )) # Int  |-> retval)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (0 <= c) ”
.

Definition turtle_cell_partial_solve_wit_6_pure_split_goal_4 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (retval <= INT_MAX)) (PreH12 : (retval_2 <= INT_MAX)) (PreH13 : (score >= INT_MIN)) (PreH14 : (d >= INT_MIN)) (PreH15 : (c >= INT_MIN)) (PreH16 : (b >= INT_MIN)) (PreH17 : (a >= INT_MIN)) (PreH18 : (stride3 >= INT_MIN)) (PreH19 : (stride2 >= INT_MIN)) (PreH20 : (stride1 >= INT_MIN)) (PreH21 : (index >= INT_MIN)) (PreH22 : (total >= INT_MIN)) (PreH23 : (retval >= INT_MIN)) (PreH24 : (retval_2 >= INT_MIN)) (PreH25 : (retval_2 <= retval)) (PreH26 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH27 : ((b = 0) -> (retval_2 = 0))) (PreH28 : (retval > 0)) (PreH29 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH30 : ((a = 0) -> (retval = 0))) (PreH31 : (1 <= total)) (PreH32 : (total <= 2825761)) (PreH33 : (0 <= index)) (PreH34 : (index < total)) (PreH35 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH36 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH37 : (0 <= score)) (PreH38 : (score <= 100)) (PreH39 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_2)
  **  ((( &( "best" ) )) # Int  |-> retval)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (c <= 40) ”
.

Definition turtle_cell_partial_solve_wit_6_pure_split_goal_5 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (retval <= INT_MAX)) (PreH12 : (retval_2 <= INT_MAX)) (PreH13 : (score >= INT_MIN)) (PreH14 : (d >= INT_MIN)) (PreH15 : (c >= INT_MIN)) (PreH16 : (b >= INT_MIN)) (PreH17 : (a >= INT_MIN)) (PreH18 : (stride3 >= INT_MIN)) (PreH19 : (stride2 >= INT_MIN)) (PreH20 : (stride1 >= INT_MIN)) (PreH21 : (index >= INT_MIN)) (PreH22 : (total >= INT_MIN)) (PreH23 : (retval >= INT_MIN)) (PreH24 : (retval_2 >= INT_MIN)) (PreH25 : (retval_2 <= retval)) (PreH26 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH27 : ((b = 0) -> (retval_2 = 0))) (PreH28 : (retval > 0)) (PreH29 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH30 : ((a = 0) -> (retval = 0))) (PreH31 : (1 <= total)) (PreH32 : (total <= 2825761)) (PreH33 : (0 <= index)) (PreH34 : (index < total)) (PreH35 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH36 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH37 : (0 <= score)) (PreH38 : (score <= 100)) (PreH39 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_2)
  **  ((( &( "best" ) )) # Int  |-> retval)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((0 < c) -> ((0 <= (((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - stride3 )) /\ ((((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - stride3 ) < ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d )))) ”
.

Definition turtle_cell_partial_solve_wit_6_aux :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <= retval)) (PreH2 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH3 : ((b = 0) -> (retval_2 = 0))) (PreH4 : (retval > 0)) (PreH5 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH6 : ((a = 0) -> (retval = 0))) (PreH7 : (1 <= total)) (PreH8 : (total <= 2825761)) (PreH9 : (0 <= index)) (PreH10 : (index < total)) (PreH11 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH12 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH13 : (0 <= score)) (PreH14 : (score <= 100)) (PreH15 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
|--
  “ (1 <= total) ”
  &&  “ (total <= 2825761) ”
  &&  “ (0 <= index) ”
  &&  “ (index < total) ”
  &&  “ (1 <= stride3) ”
  &&  “ (stride3 <= 68921) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= 40) ”
  &&  “ ((0 < c) -> ((0 <= (index - stride3 )) /\ ((index - stride3 ) < index))) ”
  &&  “ (retval_2 <= retval) ”
  &&  “ ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0)))) ”
  &&  “ ((b = 0) -> (retval_2 = 0)) ”
  &&  “ (retval > 0) ”
  &&  “ ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0)))) ”
  &&  “ ((a = 0) -> (retval = 0)) ”
  &&  “ (1 <= total) ”
  &&  “ (total <= 2825761) ”
  &&  “ (0 <= index) ”
  &&  “ (index < total) ”
  &&  “ (TurtleCellShape stride1 stride2 stride3 a b c d ) ”
  &&  “ (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d )) ”
  &&  “ (0 <= score) ”
  &&  “ (score <= 100) ”
  &&  “ (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d ) ”
  &&  (IntArray.full table total values )
.

Definition turtle_cell_partial_solve_wit_6 := turtle_cell_partial_solve_wit_6_pure -> turtle_cell_partial_solve_wit_6_aux.

Definition turtle_cell_partial_solve_wit_7_pure :=
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <= 0)) (PreH2 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH3 : ((b = 0) -> (retval_2 = 0))) (PreH4 : (retval <= 0)) (PreH5 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH6 : ((a = 0) -> (retval = 0))) (PreH7 : (1 <= total)) (PreH8 : (total <= 2825761)) (PreH9 : (0 <= index)) (PreH10 : (index < total)) (PreH11 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH12 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH13 : (0 <= score)) (PreH14 : (score <= 100)) (PreH15 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_2)
  **  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((0 < c) -> ((0 <= (((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - stride3 )) /\ ((((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - stride3 ) < ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d )))) ”
  &&  “ (c <= 40) ”
  &&  “ (0 <= c) ”
  &&  “ (stride3 <= 68921) ”
  &&  “ (1 <= stride3) ”
) \/
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (0 <= INT_MAX)) (PreH12 : (retval_2 <= INT_MAX)) (PreH13 : (score >= INT_MIN)) (PreH14 : (d >= INT_MIN)) (PreH15 : (c >= INT_MIN)) (PreH16 : (b >= INT_MIN)) (PreH17 : (a >= INT_MIN)) (PreH18 : (stride3 >= INT_MIN)) (PreH19 : (stride2 >= INT_MIN)) (PreH20 : (stride1 >= INT_MIN)) (PreH21 : (index >= INT_MIN)) (PreH22 : (total >= INT_MIN)) (PreH23 : (0 >= INT_MIN)) (PreH24 : (retval_2 >= INT_MIN)) (PreH25 : (retval_2 <= 0)) (PreH26 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH27 : ((b = 0) -> (retval_2 = 0))) (PreH28 : (retval <= 0)) (PreH29 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH30 : ((a = 0) -> (retval = 0))) (PreH31 : (1 <= total)) (PreH32 : (total <= 2825761)) (PreH33 : (0 <= index)) (PreH34 : (index < total)) (PreH35 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH36 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH37 : (0 <= score)) (PreH38 : (score <= 100)) (PreH39 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_2)
  **  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (1 <= stride3) ”
  &&  “ (stride3 <= 68921) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= 40) ”
  &&  “ ((0 < c) -> ((0 <= (((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - stride3 )) /\ ((((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - stride3 ) < ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d )))) ”
).

Definition turtle_cell_partial_solve_wit_7_pure_split_goal_1 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (0 <= INT_MAX)) (PreH12 : (retval_2 <= INT_MAX)) (PreH13 : (score >= INT_MIN)) (PreH14 : (d >= INT_MIN)) (PreH15 : (c >= INT_MIN)) (PreH16 : (b >= INT_MIN)) (PreH17 : (a >= INT_MIN)) (PreH18 : (stride3 >= INT_MIN)) (PreH19 : (stride2 >= INT_MIN)) (PreH20 : (stride1 >= INT_MIN)) (PreH21 : (index >= INT_MIN)) (PreH22 : (total >= INT_MIN)) (PreH23 : (0 >= INT_MIN)) (PreH24 : (retval_2 >= INT_MIN)) (PreH25 : (retval_2 <= 0)) (PreH26 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH27 : ((b = 0) -> (retval_2 = 0))) (PreH28 : (retval <= 0)) (PreH29 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH30 : ((a = 0) -> (retval = 0))) (PreH31 : (1 <= total)) (PreH32 : (total <= 2825761)) (PreH33 : (0 <= index)) (PreH34 : (index < total)) (PreH35 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH36 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH37 : (0 <= score)) (PreH38 : (score <= 100)) (PreH39 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_2)
  **  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (1 <= stride3) ”
.

Definition turtle_cell_partial_solve_wit_7_pure_split_goal_2 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (0 <= INT_MAX)) (PreH12 : (retval_2 <= INT_MAX)) (PreH13 : (score >= INT_MIN)) (PreH14 : (d >= INT_MIN)) (PreH15 : (c >= INT_MIN)) (PreH16 : (b >= INT_MIN)) (PreH17 : (a >= INT_MIN)) (PreH18 : (stride3 >= INT_MIN)) (PreH19 : (stride2 >= INT_MIN)) (PreH20 : (stride1 >= INT_MIN)) (PreH21 : (index >= INT_MIN)) (PreH22 : (total >= INT_MIN)) (PreH23 : (0 >= INT_MIN)) (PreH24 : (retval_2 >= INT_MIN)) (PreH25 : (retval_2 <= 0)) (PreH26 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH27 : ((b = 0) -> (retval_2 = 0))) (PreH28 : (retval <= 0)) (PreH29 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH30 : ((a = 0) -> (retval = 0))) (PreH31 : (1 <= total)) (PreH32 : (total <= 2825761)) (PreH33 : (0 <= index)) (PreH34 : (index < total)) (PreH35 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH36 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH37 : (0 <= score)) (PreH38 : (score <= 100)) (PreH39 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_2)
  **  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (stride3 <= 68921) ”
.

Definition turtle_cell_partial_solve_wit_7_pure_split_goal_3 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (0 <= INT_MAX)) (PreH12 : (retval_2 <= INT_MAX)) (PreH13 : (score >= INT_MIN)) (PreH14 : (d >= INT_MIN)) (PreH15 : (c >= INT_MIN)) (PreH16 : (b >= INT_MIN)) (PreH17 : (a >= INT_MIN)) (PreH18 : (stride3 >= INT_MIN)) (PreH19 : (stride2 >= INT_MIN)) (PreH20 : (stride1 >= INT_MIN)) (PreH21 : (index >= INT_MIN)) (PreH22 : (total >= INT_MIN)) (PreH23 : (0 >= INT_MIN)) (PreH24 : (retval_2 >= INT_MIN)) (PreH25 : (retval_2 <= 0)) (PreH26 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH27 : ((b = 0) -> (retval_2 = 0))) (PreH28 : (retval <= 0)) (PreH29 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH30 : ((a = 0) -> (retval = 0))) (PreH31 : (1 <= total)) (PreH32 : (total <= 2825761)) (PreH33 : (0 <= index)) (PreH34 : (index < total)) (PreH35 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH36 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH37 : (0 <= score)) (PreH38 : (score <= 100)) (PreH39 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_2)
  **  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (0 <= c) ”
.

Definition turtle_cell_partial_solve_wit_7_pure_split_goal_4 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (0 <= INT_MAX)) (PreH12 : (retval_2 <= INT_MAX)) (PreH13 : (score >= INT_MIN)) (PreH14 : (d >= INT_MIN)) (PreH15 : (c >= INT_MIN)) (PreH16 : (b >= INT_MIN)) (PreH17 : (a >= INT_MIN)) (PreH18 : (stride3 >= INT_MIN)) (PreH19 : (stride2 >= INT_MIN)) (PreH20 : (stride1 >= INT_MIN)) (PreH21 : (index >= INT_MIN)) (PreH22 : (total >= INT_MIN)) (PreH23 : (0 >= INT_MIN)) (PreH24 : (retval_2 >= INT_MIN)) (PreH25 : (retval_2 <= 0)) (PreH26 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH27 : ((b = 0) -> (retval_2 = 0))) (PreH28 : (retval <= 0)) (PreH29 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH30 : ((a = 0) -> (retval = 0))) (PreH31 : (1 <= total)) (PreH32 : (total <= 2825761)) (PreH33 : (0 <= index)) (PreH34 : (index < total)) (PreH35 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH36 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH37 : (0 <= score)) (PreH38 : (score <= 100)) (PreH39 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_2)
  **  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (c <= 40) ”
.

Definition turtle_cell_partial_solve_wit_7_pure_split_goal_5 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (0 <= INT_MAX)) (PreH12 : (retval_2 <= INT_MAX)) (PreH13 : (score >= INT_MIN)) (PreH14 : (d >= INT_MIN)) (PreH15 : (c >= INT_MIN)) (PreH16 : (b >= INT_MIN)) (PreH17 : (a >= INT_MIN)) (PreH18 : (stride3 >= INT_MIN)) (PreH19 : (stride2 >= INT_MIN)) (PreH20 : (stride1 >= INT_MIN)) (PreH21 : (index >= INT_MIN)) (PreH22 : (total >= INT_MIN)) (PreH23 : (0 >= INT_MIN)) (PreH24 : (retval_2 >= INT_MIN)) (PreH25 : (retval_2 <= 0)) (PreH26 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH27 : ((b = 0) -> (retval_2 = 0))) (PreH28 : (retval <= 0)) (PreH29 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH30 : ((a = 0) -> (retval = 0))) (PreH31 : (1 <= total)) (PreH32 : (total <= 2825761)) (PreH33 : (0 <= index)) (PreH34 : (index < total)) (PreH35 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH36 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH37 : (0 <= score)) (PreH38 : (score <= 100)) (PreH39 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_2)
  **  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((0 < c) -> ((0 <= (((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - stride3 )) /\ ((((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - stride3 ) < ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d )))) ”
.

Definition turtle_cell_partial_solve_wit_7_aux :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <= 0)) (PreH2 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH3 : ((b = 0) -> (retval_2 = 0))) (PreH4 : (retval <= 0)) (PreH5 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH6 : ((a = 0) -> (retval = 0))) (PreH7 : (1 <= total)) (PreH8 : (total <= 2825761)) (PreH9 : (0 <= index)) (PreH10 : (index < total)) (PreH11 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH12 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH13 : (0 <= score)) (PreH14 : (score <= 100)) (PreH15 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
|--
  “ (1 <= total) ”
  &&  “ (total <= 2825761) ”
  &&  “ (0 <= index) ”
  &&  “ (index < total) ”
  &&  “ (1 <= stride3) ”
  &&  “ (stride3 <= 68921) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= 40) ”
  &&  “ ((0 < c) -> ((0 <= (index - stride3 )) /\ ((index - stride3 ) < index))) ”
  &&  “ (retval_2 <= 0) ”
  &&  “ ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0)))) ”
  &&  “ ((b = 0) -> (retval_2 = 0)) ”
  &&  “ (retval <= 0) ”
  &&  “ ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0)))) ”
  &&  “ ((a = 0) -> (retval = 0)) ”
  &&  “ (1 <= total) ”
  &&  “ (total <= 2825761) ”
  &&  “ (0 <= index) ”
  &&  “ (index < total) ”
  &&  “ (TurtleCellShape stride1 stride2 stride3 a b c d ) ”
  &&  “ (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d )) ”
  &&  “ (0 <= score) ”
  &&  “ (score <= 100) ”
  &&  “ (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d ) ”
  &&  (IntArray.full table total values )
.

Definition turtle_cell_partial_solve_wit_7 := turtle_cell_partial_solve_wit_7_pure -> turtle_cell_partial_solve_wit_7_aux.

Definition turtle_cell_partial_solve_wit_8_pure :=
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 > retval_2)) (PreH2 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH3 : ((c = 0) -> (retval_3 = 0))) (PreH4 : (retval_2 > retval)) (PreH5 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH6 : ((b = 0) -> (retval_2 = 0))) (PreH7 : (retval > 0)) (PreH8 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH9 : ((a = 0) -> (retval = 0))) (PreH10 : (1 <= total)) (PreH11 : (total <= 2825761)) (PreH12 : (0 <= index)) (PreH13 : (index < total)) (PreH14 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH15 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH16 : (0 <= score)) (PreH17 : (score <= 100)) (PreH18 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_3)
  **  ((( &( "best" ) )) # Int  |-> retval_3)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((0 < d) -> ((0 <= (((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - 1 )) /\ ((((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - 1 ) < ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d )))) ”
  &&  “ (d <= 40) ”
  &&  “ (0 <= d) ”
) \/
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (retval_3 <= INT_MAX)) (PreH12 : (score >= INT_MIN)) (PreH13 : (d >= INT_MIN)) (PreH14 : (c >= INT_MIN)) (PreH15 : (b >= INT_MIN)) (PreH16 : (a >= INT_MIN)) (PreH17 : (stride3 >= INT_MIN)) (PreH18 : (stride2 >= INT_MIN)) (PreH19 : (stride1 >= INT_MIN)) (PreH20 : (index >= INT_MIN)) (PreH21 : (total >= INT_MIN)) (PreH22 : (retval_3 >= INT_MIN)) (PreH23 : (retval_3 > retval_2)) (PreH24 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH25 : ((c = 0) -> (retval_3 = 0))) (PreH26 : (retval_2 > retval)) (PreH27 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH28 : ((b = 0) -> (retval_2 = 0))) (PreH29 : (retval > 0)) (PreH30 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH31 : ((a = 0) -> (retval = 0))) (PreH32 : (1 <= total)) (PreH33 : (total <= 2825761)) (PreH34 : (0 <= index)) (PreH35 : (index < total)) (PreH36 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH37 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH38 : (0 <= score)) (PreH39 : (score <= 100)) (PreH40 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_3)
  **  ((( &( "best" ) )) # Int  |-> retval_3)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (0 <= d) ”
  &&  “ (d <= 40) ”
  &&  “ ((0 < d) -> ((0 <= (((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - 1 )) /\ ((((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - 1 ) < ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d )))) ”
).

Definition turtle_cell_partial_solve_wit_8_pure_split_goal_1 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (retval_3 <= INT_MAX)) (PreH12 : (score >= INT_MIN)) (PreH13 : (d >= INT_MIN)) (PreH14 : (c >= INT_MIN)) (PreH15 : (b >= INT_MIN)) (PreH16 : (a >= INT_MIN)) (PreH17 : (stride3 >= INT_MIN)) (PreH18 : (stride2 >= INT_MIN)) (PreH19 : (stride1 >= INT_MIN)) (PreH20 : (index >= INT_MIN)) (PreH21 : (total >= INT_MIN)) (PreH22 : (retval_3 >= INT_MIN)) (PreH23 : (retval_3 > retval_2)) (PreH24 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH25 : ((c = 0) -> (retval_3 = 0))) (PreH26 : (retval_2 > retval)) (PreH27 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH28 : ((b = 0) -> (retval_2 = 0))) (PreH29 : (retval > 0)) (PreH30 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH31 : ((a = 0) -> (retval = 0))) (PreH32 : (1 <= total)) (PreH33 : (total <= 2825761)) (PreH34 : (0 <= index)) (PreH35 : (index < total)) (PreH36 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH37 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH38 : (0 <= score)) (PreH39 : (score <= 100)) (PreH40 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_3)
  **  ((( &( "best" ) )) # Int  |-> retval_3)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (0 <= d) ”
.

Definition turtle_cell_partial_solve_wit_8_pure_split_goal_2 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (retval_3 <= INT_MAX)) (PreH12 : (score >= INT_MIN)) (PreH13 : (d >= INT_MIN)) (PreH14 : (c >= INT_MIN)) (PreH15 : (b >= INT_MIN)) (PreH16 : (a >= INT_MIN)) (PreH17 : (stride3 >= INT_MIN)) (PreH18 : (stride2 >= INT_MIN)) (PreH19 : (stride1 >= INT_MIN)) (PreH20 : (index >= INT_MIN)) (PreH21 : (total >= INT_MIN)) (PreH22 : (retval_3 >= INT_MIN)) (PreH23 : (retval_3 > retval_2)) (PreH24 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH25 : ((c = 0) -> (retval_3 = 0))) (PreH26 : (retval_2 > retval)) (PreH27 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH28 : ((b = 0) -> (retval_2 = 0))) (PreH29 : (retval > 0)) (PreH30 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH31 : ((a = 0) -> (retval = 0))) (PreH32 : (1 <= total)) (PreH33 : (total <= 2825761)) (PreH34 : (0 <= index)) (PreH35 : (index < total)) (PreH36 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH37 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH38 : (0 <= score)) (PreH39 : (score <= 100)) (PreH40 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_3)
  **  ((( &( "best" ) )) # Int  |-> retval_3)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (d <= 40) ”
.

Definition turtle_cell_partial_solve_wit_8_pure_split_goal_3 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (retval_3 <= INT_MAX)) (PreH12 : (score >= INT_MIN)) (PreH13 : (d >= INT_MIN)) (PreH14 : (c >= INT_MIN)) (PreH15 : (b >= INT_MIN)) (PreH16 : (a >= INT_MIN)) (PreH17 : (stride3 >= INT_MIN)) (PreH18 : (stride2 >= INT_MIN)) (PreH19 : (stride1 >= INT_MIN)) (PreH20 : (index >= INT_MIN)) (PreH21 : (total >= INT_MIN)) (PreH22 : (retval_3 >= INT_MIN)) (PreH23 : (retval_3 > retval_2)) (PreH24 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH25 : ((c = 0) -> (retval_3 = 0))) (PreH26 : (retval_2 > retval)) (PreH27 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH28 : ((b = 0) -> (retval_2 = 0))) (PreH29 : (retval > 0)) (PreH30 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH31 : ((a = 0) -> (retval = 0))) (PreH32 : (1 <= total)) (PreH33 : (total <= 2825761)) (PreH34 : (0 <= index)) (PreH35 : (index < total)) (PreH36 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH37 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH38 : (0 <= score)) (PreH39 : (score <= 100)) (PreH40 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_3)
  **  ((( &( "best" ) )) # Int  |-> retval_3)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((0 < d) -> ((0 <= (((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - 1 )) /\ ((((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - 1 ) < ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d )))) ”
.

Definition turtle_cell_partial_solve_wit_8_aux :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 > retval_2)) (PreH2 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH3 : ((c = 0) -> (retval_3 = 0))) (PreH4 : (retval_2 > retval)) (PreH5 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH6 : ((b = 0) -> (retval_2 = 0))) (PreH7 : (retval > 0)) (PreH8 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH9 : ((a = 0) -> (retval = 0))) (PreH10 : (1 <= total)) (PreH11 : (total <= 2825761)) (PreH12 : (0 <= index)) (PreH13 : (index < total)) (PreH14 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH15 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH16 : (0 <= score)) (PreH17 : (score <= 100)) (PreH18 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
|--
  “ (1 <= total) ”
  &&  “ (total <= 2825761) ”
  &&  “ (0 <= index) ”
  &&  “ (index < total) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= 68921) ”
  &&  “ (0 <= d) ”
  &&  “ (d <= 40) ”
  &&  “ ((0 < d) -> ((0 <= (index - 1 )) /\ ((index - 1 ) < index))) ”
  &&  “ (retval_3 > retval_2) ”
  &&  “ ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0)))) ”
  &&  “ ((c = 0) -> (retval_3 = 0)) ”
  &&  “ (retval_2 > retval) ”
  &&  “ ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0)))) ”
  &&  “ ((b = 0) -> (retval_2 = 0)) ”
  &&  “ (retval > 0) ”
  &&  “ ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0)))) ”
  &&  “ ((a = 0) -> (retval = 0)) ”
  &&  “ (1 <= total) ”
  &&  “ (total <= 2825761) ”
  &&  “ (0 <= index) ”
  &&  “ (index < total) ”
  &&  “ (TurtleCellShape stride1 stride2 stride3 a b c d ) ”
  &&  “ (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d )) ”
  &&  “ (0 <= score) ”
  &&  “ (score <= 100) ”
  &&  “ (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d ) ”
  &&  (IntArray.full table total values )
.

Definition turtle_cell_partial_solve_wit_8 := turtle_cell_partial_solve_wit_8_pure -> turtle_cell_partial_solve_wit_8_aux.

Definition turtle_cell_partial_solve_wit_9_pure :=
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 > retval_2)) (PreH2 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH3 : ((c = 0) -> (retval_3 = 0))) (PreH4 : (retval_2 > 0)) (PreH5 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH6 : ((b = 0) -> (retval_2 = 0))) (PreH7 : (retval <= 0)) (PreH8 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH9 : ((a = 0) -> (retval = 0))) (PreH10 : (1 <= total)) (PreH11 : (total <= 2825761)) (PreH12 : (0 <= index)) (PreH13 : (index < total)) (PreH14 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH15 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH16 : (0 <= score)) (PreH17 : (score <= 100)) (PreH18 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_3)
  **  ((( &( "best" ) )) # Int  |-> retval_3)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((0 < d) -> ((0 <= (((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - 1 )) /\ ((((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - 1 ) < ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d )))) ”
  &&  “ (d <= 40) ”
  &&  “ (0 <= d) ”
) \/
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (retval_3 <= INT_MAX)) (PreH12 : (score >= INT_MIN)) (PreH13 : (d >= INT_MIN)) (PreH14 : (c >= INT_MIN)) (PreH15 : (b >= INT_MIN)) (PreH16 : (a >= INT_MIN)) (PreH17 : (stride3 >= INT_MIN)) (PreH18 : (stride2 >= INT_MIN)) (PreH19 : (stride1 >= INT_MIN)) (PreH20 : (index >= INT_MIN)) (PreH21 : (total >= INT_MIN)) (PreH22 : (retval_3 >= INT_MIN)) (PreH23 : (retval_3 > retval_2)) (PreH24 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH25 : ((c = 0) -> (retval_3 = 0))) (PreH26 : (retval_2 > 0)) (PreH27 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH28 : ((b = 0) -> (retval_2 = 0))) (PreH29 : (retval <= 0)) (PreH30 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH31 : ((a = 0) -> (retval = 0))) (PreH32 : (1 <= total)) (PreH33 : (total <= 2825761)) (PreH34 : (0 <= index)) (PreH35 : (index < total)) (PreH36 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH37 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH38 : (0 <= score)) (PreH39 : (score <= 100)) (PreH40 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_3)
  **  ((( &( "best" ) )) # Int  |-> retval_3)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (0 <= d) ”
  &&  “ (d <= 40) ”
  &&  “ ((0 < d) -> ((0 <= (((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - 1 )) /\ ((((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - 1 ) < ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d )))) ”
).

Definition turtle_cell_partial_solve_wit_9_pure_split_goal_1 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (retval_3 <= INT_MAX)) (PreH12 : (score >= INT_MIN)) (PreH13 : (d >= INT_MIN)) (PreH14 : (c >= INT_MIN)) (PreH15 : (b >= INT_MIN)) (PreH16 : (a >= INT_MIN)) (PreH17 : (stride3 >= INT_MIN)) (PreH18 : (stride2 >= INT_MIN)) (PreH19 : (stride1 >= INT_MIN)) (PreH20 : (index >= INT_MIN)) (PreH21 : (total >= INT_MIN)) (PreH22 : (retval_3 >= INT_MIN)) (PreH23 : (retval_3 > retval_2)) (PreH24 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH25 : ((c = 0) -> (retval_3 = 0))) (PreH26 : (retval_2 > 0)) (PreH27 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH28 : ((b = 0) -> (retval_2 = 0))) (PreH29 : (retval <= 0)) (PreH30 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH31 : ((a = 0) -> (retval = 0))) (PreH32 : (1 <= total)) (PreH33 : (total <= 2825761)) (PreH34 : (0 <= index)) (PreH35 : (index < total)) (PreH36 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH37 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH38 : (0 <= score)) (PreH39 : (score <= 100)) (PreH40 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_3)
  **  ((( &( "best" ) )) # Int  |-> retval_3)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (0 <= d) ”
.

Definition turtle_cell_partial_solve_wit_9_pure_split_goal_2 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (retval_3 <= INT_MAX)) (PreH12 : (score >= INT_MIN)) (PreH13 : (d >= INT_MIN)) (PreH14 : (c >= INT_MIN)) (PreH15 : (b >= INT_MIN)) (PreH16 : (a >= INT_MIN)) (PreH17 : (stride3 >= INT_MIN)) (PreH18 : (stride2 >= INT_MIN)) (PreH19 : (stride1 >= INT_MIN)) (PreH20 : (index >= INT_MIN)) (PreH21 : (total >= INT_MIN)) (PreH22 : (retval_3 >= INT_MIN)) (PreH23 : (retval_3 > retval_2)) (PreH24 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH25 : ((c = 0) -> (retval_3 = 0))) (PreH26 : (retval_2 > 0)) (PreH27 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH28 : ((b = 0) -> (retval_2 = 0))) (PreH29 : (retval <= 0)) (PreH30 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH31 : ((a = 0) -> (retval = 0))) (PreH32 : (1 <= total)) (PreH33 : (total <= 2825761)) (PreH34 : (0 <= index)) (PreH35 : (index < total)) (PreH36 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH37 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH38 : (0 <= score)) (PreH39 : (score <= 100)) (PreH40 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_3)
  **  ((( &( "best" ) )) # Int  |-> retval_3)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (d <= 40) ”
.

Definition turtle_cell_partial_solve_wit_9_pure_split_goal_3 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (retval_3 <= INT_MAX)) (PreH12 : (score >= INT_MIN)) (PreH13 : (d >= INT_MIN)) (PreH14 : (c >= INT_MIN)) (PreH15 : (b >= INT_MIN)) (PreH16 : (a >= INT_MIN)) (PreH17 : (stride3 >= INT_MIN)) (PreH18 : (stride2 >= INT_MIN)) (PreH19 : (stride1 >= INT_MIN)) (PreH20 : (index >= INT_MIN)) (PreH21 : (total >= INT_MIN)) (PreH22 : (retval_3 >= INT_MIN)) (PreH23 : (retval_3 > retval_2)) (PreH24 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH25 : ((c = 0) -> (retval_3 = 0))) (PreH26 : (retval_2 > 0)) (PreH27 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH28 : ((b = 0) -> (retval_2 = 0))) (PreH29 : (retval <= 0)) (PreH30 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH31 : ((a = 0) -> (retval = 0))) (PreH32 : (1 <= total)) (PreH33 : (total <= 2825761)) (PreH34 : (0 <= index)) (PreH35 : (index < total)) (PreH36 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH37 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH38 : (0 <= score)) (PreH39 : (score <= 100)) (PreH40 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_3)
  **  ((( &( "best" ) )) # Int  |-> retval_3)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((0 < d) -> ((0 <= (((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - 1 )) /\ ((((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - 1 ) < ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d )))) ”
.

Definition turtle_cell_partial_solve_wit_9_aux :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 > retval_2)) (PreH2 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH3 : ((c = 0) -> (retval_3 = 0))) (PreH4 : (retval_2 > 0)) (PreH5 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH6 : ((b = 0) -> (retval_2 = 0))) (PreH7 : (retval <= 0)) (PreH8 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH9 : ((a = 0) -> (retval = 0))) (PreH10 : (1 <= total)) (PreH11 : (total <= 2825761)) (PreH12 : (0 <= index)) (PreH13 : (index < total)) (PreH14 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH15 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH16 : (0 <= score)) (PreH17 : (score <= 100)) (PreH18 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
|--
  “ (1 <= total) ”
  &&  “ (total <= 2825761) ”
  &&  “ (0 <= index) ”
  &&  “ (index < total) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= 68921) ”
  &&  “ (0 <= d) ”
  &&  “ (d <= 40) ”
  &&  “ ((0 < d) -> ((0 <= (index - 1 )) /\ ((index - 1 ) < index))) ”
  &&  “ (retval_3 > retval_2) ”
  &&  “ ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0)))) ”
  &&  “ ((c = 0) -> (retval_3 = 0)) ”
  &&  “ (retval_2 > 0) ”
  &&  “ ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0)))) ”
  &&  “ ((b = 0) -> (retval_2 = 0)) ”
  &&  “ (retval <= 0) ”
  &&  “ ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0)))) ”
  &&  “ ((a = 0) -> (retval = 0)) ”
  &&  “ (1 <= total) ”
  &&  “ (total <= 2825761) ”
  &&  “ (0 <= index) ”
  &&  “ (index < total) ”
  &&  “ (TurtleCellShape stride1 stride2 stride3 a b c d ) ”
  &&  “ (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d )) ”
  &&  “ (0 <= score) ”
  &&  “ (score <= 100) ”
  &&  “ (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d ) ”
  &&  (IntArray.full table total values )
.

Definition turtle_cell_partial_solve_wit_9 := turtle_cell_partial_solve_wit_9_pure -> turtle_cell_partial_solve_wit_9_aux.

Definition turtle_cell_partial_solve_wit_10_pure :=
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 > retval)) (PreH2 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH3 : ((c = 0) -> (retval_3 = 0))) (PreH4 : (retval_2 <= retval)) (PreH5 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH6 : ((b = 0) -> (retval_2 = 0))) (PreH7 : (retval > 0)) (PreH8 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH9 : ((a = 0) -> (retval = 0))) (PreH10 : (1 <= total)) (PreH11 : (total <= 2825761)) (PreH12 : (0 <= index)) (PreH13 : (index < total)) (PreH14 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH15 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH16 : (0 <= score)) (PreH17 : (score <= 100)) (PreH18 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_3)
  **  ((( &( "best" ) )) # Int  |-> retval_3)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((0 < d) -> ((0 <= (((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - 1 )) /\ ((((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - 1 ) < ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d )))) ”
  &&  “ (d <= 40) ”
  &&  “ (0 <= d) ”
) \/
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (retval_3 <= INT_MAX)) (PreH12 : (score >= INT_MIN)) (PreH13 : (d >= INT_MIN)) (PreH14 : (c >= INT_MIN)) (PreH15 : (b >= INT_MIN)) (PreH16 : (a >= INT_MIN)) (PreH17 : (stride3 >= INT_MIN)) (PreH18 : (stride2 >= INT_MIN)) (PreH19 : (stride1 >= INT_MIN)) (PreH20 : (index >= INT_MIN)) (PreH21 : (total >= INT_MIN)) (PreH22 : (retval_3 >= INT_MIN)) (PreH23 : (retval_3 > retval)) (PreH24 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH25 : ((c = 0) -> (retval_3 = 0))) (PreH26 : (retval_2 <= retval)) (PreH27 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH28 : ((b = 0) -> (retval_2 = 0))) (PreH29 : (retval > 0)) (PreH30 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH31 : ((a = 0) -> (retval = 0))) (PreH32 : (1 <= total)) (PreH33 : (total <= 2825761)) (PreH34 : (0 <= index)) (PreH35 : (index < total)) (PreH36 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH37 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH38 : (0 <= score)) (PreH39 : (score <= 100)) (PreH40 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_3)
  **  ((( &( "best" ) )) # Int  |-> retval_3)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (0 <= d) ”
  &&  “ (d <= 40) ”
  &&  “ ((0 < d) -> ((0 <= (((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - 1 )) /\ ((((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - 1 ) < ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d )))) ”
).

Definition turtle_cell_partial_solve_wit_10_pure_split_goal_1 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (retval_3 <= INT_MAX)) (PreH12 : (score >= INT_MIN)) (PreH13 : (d >= INT_MIN)) (PreH14 : (c >= INT_MIN)) (PreH15 : (b >= INT_MIN)) (PreH16 : (a >= INT_MIN)) (PreH17 : (stride3 >= INT_MIN)) (PreH18 : (stride2 >= INT_MIN)) (PreH19 : (stride1 >= INT_MIN)) (PreH20 : (index >= INT_MIN)) (PreH21 : (total >= INT_MIN)) (PreH22 : (retval_3 >= INT_MIN)) (PreH23 : (retval_3 > retval)) (PreH24 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH25 : ((c = 0) -> (retval_3 = 0))) (PreH26 : (retval_2 <= retval)) (PreH27 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH28 : ((b = 0) -> (retval_2 = 0))) (PreH29 : (retval > 0)) (PreH30 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH31 : ((a = 0) -> (retval = 0))) (PreH32 : (1 <= total)) (PreH33 : (total <= 2825761)) (PreH34 : (0 <= index)) (PreH35 : (index < total)) (PreH36 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH37 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH38 : (0 <= score)) (PreH39 : (score <= 100)) (PreH40 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_3)
  **  ((( &( "best" ) )) # Int  |-> retval_3)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (0 <= d) ”
.

Definition turtle_cell_partial_solve_wit_10_pure_split_goal_2 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (retval_3 <= INT_MAX)) (PreH12 : (score >= INT_MIN)) (PreH13 : (d >= INT_MIN)) (PreH14 : (c >= INT_MIN)) (PreH15 : (b >= INT_MIN)) (PreH16 : (a >= INT_MIN)) (PreH17 : (stride3 >= INT_MIN)) (PreH18 : (stride2 >= INT_MIN)) (PreH19 : (stride1 >= INT_MIN)) (PreH20 : (index >= INT_MIN)) (PreH21 : (total >= INT_MIN)) (PreH22 : (retval_3 >= INT_MIN)) (PreH23 : (retval_3 > retval)) (PreH24 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH25 : ((c = 0) -> (retval_3 = 0))) (PreH26 : (retval_2 <= retval)) (PreH27 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH28 : ((b = 0) -> (retval_2 = 0))) (PreH29 : (retval > 0)) (PreH30 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH31 : ((a = 0) -> (retval = 0))) (PreH32 : (1 <= total)) (PreH33 : (total <= 2825761)) (PreH34 : (0 <= index)) (PreH35 : (index < total)) (PreH36 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH37 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH38 : (0 <= score)) (PreH39 : (score <= 100)) (PreH40 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_3)
  **  ((( &( "best" ) )) # Int  |-> retval_3)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (d <= 40) ”
.

Definition turtle_cell_partial_solve_wit_10_pure_split_goal_3 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (retval_3 <= INT_MAX)) (PreH12 : (score >= INT_MIN)) (PreH13 : (d >= INT_MIN)) (PreH14 : (c >= INT_MIN)) (PreH15 : (b >= INT_MIN)) (PreH16 : (a >= INT_MIN)) (PreH17 : (stride3 >= INT_MIN)) (PreH18 : (stride2 >= INT_MIN)) (PreH19 : (stride1 >= INT_MIN)) (PreH20 : (index >= INT_MIN)) (PreH21 : (total >= INT_MIN)) (PreH22 : (retval_3 >= INT_MIN)) (PreH23 : (retval_3 > retval)) (PreH24 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH25 : ((c = 0) -> (retval_3 = 0))) (PreH26 : (retval_2 <= retval)) (PreH27 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH28 : ((b = 0) -> (retval_2 = 0))) (PreH29 : (retval > 0)) (PreH30 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH31 : ((a = 0) -> (retval = 0))) (PreH32 : (1 <= total)) (PreH33 : (total <= 2825761)) (PreH34 : (0 <= index)) (PreH35 : (index < total)) (PreH36 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH37 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH38 : (0 <= score)) (PreH39 : (score <= 100)) (PreH40 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_3)
  **  ((( &( "best" ) )) # Int  |-> retval_3)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((0 < d) -> ((0 <= (((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - 1 )) /\ ((((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - 1 ) < ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d )))) ”
.

Definition turtle_cell_partial_solve_wit_10_aux :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 > retval)) (PreH2 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH3 : ((c = 0) -> (retval_3 = 0))) (PreH4 : (retval_2 <= retval)) (PreH5 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH6 : ((b = 0) -> (retval_2 = 0))) (PreH7 : (retval > 0)) (PreH8 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH9 : ((a = 0) -> (retval = 0))) (PreH10 : (1 <= total)) (PreH11 : (total <= 2825761)) (PreH12 : (0 <= index)) (PreH13 : (index < total)) (PreH14 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH15 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH16 : (0 <= score)) (PreH17 : (score <= 100)) (PreH18 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
|--
  “ (1 <= total) ”
  &&  “ (total <= 2825761) ”
  &&  “ (0 <= index) ”
  &&  “ (index < total) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= 68921) ”
  &&  “ (0 <= d) ”
  &&  “ (d <= 40) ”
  &&  “ ((0 < d) -> ((0 <= (index - 1 )) /\ ((index - 1 ) < index))) ”
  &&  “ (retval_3 > retval) ”
  &&  “ ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0)))) ”
  &&  “ ((c = 0) -> (retval_3 = 0)) ”
  &&  “ (retval_2 <= retval) ”
  &&  “ ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0)))) ”
  &&  “ ((b = 0) -> (retval_2 = 0)) ”
  &&  “ (retval > 0) ”
  &&  “ ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0)))) ”
  &&  “ ((a = 0) -> (retval = 0)) ”
  &&  “ (1 <= total) ”
  &&  “ (total <= 2825761) ”
  &&  “ (0 <= index) ”
  &&  “ (index < total) ”
  &&  “ (TurtleCellShape stride1 stride2 stride3 a b c d ) ”
  &&  “ (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d )) ”
  &&  “ (0 <= score) ”
  &&  “ (score <= 100) ”
  &&  “ (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d ) ”
  &&  (IntArray.full table total values )
.

Definition turtle_cell_partial_solve_wit_10 := turtle_cell_partial_solve_wit_10_pure -> turtle_cell_partial_solve_wit_10_aux.

Definition turtle_cell_partial_solve_wit_11_pure :=
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 > 0)) (PreH2 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH3 : ((c = 0) -> (retval_3 = 0))) (PreH4 : (retval_2 <= 0)) (PreH5 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH6 : ((b = 0) -> (retval_2 = 0))) (PreH7 : (retval <= 0)) (PreH8 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH9 : ((a = 0) -> (retval = 0))) (PreH10 : (1 <= total)) (PreH11 : (total <= 2825761)) (PreH12 : (0 <= index)) (PreH13 : (index < total)) (PreH14 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH15 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH16 : (0 <= score)) (PreH17 : (score <= 100)) (PreH18 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_3)
  **  ((( &( "best" ) )) # Int  |-> retval_3)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((0 < d) -> ((0 <= (((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - 1 )) /\ ((((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - 1 ) < ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d )))) ”
  &&  “ (d <= 40) ”
  &&  “ (0 <= d) ”
) \/
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (retval_3 <= INT_MAX)) (PreH12 : (score >= INT_MIN)) (PreH13 : (d >= INT_MIN)) (PreH14 : (c >= INT_MIN)) (PreH15 : (b >= INT_MIN)) (PreH16 : (a >= INT_MIN)) (PreH17 : (stride3 >= INT_MIN)) (PreH18 : (stride2 >= INT_MIN)) (PreH19 : (stride1 >= INT_MIN)) (PreH20 : (index >= INT_MIN)) (PreH21 : (total >= INT_MIN)) (PreH22 : (retval_3 >= INT_MIN)) (PreH23 : (retval_3 > 0)) (PreH24 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH25 : ((c = 0) -> (retval_3 = 0))) (PreH26 : (retval_2 <= 0)) (PreH27 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH28 : ((b = 0) -> (retval_2 = 0))) (PreH29 : (retval <= 0)) (PreH30 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH31 : ((a = 0) -> (retval = 0))) (PreH32 : (1 <= total)) (PreH33 : (total <= 2825761)) (PreH34 : (0 <= index)) (PreH35 : (index < total)) (PreH36 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH37 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH38 : (0 <= score)) (PreH39 : (score <= 100)) (PreH40 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_3)
  **  ((( &( "best" ) )) # Int  |-> retval_3)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (0 <= d) ”
  &&  “ (d <= 40) ”
  &&  “ ((0 < d) -> ((0 <= (((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - 1 )) /\ ((((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - 1 ) < ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d )))) ”
).

Definition turtle_cell_partial_solve_wit_11_pure_split_goal_1 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (retval_3 <= INT_MAX)) (PreH12 : (score >= INT_MIN)) (PreH13 : (d >= INT_MIN)) (PreH14 : (c >= INT_MIN)) (PreH15 : (b >= INT_MIN)) (PreH16 : (a >= INT_MIN)) (PreH17 : (stride3 >= INT_MIN)) (PreH18 : (stride2 >= INT_MIN)) (PreH19 : (stride1 >= INT_MIN)) (PreH20 : (index >= INT_MIN)) (PreH21 : (total >= INT_MIN)) (PreH22 : (retval_3 >= INT_MIN)) (PreH23 : (retval_3 > 0)) (PreH24 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH25 : ((c = 0) -> (retval_3 = 0))) (PreH26 : (retval_2 <= 0)) (PreH27 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH28 : ((b = 0) -> (retval_2 = 0))) (PreH29 : (retval <= 0)) (PreH30 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH31 : ((a = 0) -> (retval = 0))) (PreH32 : (1 <= total)) (PreH33 : (total <= 2825761)) (PreH34 : (0 <= index)) (PreH35 : (index < total)) (PreH36 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH37 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH38 : (0 <= score)) (PreH39 : (score <= 100)) (PreH40 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_3)
  **  ((( &( "best" ) )) # Int  |-> retval_3)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (0 <= d) ”
.

Definition turtle_cell_partial_solve_wit_11_pure_split_goal_2 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (retval_3 <= INT_MAX)) (PreH12 : (score >= INT_MIN)) (PreH13 : (d >= INT_MIN)) (PreH14 : (c >= INT_MIN)) (PreH15 : (b >= INT_MIN)) (PreH16 : (a >= INT_MIN)) (PreH17 : (stride3 >= INT_MIN)) (PreH18 : (stride2 >= INT_MIN)) (PreH19 : (stride1 >= INT_MIN)) (PreH20 : (index >= INT_MIN)) (PreH21 : (total >= INT_MIN)) (PreH22 : (retval_3 >= INT_MIN)) (PreH23 : (retval_3 > 0)) (PreH24 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH25 : ((c = 0) -> (retval_3 = 0))) (PreH26 : (retval_2 <= 0)) (PreH27 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH28 : ((b = 0) -> (retval_2 = 0))) (PreH29 : (retval <= 0)) (PreH30 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH31 : ((a = 0) -> (retval = 0))) (PreH32 : (1 <= total)) (PreH33 : (total <= 2825761)) (PreH34 : (0 <= index)) (PreH35 : (index < total)) (PreH36 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH37 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH38 : (0 <= score)) (PreH39 : (score <= 100)) (PreH40 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_3)
  **  ((( &( "best" ) )) # Int  |-> retval_3)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (d <= 40) ”
.

Definition turtle_cell_partial_solve_wit_11_pure_split_goal_3 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (retval_3 <= INT_MAX)) (PreH12 : (score >= INT_MIN)) (PreH13 : (d >= INT_MIN)) (PreH14 : (c >= INT_MIN)) (PreH15 : (b >= INT_MIN)) (PreH16 : (a >= INT_MIN)) (PreH17 : (stride3 >= INT_MIN)) (PreH18 : (stride2 >= INT_MIN)) (PreH19 : (stride1 >= INT_MIN)) (PreH20 : (index >= INT_MIN)) (PreH21 : (total >= INT_MIN)) (PreH22 : (retval_3 >= INT_MIN)) (PreH23 : (retval_3 > 0)) (PreH24 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH25 : ((c = 0) -> (retval_3 = 0))) (PreH26 : (retval_2 <= 0)) (PreH27 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH28 : ((b = 0) -> (retval_2 = 0))) (PreH29 : (retval <= 0)) (PreH30 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH31 : ((a = 0) -> (retval = 0))) (PreH32 : (1 <= total)) (PreH33 : (total <= 2825761)) (PreH34 : (0 <= index)) (PreH35 : (index < total)) (PreH36 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH37 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH38 : (0 <= score)) (PreH39 : (score <= 100)) (PreH40 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_3)
  **  ((( &( "best" ) )) # Int  |-> retval_3)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((0 < d) -> ((0 <= (((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - 1 )) /\ ((((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - 1 ) < ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d )))) ”
.

Definition turtle_cell_partial_solve_wit_11_aux :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 > 0)) (PreH2 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH3 : ((c = 0) -> (retval_3 = 0))) (PreH4 : (retval_2 <= 0)) (PreH5 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH6 : ((b = 0) -> (retval_2 = 0))) (PreH7 : (retval <= 0)) (PreH8 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH9 : ((a = 0) -> (retval = 0))) (PreH10 : (1 <= total)) (PreH11 : (total <= 2825761)) (PreH12 : (0 <= index)) (PreH13 : (index < total)) (PreH14 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH15 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH16 : (0 <= score)) (PreH17 : (score <= 100)) (PreH18 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
|--
  “ (1 <= total) ”
  &&  “ (total <= 2825761) ”
  &&  “ (0 <= index) ”
  &&  “ (index < total) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= 68921) ”
  &&  “ (0 <= d) ”
  &&  “ (d <= 40) ”
  &&  “ ((0 < d) -> ((0 <= (index - 1 )) /\ ((index - 1 ) < index))) ”
  &&  “ (retval_3 > 0) ”
  &&  “ ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0)))) ”
  &&  “ ((c = 0) -> (retval_3 = 0)) ”
  &&  “ (retval_2 <= 0) ”
  &&  “ ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0)))) ”
  &&  “ ((b = 0) -> (retval_2 = 0)) ”
  &&  “ (retval <= 0) ”
  &&  “ ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0)))) ”
  &&  “ ((a = 0) -> (retval = 0)) ”
  &&  “ (1 <= total) ”
  &&  “ (total <= 2825761) ”
  &&  “ (0 <= index) ”
  &&  “ (index < total) ”
  &&  “ (TurtleCellShape stride1 stride2 stride3 a b c d ) ”
  &&  “ (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d )) ”
  &&  “ (0 <= score) ”
  &&  “ (score <= 100) ”
  &&  “ (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d ) ”
  &&  (IntArray.full table total values )
.

Definition turtle_cell_partial_solve_wit_11 := turtle_cell_partial_solve_wit_11_pure -> turtle_cell_partial_solve_wit_11_aux.

Definition turtle_cell_partial_solve_wit_12_pure :=
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <= retval_2)) (PreH2 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH3 : ((c = 0) -> (retval_3 = 0))) (PreH4 : (retval_2 > retval)) (PreH5 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH6 : ((b = 0) -> (retval_2 = 0))) (PreH7 : (retval > 0)) (PreH8 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH9 : ((a = 0) -> (retval = 0))) (PreH10 : (1 <= total)) (PreH11 : (total <= 2825761)) (PreH12 : (0 <= index)) (PreH13 : (index < total)) (PreH14 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH15 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH16 : (0 <= score)) (PreH17 : (score <= 100)) (PreH18 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_3)
  **  ((( &( "best" ) )) # Int  |-> retval_2)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((0 < d) -> ((0 <= (((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - 1 )) /\ ((((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - 1 ) < ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d )))) ”
  &&  “ (d <= 40) ”
  &&  “ (0 <= d) ”
) \/
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (retval_2 <= INT_MAX)) (PreH12 : (retval_3 <= INT_MAX)) (PreH13 : (score >= INT_MIN)) (PreH14 : (d >= INT_MIN)) (PreH15 : (c >= INT_MIN)) (PreH16 : (b >= INT_MIN)) (PreH17 : (a >= INT_MIN)) (PreH18 : (stride3 >= INT_MIN)) (PreH19 : (stride2 >= INT_MIN)) (PreH20 : (stride1 >= INT_MIN)) (PreH21 : (index >= INT_MIN)) (PreH22 : (total >= INT_MIN)) (PreH23 : (retval_2 >= INT_MIN)) (PreH24 : (retval_3 >= INT_MIN)) (PreH25 : (retval_3 <= retval_2)) (PreH26 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH27 : ((c = 0) -> (retval_3 = 0))) (PreH28 : (retval_2 > retval)) (PreH29 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH30 : ((b = 0) -> (retval_2 = 0))) (PreH31 : (retval > 0)) (PreH32 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH33 : ((a = 0) -> (retval = 0))) (PreH34 : (1 <= total)) (PreH35 : (total <= 2825761)) (PreH36 : (0 <= index)) (PreH37 : (index < total)) (PreH38 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH39 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH40 : (0 <= score)) (PreH41 : (score <= 100)) (PreH42 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_3)
  **  ((( &( "best" ) )) # Int  |-> retval_2)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (0 <= d) ”
  &&  “ (d <= 40) ”
  &&  “ ((0 < d) -> ((0 <= (((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - 1 )) /\ ((((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - 1 ) < ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d )))) ”
).

Definition turtle_cell_partial_solve_wit_12_pure_split_goal_1 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (retval_2 <= INT_MAX)) (PreH12 : (retval_3 <= INT_MAX)) (PreH13 : (score >= INT_MIN)) (PreH14 : (d >= INT_MIN)) (PreH15 : (c >= INT_MIN)) (PreH16 : (b >= INT_MIN)) (PreH17 : (a >= INT_MIN)) (PreH18 : (stride3 >= INT_MIN)) (PreH19 : (stride2 >= INT_MIN)) (PreH20 : (stride1 >= INT_MIN)) (PreH21 : (index >= INT_MIN)) (PreH22 : (total >= INT_MIN)) (PreH23 : (retval_2 >= INT_MIN)) (PreH24 : (retval_3 >= INT_MIN)) (PreH25 : (retval_3 <= retval_2)) (PreH26 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH27 : ((c = 0) -> (retval_3 = 0))) (PreH28 : (retval_2 > retval)) (PreH29 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH30 : ((b = 0) -> (retval_2 = 0))) (PreH31 : (retval > 0)) (PreH32 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH33 : ((a = 0) -> (retval = 0))) (PreH34 : (1 <= total)) (PreH35 : (total <= 2825761)) (PreH36 : (0 <= index)) (PreH37 : (index < total)) (PreH38 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH39 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH40 : (0 <= score)) (PreH41 : (score <= 100)) (PreH42 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_3)
  **  ((( &( "best" ) )) # Int  |-> retval_2)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (0 <= d) ”
.

Definition turtle_cell_partial_solve_wit_12_pure_split_goal_2 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (retval_2 <= INT_MAX)) (PreH12 : (retval_3 <= INT_MAX)) (PreH13 : (score >= INT_MIN)) (PreH14 : (d >= INT_MIN)) (PreH15 : (c >= INT_MIN)) (PreH16 : (b >= INT_MIN)) (PreH17 : (a >= INT_MIN)) (PreH18 : (stride3 >= INT_MIN)) (PreH19 : (stride2 >= INT_MIN)) (PreH20 : (stride1 >= INT_MIN)) (PreH21 : (index >= INT_MIN)) (PreH22 : (total >= INT_MIN)) (PreH23 : (retval_2 >= INT_MIN)) (PreH24 : (retval_3 >= INT_MIN)) (PreH25 : (retval_3 <= retval_2)) (PreH26 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH27 : ((c = 0) -> (retval_3 = 0))) (PreH28 : (retval_2 > retval)) (PreH29 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH30 : ((b = 0) -> (retval_2 = 0))) (PreH31 : (retval > 0)) (PreH32 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH33 : ((a = 0) -> (retval = 0))) (PreH34 : (1 <= total)) (PreH35 : (total <= 2825761)) (PreH36 : (0 <= index)) (PreH37 : (index < total)) (PreH38 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH39 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH40 : (0 <= score)) (PreH41 : (score <= 100)) (PreH42 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_3)
  **  ((( &( "best" ) )) # Int  |-> retval_2)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (d <= 40) ”
.

Definition turtle_cell_partial_solve_wit_12_pure_split_goal_3 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (retval_2 <= INT_MAX)) (PreH12 : (retval_3 <= INT_MAX)) (PreH13 : (score >= INT_MIN)) (PreH14 : (d >= INT_MIN)) (PreH15 : (c >= INT_MIN)) (PreH16 : (b >= INT_MIN)) (PreH17 : (a >= INT_MIN)) (PreH18 : (stride3 >= INT_MIN)) (PreH19 : (stride2 >= INT_MIN)) (PreH20 : (stride1 >= INT_MIN)) (PreH21 : (index >= INT_MIN)) (PreH22 : (total >= INT_MIN)) (PreH23 : (retval_2 >= INT_MIN)) (PreH24 : (retval_3 >= INT_MIN)) (PreH25 : (retval_3 <= retval_2)) (PreH26 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH27 : ((c = 0) -> (retval_3 = 0))) (PreH28 : (retval_2 > retval)) (PreH29 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH30 : ((b = 0) -> (retval_2 = 0))) (PreH31 : (retval > 0)) (PreH32 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH33 : ((a = 0) -> (retval = 0))) (PreH34 : (1 <= total)) (PreH35 : (total <= 2825761)) (PreH36 : (0 <= index)) (PreH37 : (index < total)) (PreH38 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH39 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH40 : (0 <= score)) (PreH41 : (score <= 100)) (PreH42 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_3)
  **  ((( &( "best" ) )) # Int  |-> retval_2)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((0 < d) -> ((0 <= (((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - 1 )) /\ ((((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - 1 ) < ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d )))) ”
.

Definition turtle_cell_partial_solve_wit_12_aux :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <= retval_2)) (PreH2 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH3 : ((c = 0) -> (retval_3 = 0))) (PreH4 : (retval_2 > retval)) (PreH5 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH6 : ((b = 0) -> (retval_2 = 0))) (PreH7 : (retval > 0)) (PreH8 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH9 : ((a = 0) -> (retval = 0))) (PreH10 : (1 <= total)) (PreH11 : (total <= 2825761)) (PreH12 : (0 <= index)) (PreH13 : (index < total)) (PreH14 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH15 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH16 : (0 <= score)) (PreH17 : (score <= 100)) (PreH18 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
|--
  “ (1 <= total) ”
  &&  “ (total <= 2825761) ”
  &&  “ (0 <= index) ”
  &&  “ (index < total) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= 68921) ”
  &&  “ (0 <= d) ”
  &&  “ (d <= 40) ”
  &&  “ ((0 < d) -> ((0 <= (index - 1 )) /\ ((index - 1 ) < index))) ”
  &&  “ (retval_3 <= retval_2) ”
  &&  “ ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0)))) ”
  &&  “ ((c = 0) -> (retval_3 = 0)) ”
  &&  “ (retval_2 > retval) ”
  &&  “ ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0)))) ”
  &&  “ ((b = 0) -> (retval_2 = 0)) ”
  &&  “ (retval > 0) ”
  &&  “ ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0)))) ”
  &&  “ ((a = 0) -> (retval = 0)) ”
  &&  “ (1 <= total) ”
  &&  “ (total <= 2825761) ”
  &&  “ (0 <= index) ”
  &&  “ (index < total) ”
  &&  “ (TurtleCellShape stride1 stride2 stride3 a b c d ) ”
  &&  “ (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d )) ”
  &&  “ (0 <= score) ”
  &&  “ (score <= 100) ”
  &&  “ (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d ) ”
  &&  (IntArray.full table total values )
.

Definition turtle_cell_partial_solve_wit_12 := turtle_cell_partial_solve_wit_12_pure -> turtle_cell_partial_solve_wit_12_aux.

Definition turtle_cell_partial_solve_wit_13_pure :=
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <= retval_2)) (PreH2 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH3 : ((c = 0) -> (retval_3 = 0))) (PreH4 : (retval_2 > 0)) (PreH5 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH6 : ((b = 0) -> (retval_2 = 0))) (PreH7 : (retval <= 0)) (PreH8 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH9 : ((a = 0) -> (retval = 0))) (PreH10 : (1 <= total)) (PreH11 : (total <= 2825761)) (PreH12 : (0 <= index)) (PreH13 : (index < total)) (PreH14 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH15 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH16 : (0 <= score)) (PreH17 : (score <= 100)) (PreH18 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_3)
  **  ((( &( "best" ) )) # Int  |-> retval_2)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((0 < d) -> ((0 <= (((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - 1 )) /\ ((((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - 1 ) < ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d )))) ”
  &&  “ (d <= 40) ”
  &&  “ (0 <= d) ”
) \/
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (retval_2 <= INT_MAX)) (PreH12 : (retval_3 <= INT_MAX)) (PreH13 : (score >= INT_MIN)) (PreH14 : (d >= INT_MIN)) (PreH15 : (c >= INT_MIN)) (PreH16 : (b >= INT_MIN)) (PreH17 : (a >= INT_MIN)) (PreH18 : (stride3 >= INT_MIN)) (PreH19 : (stride2 >= INT_MIN)) (PreH20 : (stride1 >= INT_MIN)) (PreH21 : (index >= INT_MIN)) (PreH22 : (total >= INT_MIN)) (PreH23 : (retval_2 >= INT_MIN)) (PreH24 : (retval_3 >= INT_MIN)) (PreH25 : (retval_3 <= retval_2)) (PreH26 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH27 : ((c = 0) -> (retval_3 = 0))) (PreH28 : (retval_2 > 0)) (PreH29 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH30 : ((b = 0) -> (retval_2 = 0))) (PreH31 : (retval <= 0)) (PreH32 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH33 : ((a = 0) -> (retval = 0))) (PreH34 : (1 <= total)) (PreH35 : (total <= 2825761)) (PreH36 : (0 <= index)) (PreH37 : (index < total)) (PreH38 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH39 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH40 : (0 <= score)) (PreH41 : (score <= 100)) (PreH42 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_3)
  **  ((( &( "best" ) )) # Int  |-> retval_2)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (0 <= d) ”
  &&  “ (d <= 40) ”
  &&  “ ((0 < d) -> ((0 <= (((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - 1 )) /\ ((((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - 1 ) < ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d )))) ”
).

Definition turtle_cell_partial_solve_wit_13_pure_split_goal_1 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (retval_2 <= INT_MAX)) (PreH12 : (retval_3 <= INT_MAX)) (PreH13 : (score >= INT_MIN)) (PreH14 : (d >= INT_MIN)) (PreH15 : (c >= INT_MIN)) (PreH16 : (b >= INT_MIN)) (PreH17 : (a >= INT_MIN)) (PreH18 : (stride3 >= INT_MIN)) (PreH19 : (stride2 >= INT_MIN)) (PreH20 : (stride1 >= INT_MIN)) (PreH21 : (index >= INT_MIN)) (PreH22 : (total >= INT_MIN)) (PreH23 : (retval_2 >= INT_MIN)) (PreH24 : (retval_3 >= INT_MIN)) (PreH25 : (retval_3 <= retval_2)) (PreH26 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH27 : ((c = 0) -> (retval_3 = 0))) (PreH28 : (retval_2 > 0)) (PreH29 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH30 : ((b = 0) -> (retval_2 = 0))) (PreH31 : (retval <= 0)) (PreH32 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH33 : ((a = 0) -> (retval = 0))) (PreH34 : (1 <= total)) (PreH35 : (total <= 2825761)) (PreH36 : (0 <= index)) (PreH37 : (index < total)) (PreH38 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH39 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH40 : (0 <= score)) (PreH41 : (score <= 100)) (PreH42 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_3)
  **  ((( &( "best" ) )) # Int  |-> retval_2)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (0 <= d) ”
.

Definition turtle_cell_partial_solve_wit_13_pure_split_goal_2 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (retval_2 <= INT_MAX)) (PreH12 : (retval_3 <= INT_MAX)) (PreH13 : (score >= INT_MIN)) (PreH14 : (d >= INT_MIN)) (PreH15 : (c >= INT_MIN)) (PreH16 : (b >= INT_MIN)) (PreH17 : (a >= INT_MIN)) (PreH18 : (stride3 >= INT_MIN)) (PreH19 : (stride2 >= INT_MIN)) (PreH20 : (stride1 >= INT_MIN)) (PreH21 : (index >= INT_MIN)) (PreH22 : (total >= INT_MIN)) (PreH23 : (retval_2 >= INT_MIN)) (PreH24 : (retval_3 >= INT_MIN)) (PreH25 : (retval_3 <= retval_2)) (PreH26 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH27 : ((c = 0) -> (retval_3 = 0))) (PreH28 : (retval_2 > 0)) (PreH29 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH30 : ((b = 0) -> (retval_2 = 0))) (PreH31 : (retval <= 0)) (PreH32 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH33 : ((a = 0) -> (retval = 0))) (PreH34 : (1 <= total)) (PreH35 : (total <= 2825761)) (PreH36 : (0 <= index)) (PreH37 : (index < total)) (PreH38 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH39 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH40 : (0 <= score)) (PreH41 : (score <= 100)) (PreH42 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_3)
  **  ((( &( "best" ) )) # Int  |-> retval_2)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (d <= 40) ”
.

Definition turtle_cell_partial_solve_wit_13_pure_split_goal_3 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (retval_2 <= INT_MAX)) (PreH12 : (retval_3 <= INT_MAX)) (PreH13 : (score >= INT_MIN)) (PreH14 : (d >= INT_MIN)) (PreH15 : (c >= INT_MIN)) (PreH16 : (b >= INT_MIN)) (PreH17 : (a >= INT_MIN)) (PreH18 : (stride3 >= INT_MIN)) (PreH19 : (stride2 >= INT_MIN)) (PreH20 : (stride1 >= INT_MIN)) (PreH21 : (index >= INT_MIN)) (PreH22 : (total >= INT_MIN)) (PreH23 : (retval_2 >= INT_MIN)) (PreH24 : (retval_3 >= INT_MIN)) (PreH25 : (retval_3 <= retval_2)) (PreH26 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH27 : ((c = 0) -> (retval_3 = 0))) (PreH28 : (retval_2 > 0)) (PreH29 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH30 : ((b = 0) -> (retval_2 = 0))) (PreH31 : (retval <= 0)) (PreH32 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH33 : ((a = 0) -> (retval = 0))) (PreH34 : (1 <= total)) (PreH35 : (total <= 2825761)) (PreH36 : (0 <= index)) (PreH37 : (index < total)) (PreH38 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH39 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH40 : (0 <= score)) (PreH41 : (score <= 100)) (PreH42 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_3)
  **  ((( &( "best" ) )) # Int  |-> retval_2)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((0 < d) -> ((0 <= (((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - 1 )) /\ ((((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - 1 ) < ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d )))) ”
.

Definition turtle_cell_partial_solve_wit_13_aux :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <= retval_2)) (PreH2 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH3 : ((c = 0) -> (retval_3 = 0))) (PreH4 : (retval_2 > 0)) (PreH5 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH6 : ((b = 0) -> (retval_2 = 0))) (PreH7 : (retval <= 0)) (PreH8 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH9 : ((a = 0) -> (retval = 0))) (PreH10 : (1 <= total)) (PreH11 : (total <= 2825761)) (PreH12 : (0 <= index)) (PreH13 : (index < total)) (PreH14 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH15 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH16 : (0 <= score)) (PreH17 : (score <= 100)) (PreH18 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
|--
  “ (1 <= total) ”
  &&  “ (total <= 2825761) ”
  &&  “ (0 <= index) ”
  &&  “ (index < total) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= 68921) ”
  &&  “ (0 <= d) ”
  &&  “ (d <= 40) ”
  &&  “ ((0 < d) -> ((0 <= (index - 1 )) /\ ((index - 1 ) < index))) ”
  &&  “ (retval_3 <= retval_2) ”
  &&  “ ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0)))) ”
  &&  “ ((c = 0) -> (retval_3 = 0)) ”
  &&  “ (retval_2 > 0) ”
  &&  “ ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0)))) ”
  &&  “ ((b = 0) -> (retval_2 = 0)) ”
  &&  “ (retval <= 0) ”
  &&  “ ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0)))) ”
  &&  “ ((a = 0) -> (retval = 0)) ”
  &&  “ (1 <= total) ”
  &&  “ (total <= 2825761) ”
  &&  “ (0 <= index) ”
  &&  “ (index < total) ”
  &&  “ (TurtleCellShape stride1 stride2 stride3 a b c d ) ”
  &&  “ (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d )) ”
  &&  “ (0 <= score) ”
  &&  “ (score <= 100) ”
  &&  “ (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d ) ”
  &&  (IntArray.full table total values )
.

Definition turtle_cell_partial_solve_wit_13 := turtle_cell_partial_solve_wit_13_pure -> turtle_cell_partial_solve_wit_13_aux.

Definition turtle_cell_partial_solve_wit_14_pure :=
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <= retval)) (PreH2 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH3 : ((c = 0) -> (retval_3 = 0))) (PreH4 : (retval_2 <= retval)) (PreH5 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH6 : ((b = 0) -> (retval_2 = 0))) (PreH7 : (retval > 0)) (PreH8 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH9 : ((a = 0) -> (retval = 0))) (PreH10 : (1 <= total)) (PreH11 : (total <= 2825761)) (PreH12 : (0 <= index)) (PreH13 : (index < total)) (PreH14 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH15 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH16 : (0 <= score)) (PreH17 : (score <= 100)) (PreH18 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_3)
  **  ((( &( "best" ) )) # Int  |-> retval)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((0 < d) -> ((0 <= (((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - 1 )) /\ ((((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - 1 ) < ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d )))) ”
  &&  “ (d <= 40) ”
  &&  “ (0 <= d) ”
) \/
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (retval <= INT_MAX)) (PreH12 : (retval_3 <= INT_MAX)) (PreH13 : (score >= INT_MIN)) (PreH14 : (d >= INT_MIN)) (PreH15 : (c >= INT_MIN)) (PreH16 : (b >= INT_MIN)) (PreH17 : (a >= INT_MIN)) (PreH18 : (stride3 >= INT_MIN)) (PreH19 : (stride2 >= INT_MIN)) (PreH20 : (stride1 >= INT_MIN)) (PreH21 : (index >= INT_MIN)) (PreH22 : (total >= INT_MIN)) (PreH23 : (retval >= INT_MIN)) (PreH24 : (retval_3 >= INT_MIN)) (PreH25 : (retval_3 <= retval)) (PreH26 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH27 : ((c = 0) -> (retval_3 = 0))) (PreH28 : (retval_2 <= retval)) (PreH29 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH30 : ((b = 0) -> (retval_2 = 0))) (PreH31 : (retval > 0)) (PreH32 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH33 : ((a = 0) -> (retval = 0))) (PreH34 : (1 <= total)) (PreH35 : (total <= 2825761)) (PreH36 : (0 <= index)) (PreH37 : (index < total)) (PreH38 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH39 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH40 : (0 <= score)) (PreH41 : (score <= 100)) (PreH42 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_3)
  **  ((( &( "best" ) )) # Int  |-> retval)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (0 <= d) ”
  &&  “ (d <= 40) ”
  &&  “ ((0 < d) -> ((0 <= (((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - 1 )) /\ ((((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - 1 ) < ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d )))) ”
).

Definition turtle_cell_partial_solve_wit_14_pure_split_goal_1 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (retval <= INT_MAX)) (PreH12 : (retval_3 <= INT_MAX)) (PreH13 : (score >= INT_MIN)) (PreH14 : (d >= INT_MIN)) (PreH15 : (c >= INT_MIN)) (PreH16 : (b >= INT_MIN)) (PreH17 : (a >= INT_MIN)) (PreH18 : (stride3 >= INT_MIN)) (PreH19 : (stride2 >= INT_MIN)) (PreH20 : (stride1 >= INT_MIN)) (PreH21 : (index >= INT_MIN)) (PreH22 : (total >= INT_MIN)) (PreH23 : (retval >= INT_MIN)) (PreH24 : (retval_3 >= INT_MIN)) (PreH25 : (retval_3 <= retval)) (PreH26 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH27 : ((c = 0) -> (retval_3 = 0))) (PreH28 : (retval_2 <= retval)) (PreH29 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH30 : ((b = 0) -> (retval_2 = 0))) (PreH31 : (retval > 0)) (PreH32 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH33 : ((a = 0) -> (retval = 0))) (PreH34 : (1 <= total)) (PreH35 : (total <= 2825761)) (PreH36 : (0 <= index)) (PreH37 : (index < total)) (PreH38 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH39 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH40 : (0 <= score)) (PreH41 : (score <= 100)) (PreH42 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_3)
  **  ((( &( "best" ) )) # Int  |-> retval)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (0 <= d) ”
.

Definition turtle_cell_partial_solve_wit_14_pure_split_goal_2 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (retval <= INT_MAX)) (PreH12 : (retval_3 <= INT_MAX)) (PreH13 : (score >= INT_MIN)) (PreH14 : (d >= INT_MIN)) (PreH15 : (c >= INT_MIN)) (PreH16 : (b >= INT_MIN)) (PreH17 : (a >= INT_MIN)) (PreH18 : (stride3 >= INT_MIN)) (PreH19 : (stride2 >= INT_MIN)) (PreH20 : (stride1 >= INT_MIN)) (PreH21 : (index >= INT_MIN)) (PreH22 : (total >= INT_MIN)) (PreH23 : (retval >= INT_MIN)) (PreH24 : (retval_3 >= INT_MIN)) (PreH25 : (retval_3 <= retval)) (PreH26 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH27 : ((c = 0) -> (retval_3 = 0))) (PreH28 : (retval_2 <= retval)) (PreH29 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH30 : ((b = 0) -> (retval_2 = 0))) (PreH31 : (retval > 0)) (PreH32 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH33 : ((a = 0) -> (retval = 0))) (PreH34 : (1 <= total)) (PreH35 : (total <= 2825761)) (PreH36 : (0 <= index)) (PreH37 : (index < total)) (PreH38 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH39 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH40 : (0 <= score)) (PreH41 : (score <= 100)) (PreH42 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_3)
  **  ((( &( "best" ) )) # Int  |-> retval)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (d <= 40) ”
.

Definition turtle_cell_partial_solve_wit_14_pure_split_goal_3 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (retval <= INT_MAX)) (PreH12 : (retval_3 <= INT_MAX)) (PreH13 : (score >= INT_MIN)) (PreH14 : (d >= INT_MIN)) (PreH15 : (c >= INT_MIN)) (PreH16 : (b >= INT_MIN)) (PreH17 : (a >= INT_MIN)) (PreH18 : (stride3 >= INT_MIN)) (PreH19 : (stride2 >= INT_MIN)) (PreH20 : (stride1 >= INT_MIN)) (PreH21 : (index >= INT_MIN)) (PreH22 : (total >= INT_MIN)) (PreH23 : (retval >= INT_MIN)) (PreH24 : (retval_3 >= INT_MIN)) (PreH25 : (retval_3 <= retval)) (PreH26 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH27 : ((c = 0) -> (retval_3 = 0))) (PreH28 : (retval_2 <= retval)) (PreH29 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH30 : ((b = 0) -> (retval_2 = 0))) (PreH31 : (retval > 0)) (PreH32 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH33 : ((a = 0) -> (retval = 0))) (PreH34 : (1 <= total)) (PreH35 : (total <= 2825761)) (PreH36 : (0 <= index)) (PreH37 : (index < total)) (PreH38 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH39 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH40 : (0 <= score)) (PreH41 : (score <= 100)) (PreH42 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_3)
  **  ((( &( "best" ) )) # Int  |-> retval)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((0 < d) -> ((0 <= (((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - 1 )) /\ ((((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - 1 ) < ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d )))) ”
.

Definition turtle_cell_partial_solve_wit_14_aux :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <= retval)) (PreH2 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH3 : ((c = 0) -> (retval_3 = 0))) (PreH4 : (retval_2 <= retval)) (PreH5 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH6 : ((b = 0) -> (retval_2 = 0))) (PreH7 : (retval > 0)) (PreH8 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH9 : ((a = 0) -> (retval = 0))) (PreH10 : (1 <= total)) (PreH11 : (total <= 2825761)) (PreH12 : (0 <= index)) (PreH13 : (index < total)) (PreH14 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH15 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH16 : (0 <= score)) (PreH17 : (score <= 100)) (PreH18 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
|--
  “ (1 <= total) ”
  &&  “ (total <= 2825761) ”
  &&  “ (0 <= index) ”
  &&  “ (index < total) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= 68921) ”
  &&  “ (0 <= d) ”
  &&  “ (d <= 40) ”
  &&  “ ((0 < d) -> ((0 <= (index - 1 )) /\ ((index - 1 ) < index))) ”
  &&  “ (retval_3 <= retval) ”
  &&  “ ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0)))) ”
  &&  “ ((c = 0) -> (retval_3 = 0)) ”
  &&  “ (retval_2 <= retval) ”
  &&  “ ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0)))) ”
  &&  “ ((b = 0) -> (retval_2 = 0)) ”
  &&  “ (retval > 0) ”
  &&  “ ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0)))) ”
  &&  “ ((a = 0) -> (retval = 0)) ”
  &&  “ (1 <= total) ”
  &&  “ (total <= 2825761) ”
  &&  “ (0 <= index) ”
  &&  “ (index < total) ”
  &&  “ (TurtleCellShape stride1 stride2 stride3 a b c d ) ”
  &&  “ (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d )) ”
  &&  “ (0 <= score) ”
  &&  “ (score <= 100) ”
  &&  “ (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d ) ”
  &&  (IntArray.full table total values )
.

Definition turtle_cell_partial_solve_wit_14 := turtle_cell_partial_solve_wit_14_pure -> turtle_cell_partial_solve_wit_14_aux.

Definition turtle_cell_partial_solve_wit_15_pure :=
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <= 0)) (PreH2 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH3 : ((c = 0) -> (retval_3 = 0))) (PreH4 : (retval_2 <= 0)) (PreH5 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH6 : ((b = 0) -> (retval_2 = 0))) (PreH7 : (retval <= 0)) (PreH8 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH9 : ((a = 0) -> (retval = 0))) (PreH10 : (1 <= total)) (PreH11 : (total <= 2825761)) (PreH12 : (0 <= index)) (PreH13 : (index < total)) (PreH14 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH15 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH16 : (0 <= score)) (PreH17 : (score <= 100)) (PreH18 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_3)
  **  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((0 < d) -> ((0 <= (((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - 1 )) /\ ((((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - 1 ) < ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d )))) ”
  &&  “ (d <= 40) ”
  &&  “ (0 <= d) ”
) \/
(
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (0 <= INT_MAX)) (PreH12 : (retval_3 <= INT_MAX)) (PreH13 : (score >= INT_MIN)) (PreH14 : (d >= INT_MIN)) (PreH15 : (c >= INT_MIN)) (PreH16 : (b >= INT_MIN)) (PreH17 : (a >= INT_MIN)) (PreH18 : (stride3 >= INT_MIN)) (PreH19 : (stride2 >= INT_MIN)) (PreH20 : (stride1 >= INT_MIN)) (PreH21 : (index >= INT_MIN)) (PreH22 : (total >= INT_MIN)) (PreH23 : (0 >= INT_MIN)) (PreH24 : (retval_3 >= INT_MIN)) (PreH25 : (retval_3 <= 0)) (PreH26 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH27 : ((c = 0) -> (retval_3 = 0))) (PreH28 : (retval_2 <= 0)) (PreH29 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH30 : ((b = 0) -> (retval_2 = 0))) (PreH31 : (retval <= 0)) (PreH32 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH33 : ((a = 0) -> (retval = 0))) (PreH34 : (1 <= total)) (PreH35 : (total <= 2825761)) (PreH36 : (0 <= index)) (PreH37 : (index < total)) (PreH38 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH39 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH40 : (0 <= score)) (PreH41 : (score <= 100)) (PreH42 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_3)
  **  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (0 <= d) ”
  &&  “ (d <= 40) ”
  &&  “ ((0 < d) -> ((0 <= (((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - 1 )) /\ ((((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - 1 ) < ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d )))) ”
).

Definition turtle_cell_partial_solve_wit_15_pure_split_goal_1 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (0 <= INT_MAX)) (PreH12 : (retval_3 <= INT_MAX)) (PreH13 : (score >= INT_MIN)) (PreH14 : (d >= INT_MIN)) (PreH15 : (c >= INT_MIN)) (PreH16 : (b >= INT_MIN)) (PreH17 : (a >= INT_MIN)) (PreH18 : (stride3 >= INT_MIN)) (PreH19 : (stride2 >= INT_MIN)) (PreH20 : (stride1 >= INT_MIN)) (PreH21 : (index >= INT_MIN)) (PreH22 : (total >= INT_MIN)) (PreH23 : (0 >= INT_MIN)) (PreH24 : (retval_3 >= INT_MIN)) (PreH25 : (retval_3 <= 0)) (PreH26 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH27 : ((c = 0) -> (retval_3 = 0))) (PreH28 : (retval_2 <= 0)) (PreH29 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH30 : ((b = 0) -> (retval_2 = 0))) (PreH31 : (retval <= 0)) (PreH32 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH33 : ((a = 0) -> (retval = 0))) (PreH34 : (1 <= total)) (PreH35 : (total <= 2825761)) (PreH36 : (0 <= index)) (PreH37 : (index < total)) (PreH38 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH39 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH40 : (0 <= score)) (PreH41 : (score <= 100)) (PreH42 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_3)
  **  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (0 <= d) ”
.

Definition turtle_cell_partial_solve_wit_15_pure_split_goal_2 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (0 <= INT_MAX)) (PreH12 : (retval_3 <= INT_MAX)) (PreH13 : (score >= INT_MIN)) (PreH14 : (d >= INT_MIN)) (PreH15 : (c >= INT_MIN)) (PreH16 : (b >= INT_MIN)) (PreH17 : (a >= INT_MIN)) (PreH18 : (stride3 >= INT_MIN)) (PreH19 : (stride2 >= INT_MIN)) (PreH20 : (stride1 >= INT_MIN)) (PreH21 : (index >= INT_MIN)) (PreH22 : (total >= INT_MIN)) (PreH23 : (0 >= INT_MIN)) (PreH24 : (retval_3 >= INT_MIN)) (PreH25 : (retval_3 <= 0)) (PreH26 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH27 : ((c = 0) -> (retval_3 = 0))) (PreH28 : (retval_2 <= 0)) (PreH29 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH30 : ((b = 0) -> (retval_2 = 0))) (PreH31 : (retval <= 0)) (PreH32 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH33 : ((a = 0) -> (retval = 0))) (PreH34 : (1 <= total)) (PreH35 : (total <= 2825761)) (PreH36 : (0 <= index)) (PreH37 : (index < total)) (PreH38 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH39 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH40 : (0 <= score)) (PreH41 : (score <= 100)) (PreH42 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_3)
  **  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (d <= 40) ”
.

Definition turtle_cell_partial_solve_wit_15_pure_split_goal_3 :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (score <= INT_MAX)) (PreH2 : (d <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (a <= INT_MAX)) (PreH6 : (stride3 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride1 <= INT_MAX)) (PreH9 : (index <= INT_MAX)) (PreH10 : (total <= INT_MAX)) (PreH11 : (0 <= INT_MAX)) (PreH12 : (retval_3 <= INT_MAX)) (PreH13 : (score >= INT_MIN)) (PreH14 : (d >= INT_MIN)) (PreH15 : (c >= INT_MIN)) (PreH16 : (b >= INT_MIN)) (PreH17 : (a >= INT_MIN)) (PreH18 : (stride3 >= INT_MIN)) (PreH19 : (stride2 >= INT_MIN)) (PreH20 : (stride1 >= INT_MIN)) (PreH21 : (index >= INT_MIN)) (PreH22 : (total >= INT_MIN)) (PreH23 : (0 >= INT_MIN)) (PreH24 : (retval_3 >= INT_MIN)) (PreH25 : (retval_3 <= 0)) (PreH26 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH27 : ((c = 0) -> (retval_3 = 0))) (PreH28 : (retval_2 <= 0)) (PreH29 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH30 : ((b = 0) -> (retval_2 = 0))) (PreH31 : (retval <= 0)) (PreH32 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH33 : ((a = 0) -> (retval = 0))) (PreH34 : (1 <= total)) (PreH35 : (total <= 2825761)) (PreH36 : (0 <= index)) (PreH37 : (index < total)) (PreH38 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH39 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH40 : (0 <= score)) (PreH41 : (score <= 100)) (PreH42 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
  **  ((( &( "candidate" ) )) # Int  |-> retval_3)
  **  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((0 < d) -> ((0 <= (((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - 1 )) /\ ((((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ) - 1 ) < ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d )))) ”
.

Definition turtle_cell_partial_solve_wit_15_aux :=
forall (values: (@list Z)) (table: Z) (total: Z) (index: Z) (stride1: Z) (stride2: Z) (stride3: Z) (a: Z) (b: Z) (c: Z) (d: Z) (score: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <= 0)) (PreH2 : ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0))))) (PreH3 : ((c = 0) -> (retval_3 = 0))) (PreH4 : (retval_2 <= 0)) (PreH5 : ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0))))) (PreH6 : ((b = 0) -> (retval_2 = 0))) (PreH7 : (retval <= 0)) (PreH8 : ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0))))) (PreH9 : ((a = 0) -> (retval = 0))) (PreH10 : (1 <= total)) (PreH11 : (total <= 2825761)) (PreH12 : (0 <= index)) (PreH13 : (index < total)) (PreH14 : (TurtleCellShape stride1 stride2 stride3 a b c d )) (PreH15 : (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d ))) (PreH16 : (0 <= score)) (PreH17 : (score <= 100)) (PreH18 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )),
  (IntArray.full table total values )
|--
  “ (1 <= total) ”
  &&  “ (total <= 2825761) ”
  &&  “ (0 <= index) ”
  &&  “ (index < total) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= 68921) ”
  &&  “ (0 <= d) ”
  &&  “ (d <= 40) ”
  &&  “ ((0 < d) -> ((0 <= (index - 1 )) /\ ((index - 1 ) < index))) ”
  &&  “ (retval_3 <= 0) ”
  &&  “ ((0 < c) -> (retval_3 = ((@Znth Z) ((index - stride3 )) (values) (0)))) ”
  &&  “ ((c = 0) -> (retval_3 = 0)) ”
  &&  “ (retval_2 <= 0) ”
  &&  “ ((0 < b) -> (retval_2 = ((@Znth Z) ((index - stride2 )) (values) (0)))) ”
  &&  “ ((b = 0) -> (retval_2 = 0)) ”
  &&  “ (retval <= 0) ”
  &&  “ ((0 < a) -> (retval = ((@Znth Z) ((index - stride1 )) (values) (0)))) ”
  &&  “ ((a = 0) -> (retval = 0)) ”
  &&  “ (1 <= total) ”
  &&  “ (total <= 2825761) ”
  &&  “ (0 <= index) ”
  &&  “ (index < total) ”
  &&  “ (TurtleCellShape stride1 stride2 stride3 a b c d ) ”
  &&  “ (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d )) ”
  &&  “ (0 <= score) ”
  &&  “ (score <= 100) ”
  &&  “ (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d ) ”
  &&  (IntArray.full table total values )
.

Definition turtle_cell_partial_solve_wit_15 := turtle_cell_partial_solve_wit_15_pure -> turtle_cell_partial_solve_wit_15_aux.

(*----- Function turtle_chess -----*)

Definition turtle_chess_safety_wit_1 :=
(
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z)  (PreH1 : (TurtleInstance board_l n c1 c2 c3 c4 )),
  ((( &( "stride3" ) )) # Int  |->_)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  (IntArray.full board n board_l )
  **  (IntArray.undef_full table ((c1 + 1 ) * ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ) ) )
|--
  “ ((c4 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (c4 + 1 )) ”
) \/
(
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z)  (PreH1 : (TurtleInstance board_l n c1 c2 c3 c4 )),
  ((( &( "stride3" ) )) # Int  |->_)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  (IntArray.full board n board_l )
  **  (IntArray.undef_full table ((c1 + 1 ) * ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ) ) )
|--
  “ ((c4 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (c4 + 1 )) ”
).

Definition turtle_chess_safety_wit_1_split_goal_1 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z)  (PreH1 : (TurtleInstance board_l n c1 c2 c3 c4 )),
  ((( &( "stride3" ) )) # Int  |->_)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  (IntArray.full board n board_l )
  **  (IntArray.undef_full table ((c1 + 1 ) * ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ) ) )
|--
  “ ((c4 + 1 ) <= INT_MAX) ”
.

Definition turtle_chess_safety_wit_1_split_goal_2 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z)  (PreH1 : (TurtleInstance board_l n c1 c2 c3 c4 )),
  ((( &( "stride3" ) )) # Int  |->_)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  (IntArray.full board n board_l )
  **  (IntArray.undef_full table ((c1 + 1 ) * ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ) ) )
|--
  “ ((INT_MIN) <= (c4 + 1 )) ”
.

Definition turtle_chess_safety_wit_2 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z)  (PreH1 : (TurtleInstance board_l n c1 c2 c3 c4 )),
  ((( &( "stride3" ) )) # Int  |->_)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  (IntArray.full board n board_l )
  **  (IntArray.undef_full table ((c1 + 1 ) * ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ) ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition turtle_chess_safety_wit_3 :=
(
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z)  (PreH1 : (TurtleInstance board_l n c1 c2 c3 c4 )),
  ((( &( "stride2" ) )) # Int  |->_)
  **  ((( &( "stride3" ) )) # Int  |-> (c4 + 1 ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  (IntArray.full board n board_l )
  **  (IntArray.undef_full table ((c1 + 1 ) * ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ) ) )
|--
  “ (((c3 + 1 ) * (c4 + 1 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((c3 + 1 ) * (c4 + 1 ) )) ”
) \/
(
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z)  (PreH1 : (TurtleInstance board_l n c1 c2 c3 c4 )),
  ((( &( "stride2" ) )) # Int  |->_)
  **  ((( &( "stride3" ) )) # Int  |-> (c4 + 1 ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  (IntArray.full board n board_l )
  **  (IntArray.undef_full table ((c1 + 1 ) * ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ) ) )
|--
  “ (((c3 + 1 ) * (c4 + 1 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((c3 + 1 ) * (c4 + 1 ) )) ”
).

Definition turtle_chess_safety_wit_3_split_goal_1 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z)  (PreH1 : (TurtleInstance board_l n c1 c2 c3 c4 )),
  ((( &( "stride2" ) )) # Int  |->_)
  **  ((( &( "stride3" ) )) # Int  |-> (c4 + 1 ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  (IntArray.full board n board_l )
  **  (IntArray.undef_full table ((c1 + 1 ) * ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ) ) )
|--
  “ (((c3 + 1 ) * (c4 + 1 ) ) <= INT_MAX) ”
.

Definition turtle_chess_safety_wit_3_split_goal_2 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z)  (PreH1 : (TurtleInstance board_l n c1 c2 c3 c4 )),
  ((( &( "stride2" ) )) # Int  |->_)
  **  ((( &( "stride3" ) )) # Int  |-> (c4 + 1 ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  (IntArray.full board n board_l )
  **  (IntArray.undef_full table ((c1 + 1 ) * ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ) ) )
|--
  “ ((INT_MIN) <= ((c3 + 1 ) * (c4 + 1 ) )) ”
.

Definition turtle_chess_safety_wit_4 :=
(
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z)  (PreH1 : (TurtleInstance board_l n c1 c2 c3 c4 )),
  ((( &( "stride2" ) )) # Int  |->_)
  **  ((( &( "stride3" ) )) # Int  |-> (c4 + 1 ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  (IntArray.full board n board_l )
  **  (IntArray.undef_full table ((c1 + 1 ) * ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ) ) )
|--
  “ ((c3 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (c3 + 1 )) ”
) \/
(
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z)  (PreH1 : (TurtleInstance board_l n c1 c2 c3 c4 )),
  ((( &( "stride2" ) )) # Int  |->_)
  **  ((( &( "stride3" ) )) # Int  |-> (c4 + 1 ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  (IntArray.full board n board_l )
  **  (IntArray.undef_full table ((c1 + 1 ) * ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ) ) )
|--
  “ ((c3 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (c3 + 1 )) ”
).

Definition turtle_chess_safety_wit_4_split_goal_1 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z)  (PreH1 : (TurtleInstance board_l n c1 c2 c3 c4 )),
  ((( &( "stride2" ) )) # Int  |->_)
  **  ((( &( "stride3" ) )) # Int  |-> (c4 + 1 ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  (IntArray.full board n board_l )
  **  (IntArray.undef_full table ((c1 + 1 ) * ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ) ) )
|--
  “ ((c3 + 1 ) <= INT_MAX) ”
.

Definition turtle_chess_safety_wit_4_split_goal_2 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z)  (PreH1 : (TurtleInstance board_l n c1 c2 c3 c4 )),
  ((( &( "stride2" ) )) # Int  |->_)
  **  ((( &( "stride3" ) )) # Int  |-> (c4 + 1 ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  (IntArray.full board n board_l )
  **  (IntArray.undef_full table ((c1 + 1 ) * ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ) ) )
|--
  “ ((INT_MIN) <= (c3 + 1 )) ”
.

Definition turtle_chess_safety_wit_5 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z)  (PreH1 : (TurtleInstance board_l n c1 c2 c3 c4 )),
  ((( &( "stride2" ) )) # Int  |->_)
  **  ((( &( "stride3" ) )) # Int  |-> (c4 + 1 ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  (IntArray.full board n board_l )
  **  (IntArray.undef_full table ((c1 + 1 ) * ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ) ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition turtle_chess_safety_wit_6 :=
(
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z)  (PreH1 : (TurtleInstance board_l n c1 c2 c3 c4 )),
  ((( &( "stride1" ) )) # Int  |->_)
  **  ((( &( "stride2" ) )) # Int  |-> ((c3 + 1 ) * (c4 + 1 ) ))
  **  ((( &( "stride3" ) )) # Int  |-> (c4 + 1 ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  (IntArray.full board n board_l )
  **  (IntArray.undef_full table ((c1 + 1 ) * ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ) ) )
|--
  “ (((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) )) ”
) \/
(
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z)  (PreH1 : (TurtleInstance board_l n c1 c2 c3 c4 )),
  ((( &( "stride1" ) )) # Int  |->_)
  **  ((( &( "stride2" ) )) # Int  |-> ((c3 + 1 ) * (c4 + 1 ) ))
  **  ((( &( "stride3" ) )) # Int  |-> (c4 + 1 ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  (IntArray.full board n board_l )
  **  (IntArray.undef_full table ((c1 + 1 ) * ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ) ) )
|--
  “ (((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) )) ”
).

Definition turtle_chess_safety_wit_6_split_goal_1 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z)  (PreH1 : (TurtleInstance board_l n c1 c2 c3 c4 )),
  ((( &( "stride1" ) )) # Int  |->_)
  **  ((( &( "stride2" ) )) # Int  |-> ((c3 + 1 ) * (c4 + 1 ) ))
  **  ((( &( "stride3" ) )) # Int  |-> (c4 + 1 ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  (IntArray.full board n board_l )
  **  (IntArray.undef_full table ((c1 + 1 ) * ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ) ) )
|--
  “ (((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ) <= INT_MAX) ”
.

Definition turtle_chess_safety_wit_6_split_goal_2 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z)  (PreH1 : (TurtleInstance board_l n c1 c2 c3 c4 )),
  ((( &( "stride1" ) )) # Int  |->_)
  **  ((( &( "stride2" ) )) # Int  |-> ((c3 + 1 ) * (c4 + 1 ) ))
  **  ((( &( "stride3" ) )) # Int  |-> (c4 + 1 ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  (IntArray.full board n board_l )
  **  (IntArray.undef_full table ((c1 + 1 ) * ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ) ) )
|--
  “ ((INT_MIN) <= ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) )) ”
.

Definition turtle_chess_safety_wit_7 :=
(
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z)  (PreH1 : (TurtleInstance board_l n c1 c2 c3 c4 )),
  ((( &( "stride1" ) )) # Int  |->_)
  **  ((( &( "stride2" ) )) # Int  |-> ((c3 + 1 ) * (c4 + 1 ) ))
  **  ((( &( "stride3" ) )) # Int  |-> (c4 + 1 ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  (IntArray.full board n board_l )
  **  (IntArray.undef_full table ((c1 + 1 ) * ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ) ) )
|--
  “ ((c2 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (c2 + 1 )) ”
) \/
(
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z)  (PreH1 : (TurtleInstance board_l n c1 c2 c3 c4 )),
  ((( &( "stride1" ) )) # Int  |->_)
  **  ((( &( "stride2" ) )) # Int  |-> ((c3 + 1 ) * (c4 + 1 ) ))
  **  ((( &( "stride3" ) )) # Int  |-> (c4 + 1 ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  (IntArray.full board n board_l )
  **  (IntArray.undef_full table ((c1 + 1 ) * ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ) ) )
|--
  “ ((c2 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (c2 + 1 )) ”
).

Definition turtle_chess_safety_wit_7_split_goal_1 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z)  (PreH1 : (TurtleInstance board_l n c1 c2 c3 c4 )),
  ((( &( "stride1" ) )) # Int  |->_)
  **  ((( &( "stride2" ) )) # Int  |-> ((c3 + 1 ) * (c4 + 1 ) ))
  **  ((( &( "stride3" ) )) # Int  |-> (c4 + 1 ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  (IntArray.full board n board_l )
  **  (IntArray.undef_full table ((c1 + 1 ) * ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ) ) )
|--
  “ ((c2 + 1 ) <= INT_MAX) ”
.

Definition turtle_chess_safety_wit_7_split_goal_2 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z)  (PreH1 : (TurtleInstance board_l n c1 c2 c3 c4 )),
  ((( &( "stride1" ) )) # Int  |->_)
  **  ((( &( "stride2" ) )) # Int  |-> ((c3 + 1 ) * (c4 + 1 ) ))
  **  ((( &( "stride3" ) )) # Int  |-> (c4 + 1 ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  (IntArray.full board n board_l )
  **  (IntArray.undef_full table ((c1 + 1 ) * ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ) ) )
|--
  “ ((INT_MIN) <= (c2 + 1 )) ”
.

Definition turtle_chess_safety_wit_8 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z)  (PreH1 : (TurtleInstance board_l n c1 c2 c3 c4 )),
  ((( &( "stride1" ) )) # Int  |->_)
  **  ((( &( "stride2" ) )) # Int  |-> ((c3 + 1 ) * (c4 + 1 ) ))
  **  ((( &( "stride3" ) )) # Int  |-> (c4 + 1 ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  (IntArray.full board n board_l )
  **  (IntArray.undef_full table ((c1 + 1 ) * ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ) ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition turtle_chess_safety_wit_9 :=
(
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z)  (PreH1 : (TurtleInstance board_l n c1 c2 c3 c4 )),
  ((( &( "total" ) )) # Int  |->_)
  **  ((( &( "stride1" ) )) # Int  |-> ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ))
  **  ((( &( "stride2" ) )) # Int  |-> ((c3 + 1 ) * (c4 + 1 ) ))
  **  ((( &( "stride3" ) )) # Int  |-> (c4 + 1 ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  (IntArray.full board n board_l )
  **  (IntArray.undef_full table ((c1 + 1 ) * ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ) ) )
|--
  “ (((c1 + 1 ) * ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((c1 + 1 ) * ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ) )) ”
) \/
(
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z)  (PreH1 : (TurtleInstance board_l n c1 c2 c3 c4 )),
  ((( &( "total" ) )) # Int  |->_)
  **  ((( &( "stride1" ) )) # Int  |-> ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ))
  **  ((( &( "stride2" ) )) # Int  |-> ((c3 + 1 ) * (c4 + 1 ) ))
  **  ((( &( "stride3" ) )) # Int  |-> (c4 + 1 ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  (IntArray.full board n board_l )
  **  (IntArray.undef_full table ((c1 + 1 ) * ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ) ) )
|--
  “ (((c1 + 1 ) * ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((c1 + 1 ) * ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ) )) ”
).

Definition turtle_chess_safety_wit_9_split_goal_1 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z)  (PreH1 : (TurtleInstance board_l n c1 c2 c3 c4 )),
  ((( &( "total" ) )) # Int  |->_)
  **  ((( &( "stride1" ) )) # Int  |-> ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ))
  **  ((( &( "stride2" ) )) # Int  |-> ((c3 + 1 ) * (c4 + 1 ) ))
  **  ((( &( "stride3" ) )) # Int  |-> (c4 + 1 ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  (IntArray.full board n board_l )
  **  (IntArray.undef_full table ((c1 + 1 ) * ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ) ) )
|--
  “ (((c1 + 1 ) * ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ) ) <= INT_MAX) ”
.

Definition turtle_chess_safety_wit_9_split_goal_2 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z)  (PreH1 : (TurtleInstance board_l n c1 c2 c3 c4 )),
  ((( &( "total" ) )) # Int  |->_)
  **  ((( &( "stride1" ) )) # Int  |-> ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ))
  **  ((( &( "stride2" ) )) # Int  |-> ((c3 + 1 ) * (c4 + 1 ) ))
  **  ((( &( "stride3" ) )) # Int  |-> (c4 + 1 ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  (IntArray.full board n board_l )
  **  (IntArray.undef_full table ((c1 + 1 ) * ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ) ) )
|--
  “ ((INT_MIN) <= ((c1 + 1 ) * ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ) )) ”
.

Definition turtle_chess_safety_wit_10 :=
(
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z)  (PreH1 : (TurtleInstance board_l n c1 c2 c3 c4 )),
  ((( &( "total" ) )) # Int  |->_)
  **  ((( &( "stride1" ) )) # Int  |-> ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ))
  **  ((( &( "stride2" ) )) # Int  |-> ((c3 + 1 ) * (c4 + 1 ) ))
  **  ((( &( "stride3" ) )) # Int  |-> (c4 + 1 ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  (IntArray.full board n board_l )
  **  (IntArray.undef_full table ((c1 + 1 ) * ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ) ) )
|--
  “ ((c1 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (c1 + 1 )) ”
) \/
(
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z)  (PreH1 : (TurtleInstance board_l n c1 c2 c3 c4 )),
  ((( &( "total" ) )) # Int  |->_)
  **  ((( &( "stride1" ) )) # Int  |-> ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ))
  **  ((( &( "stride2" ) )) # Int  |-> ((c3 + 1 ) * (c4 + 1 ) ))
  **  ((( &( "stride3" ) )) # Int  |-> (c4 + 1 ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  (IntArray.full board n board_l )
  **  (IntArray.undef_full table ((c1 + 1 ) * ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ) ) )
|--
  “ ((c1 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (c1 + 1 )) ”
).

Definition turtle_chess_safety_wit_10_split_goal_1 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z)  (PreH1 : (TurtleInstance board_l n c1 c2 c3 c4 )),
  ((( &( "total" ) )) # Int  |->_)
  **  ((( &( "stride1" ) )) # Int  |-> ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ))
  **  ((( &( "stride2" ) )) # Int  |-> ((c3 + 1 ) * (c4 + 1 ) ))
  **  ((( &( "stride3" ) )) # Int  |-> (c4 + 1 ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  (IntArray.full board n board_l )
  **  (IntArray.undef_full table ((c1 + 1 ) * ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ) ) )
|--
  “ ((c1 + 1 ) <= INT_MAX) ”
.

Definition turtle_chess_safety_wit_10_split_goal_2 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z)  (PreH1 : (TurtleInstance board_l n c1 c2 c3 c4 )),
  ((( &( "total" ) )) # Int  |->_)
  **  ((( &( "stride1" ) )) # Int  |-> ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ))
  **  ((( &( "stride2" ) )) # Int  |-> ((c3 + 1 ) * (c4 + 1 ) ))
  **  ((( &( "stride3" ) )) # Int  |-> (c4 + 1 ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  (IntArray.full board n board_l )
  **  (IntArray.undef_full table ((c1 + 1 ) * ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ) ) )
|--
  “ ((INT_MIN) <= (c1 + 1 )) ”
.

Definition turtle_chess_safety_wit_11 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z)  (PreH1 : (TurtleInstance board_l n c1 c2 c3 c4 )),
  ((( &( "total" ) )) # Int  |->_)
  **  ((( &( "stride1" ) )) # Int  |-> ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ))
  **  ((( &( "stride2" ) )) # Int  |-> ((c3 + 1 ) * (c4 + 1 ) ))
  **  ((( &( "stride3" ) )) # Int  |-> (c4 + 1 ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  (IntArray.full board n board_l )
  **  (IntArray.undef_full table ((c1 + 1 ) * ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ) ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition turtle_chess_safety_wit_12 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z)  (PreH1 : (TurtleInstance board_l n c1 c2 c3 c4 )),
  ((( &( "index" ) )) # Int  |->_)
  **  ((( &( "total" ) )) # Int  |-> ((c1 + 1 ) * ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ) ))
  **  ((( &( "stride1" ) )) # Int  |-> ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ))
  **  ((( &( "stride2" ) )) # Int  |-> ((c3 + 1 ) * (c4 + 1 ) ))
  **  ((( &( "stride3" ) )) # Int  |-> (c4 + 1 ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  (IntArray.full board n board_l )
  **  (IntArray.undef_full table ((c1 + 1 ) * ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ) ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition turtle_chess_safety_wit_13 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z)  (PreH1 : (index < total)) (PreH2 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH3 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH4 : (1 <= total)) (PreH5 : (total <= 2825761)) (PreH6 : (0 <= index)) (PreH7 : (index <= total)),
  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  (IntArray.full board n board_l )
  **  (IntArray.seg table 0 index values )
  **  (IntArray.undef_seg table index total )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition turtle_chess_safety_wit_14 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z)  (PreH1 : (index < total)) (PreH2 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH3 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH4 : (1 <= total)) (PreH5 : (total <= 2825761)) (PreH6 : (0 <= index)) (PreH7 : (index <= total)),
  (IntArray.seg table 0 (index + 1 ) ((@app Z) (values) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg table (index + 1 ) total )
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  (IntArray.full board n board_l )
|--
  “ ((index + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (index + 1 )) ”
.

Definition turtle_chess_safety_wit_15 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z)  (PreH1 : (index < total)) (PreH2 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH3 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH4 : (1 <= total)) (PreH5 : (total <= 2825761)) (PreH6 : (0 <= index)) (PreH7 : (index <= total)),
  (IntArray.seg table 0 (index + 1 ) ((@app Z) (values) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg table (index + 1 ) total )
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  (IntArray.full board n board_l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition turtle_chess_safety_wit_16 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z)  (PreH1 : (index >= total)) (PreH2 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH3 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH4 : (1 <= total)) (PreH5 : (total <= 2825761)) (PreH6 : (0 <= index)) (PreH7 : (index <= total)),
  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  (IntArray.full board n board_l )
  **  (IntArray.seg table 0 index values )
  **  (IntArray.undef_seg table index total )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition turtle_chess_safety_wit_17 :=
(
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z)  (PreH1 : (index < total)) (PreH2 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH3 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH4 : (1 <= total)) (PreH5 : (total <= 2825761)) (PreH6 : (0 <= index)) (PreH7 : (index <= total)) (PreH8 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "a" ) )) # Int  |->_)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  (IntArray.full board n board_l )
  **  (IntArray.full table total values )
|--
  “ ((index <> (INT_MIN)) \/ (stride1 <> (-1))) ”
  &&  “ (stride1 <> 0) ”
) \/
(
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z)  (PreH1 : (index < total)) (PreH2 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH3 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH4 : (1 <= total)) (PreH5 : (total <= 2825761)) (PreH6 : (0 <= index)) (PreH7 : (index <= total)) (PreH8 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "a" ) )) # Int  |->_)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  (IntArray.full board n board_l )
  **  (IntArray.full table total values )
|--
  “ ((index <> (INT_MIN)) \/ (stride1 <> (-1))) ”
  &&  “ (stride1 <> 0) ”
).

Definition turtle_chess_safety_wit_17_split_goal_1 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z)  (PreH1 : (index < total)) (PreH2 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH3 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH4 : (1 <= total)) (PreH5 : (total <= 2825761)) (PreH6 : (0 <= index)) (PreH7 : (index <= total)) (PreH8 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "a" ) )) # Int  |->_)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  (IntArray.full board n board_l )
  **  (IntArray.full table total values )
|--
  “ ((index <> (INT_MIN)) \/ (stride1 <> (-1))) ”
.

Definition turtle_chess_safety_wit_17_split_goal_2 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z)  (PreH1 : (index < total)) (PreH2 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH3 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH4 : (1 <= total)) (PreH5 : (total <= 2825761)) (PreH6 : (0 <= index)) (PreH7 : (index <= total)) (PreH8 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "a" ) )) # Int  |->_)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  (IntArray.full board n board_l )
  **  (IntArray.full table total values )
|--
  “ (stride1 <> 0) ”
.

Definition turtle_chess_safety_wit_18 :=
(
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z)  (PreH1 : (index < total)) (PreH2 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH3 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH4 : (1 <= total)) (PreH5 : (total <= 2825761)) (PreH6 : (0 <= index)) (PreH7 : (index <= total)) (PreH8 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> (index ÷ stride1 ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  (IntArray.full board n board_l )
  **  (IntArray.full table total values )
|--
  “ (((index ÷ stride2 ) <> (INT_MIN)) \/ ((c2 + 1 ) <> (-1))) ”
  &&  “ ((c2 + 1 ) <> 0) ”
) \/
(
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z)  (PreH1 : (index < total)) (PreH2 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH3 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH4 : (1 <= total)) (PreH5 : (total <= 2825761)) (PreH6 : (0 <= index)) (PreH7 : (index <= total)) (PreH8 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> (index ÷ stride1 ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  (IntArray.full board n board_l )
  **  (IntArray.full table total values )
|--
  “ (((index ÷ stride2 ) <> (INT_MIN)) \/ ((c2 + 1 ) <> (-1))) ”
  &&  “ ((c2 + 1 ) <> 0) ”
).

Definition turtle_chess_safety_wit_18_split_goal_1 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z)  (PreH1 : (index < total)) (PreH2 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH3 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH4 : (1 <= total)) (PreH5 : (total <= 2825761)) (PreH6 : (0 <= index)) (PreH7 : (index <= total)) (PreH8 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> (index ÷ stride1 ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  (IntArray.full board n board_l )
  **  (IntArray.full table total values )
|--
  “ (((index ÷ stride2 ) <> (INT_MIN)) \/ ((c2 + 1 ) <> (-1))) ”
.

Definition turtle_chess_safety_wit_18_split_goal_2 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z)  (PreH1 : (index < total)) (PreH2 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH3 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH4 : (1 <= total)) (PreH5 : (total <= 2825761)) (PreH6 : (0 <= index)) (PreH7 : (index <= total)) (PreH8 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> (index ÷ stride1 ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  (IntArray.full board n board_l )
  **  (IntArray.full table total values )
|--
  “ ((c2 + 1 ) <> 0) ”
.

Definition turtle_chess_safety_wit_19 :=
(
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z)  (PreH1 : (index < total)) (PreH2 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH3 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH4 : (1 <= total)) (PreH5 : (total <= 2825761)) (PreH6 : (0 <= index)) (PreH7 : (index <= total)) (PreH8 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> (index ÷ stride1 ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  (IntArray.full board n board_l )
  **  (IntArray.full table total values )
|--
  “ ((c2 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (c2 + 1 )) ”
) \/
(
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z)  (PreH1 : (index < total)) (PreH2 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH3 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH4 : (1 <= total)) (PreH5 : (total <= 2825761)) (PreH6 : (0 <= index)) (PreH7 : (index <= total)) (PreH8 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> (index ÷ stride1 ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  (IntArray.full board n board_l )
  **  (IntArray.full table total values )
|--
  “ ((c2 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (c2 + 1 )) ”
).

Definition turtle_chess_safety_wit_19_split_goal_1 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z)  (PreH1 : (index < total)) (PreH2 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH3 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH4 : (1 <= total)) (PreH5 : (total <= 2825761)) (PreH6 : (0 <= index)) (PreH7 : (index <= total)) (PreH8 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> (index ÷ stride1 ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  (IntArray.full board n board_l )
  **  (IntArray.full table total values )
|--
  “ ((c2 + 1 ) <= INT_MAX) ”
.

Definition turtle_chess_safety_wit_19_split_goal_2 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z)  (PreH1 : (index < total)) (PreH2 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH3 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH4 : (1 <= total)) (PreH5 : (total <= 2825761)) (PreH6 : (0 <= index)) (PreH7 : (index <= total)) (PreH8 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> (index ÷ stride1 ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  (IntArray.full board n board_l )
  **  (IntArray.full table total values )
|--
  “ ((INT_MIN) <= (c2 + 1 )) ”
.

Definition turtle_chess_safety_wit_20 :=
(
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z)  (PreH1 : (index < total)) (PreH2 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH3 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH4 : (1 <= total)) (PreH5 : (total <= 2825761)) (PreH6 : (0 <= index)) (PreH7 : (index <= total)) (PreH8 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> (index ÷ stride1 ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  (IntArray.full board n board_l )
  **  (IntArray.full table total values )
|--
  “ ((index <> (INT_MIN)) \/ (stride2 <> (-1))) ”
  &&  “ (stride2 <> 0) ”
) \/
(
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z)  (PreH1 : (index < total)) (PreH2 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH3 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH4 : (1 <= total)) (PreH5 : (total <= 2825761)) (PreH6 : (0 <= index)) (PreH7 : (index <= total)) (PreH8 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> (index ÷ stride1 ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  (IntArray.full board n board_l )
  **  (IntArray.full table total values )
|--
  “ ((index <> (INT_MIN)) \/ (stride2 <> (-1))) ”
  &&  “ (stride2 <> 0) ”
).

Definition turtle_chess_safety_wit_20_split_goal_1 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z)  (PreH1 : (index < total)) (PreH2 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH3 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH4 : (1 <= total)) (PreH5 : (total <= 2825761)) (PreH6 : (0 <= index)) (PreH7 : (index <= total)) (PreH8 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> (index ÷ stride1 ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  (IntArray.full board n board_l )
  **  (IntArray.full table total values )
|--
  “ ((index <> (INT_MIN)) \/ (stride2 <> (-1))) ”
.

Definition turtle_chess_safety_wit_20_split_goal_2 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z)  (PreH1 : (index < total)) (PreH2 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH3 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH4 : (1 <= total)) (PreH5 : (total <= 2825761)) (PreH6 : (0 <= index)) (PreH7 : (index <= total)) (PreH8 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> (index ÷ stride1 ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  (IntArray.full board n board_l )
  **  (IntArray.full table total values )
|--
  “ (stride2 <> 0) ”
.

Definition turtle_chess_safety_wit_21 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z)  (PreH1 : (index < total)) (PreH2 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH3 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH4 : (1 <= total)) (PreH5 : (total <= 2825761)) (PreH6 : (0 <= index)) (PreH7 : (index <= total)) (PreH8 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> (index ÷ stride1 ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  (IntArray.full board n board_l )
  **  (IntArray.full table total values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition turtle_chess_safety_wit_22 :=
(
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z)  (PreH1 : (index < total)) (PreH2 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH3 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH4 : (1 <= total)) (PreH5 : (total <= 2825761)) (PreH6 : (0 <= index)) (PreH7 : (index <= total)) (PreH8 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "b" ) )) # Int  |-> ((index ÷ stride2 ) % ( (c2 + 1 ) ) ))
  **  ((( &( "a" ) )) # Int  |-> (index ÷ stride1 ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  (IntArray.full board n board_l )
  **  (IntArray.full table total values )
|--
  “ (((index ÷ stride3 ) <> (INT_MIN)) \/ ((c3 + 1 ) <> (-1))) ”
  &&  “ ((c3 + 1 ) <> 0) ”
) \/
(
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z)  (PreH1 : (index < total)) (PreH2 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH3 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH4 : (1 <= total)) (PreH5 : (total <= 2825761)) (PreH6 : (0 <= index)) (PreH7 : (index <= total)) (PreH8 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "b" ) )) # Int  |-> ((index ÷ stride2 ) % ( (c2 + 1 ) ) ))
  **  ((( &( "a" ) )) # Int  |-> (index ÷ stride1 ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  (IntArray.full board n board_l )
  **  (IntArray.full table total values )
|--
  “ (((index ÷ stride3 ) <> (INT_MIN)) \/ ((c3 + 1 ) <> (-1))) ”
  &&  “ ((c3 + 1 ) <> 0) ”
).

Definition turtle_chess_safety_wit_22_split_goal_1 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z)  (PreH1 : (index < total)) (PreH2 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH3 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH4 : (1 <= total)) (PreH5 : (total <= 2825761)) (PreH6 : (0 <= index)) (PreH7 : (index <= total)) (PreH8 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "b" ) )) # Int  |-> ((index ÷ stride2 ) % ( (c2 + 1 ) ) ))
  **  ((( &( "a" ) )) # Int  |-> (index ÷ stride1 ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  (IntArray.full board n board_l )
  **  (IntArray.full table total values )
|--
  “ (((index ÷ stride3 ) <> (INT_MIN)) \/ ((c3 + 1 ) <> (-1))) ”
.

Definition turtle_chess_safety_wit_22_split_goal_2 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z)  (PreH1 : (index < total)) (PreH2 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH3 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH4 : (1 <= total)) (PreH5 : (total <= 2825761)) (PreH6 : (0 <= index)) (PreH7 : (index <= total)) (PreH8 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "b" ) )) # Int  |-> ((index ÷ stride2 ) % ( (c2 + 1 ) ) ))
  **  ((( &( "a" ) )) # Int  |-> (index ÷ stride1 ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  (IntArray.full board n board_l )
  **  (IntArray.full table total values )
|--
  “ ((c3 + 1 ) <> 0) ”
.

Definition turtle_chess_safety_wit_23 :=
(
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z)  (PreH1 : (index < total)) (PreH2 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH3 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH4 : (1 <= total)) (PreH5 : (total <= 2825761)) (PreH6 : (0 <= index)) (PreH7 : (index <= total)) (PreH8 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "b" ) )) # Int  |-> ((index ÷ stride2 ) % ( (c2 + 1 ) ) ))
  **  ((( &( "a" ) )) # Int  |-> (index ÷ stride1 ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  (IntArray.full board n board_l )
  **  (IntArray.full table total values )
|--
  “ ((c3 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (c3 + 1 )) ”
) \/
(
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z)  (PreH1 : (index < total)) (PreH2 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH3 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH4 : (1 <= total)) (PreH5 : (total <= 2825761)) (PreH6 : (0 <= index)) (PreH7 : (index <= total)) (PreH8 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "b" ) )) # Int  |-> ((index ÷ stride2 ) % ( (c2 + 1 ) ) ))
  **  ((( &( "a" ) )) # Int  |-> (index ÷ stride1 ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  (IntArray.full board n board_l )
  **  (IntArray.full table total values )
|--
  “ ((c3 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (c3 + 1 )) ”
).

Definition turtle_chess_safety_wit_23_split_goal_1 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z)  (PreH1 : (index < total)) (PreH2 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH3 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH4 : (1 <= total)) (PreH5 : (total <= 2825761)) (PreH6 : (0 <= index)) (PreH7 : (index <= total)) (PreH8 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "b" ) )) # Int  |-> ((index ÷ stride2 ) % ( (c2 + 1 ) ) ))
  **  ((( &( "a" ) )) # Int  |-> (index ÷ stride1 ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  (IntArray.full board n board_l )
  **  (IntArray.full table total values )
|--
  “ ((c3 + 1 ) <= INT_MAX) ”
.

Definition turtle_chess_safety_wit_23_split_goal_2 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z)  (PreH1 : (index < total)) (PreH2 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH3 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH4 : (1 <= total)) (PreH5 : (total <= 2825761)) (PreH6 : (0 <= index)) (PreH7 : (index <= total)) (PreH8 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "b" ) )) # Int  |-> ((index ÷ stride2 ) % ( (c2 + 1 ) ) ))
  **  ((( &( "a" ) )) # Int  |-> (index ÷ stride1 ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  (IntArray.full board n board_l )
  **  (IntArray.full table total values )
|--
  “ ((INT_MIN) <= (c3 + 1 )) ”
.

Definition turtle_chess_safety_wit_24 :=
(
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z)  (PreH1 : (index < total)) (PreH2 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH3 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH4 : (1 <= total)) (PreH5 : (total <= 2825761)) (PreH6 : (0 <= index)) (PreH7 : (index <= total)) (PreH8 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "b" ) )) # Int  |-> ((index ÷ stride2 ) % ( (c2 + 1 ) ) ))
  **  ((( &( "a" ) )) # Int  |-> (index ÷ stride1 ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  (IntArray.full board n board_l )
  **  (IntArray.full table total values )
|--
  “ ((index <> (INT_MIN)) \/ (stride3 <> (-1))) ”
  &&  “ (stride3 <> 0) ”
) \/
(
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z)  (PreH1 : (index < total)) (PreH2 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH3 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH4 : (1 <= total)) (PreH5 : (total <= 2825761)) (PreH6 : (0 <= index)) (PreH7 : (index <= total)) (PreH8 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "b" ) )) # Int  |-> ((index ÷ stride2 ) % ( (c2 + 1 ) ) ))
  **  ((( &( "a" ) )) # Int  |-> (index ÷ stride1 ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  (IntArray.full board n board_l )
  **  (IntArray.full table total values )
|--
  “ ((index <> (INT_MIN)) \/ (stride3 <> (-1))) ”
  &&  “ (stride3 <> 0) ”
).

Definition turtle_chess_safety_wit_24_split_goal_1 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z)  (PreH1 : (index < total)) (PreH2 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH3 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH4 : (1 <= total)) (PreH5 : (total <= 2825761)) (PreH6 : (0 <= index)) (PreH7 : (index <= total)) (PreH8 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "b" ) )) # Int  |-> ((index ÷ stride2 ) % ( (c2 + 1 ) ) ))
  **  ((( &( "a" ) )) # Int  |-> (index ÷ stride1 ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  (IntArray.full board n board_l )
  **  (IntArray.full table total values )
|--
  “ ((index <> (INT_MIN)) \/ (stride3 <> (-1))) ”
.

Definition turtle_chess_safety_wit_24_split_goal_2 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z)  (PreH1 : (index < total)) (PreH2 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH3 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH4 : (1 <= total)) (PreH5 : (total <= 2825761)) (PreH6 : (0 <= index)) (PreH7 : (index <= total)) (PreH8 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "b" ) )) # Int  |-> ((index ÷ stride2 ) % ( (c2 + 1 ) ) ))
  **  ((( &( "a" ) )) # Int  |-> (index ÷ stride1 ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  (IntArray.full board n board_l )
  **  (IntArray.full table total values )
|--
  “ (stride3 <> 0) ”
.

Definition turtle_chess_safety_wit_25 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z)  (PreH1 : (index < total)) (PreH2 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH3 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH4 : (1 <= total)) (PreH5 : (total <= 2825761)) (PreH6 : (0 <= index)) (PreH7 : (index <= total)) (PreH8 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "b" ) )) # Int  |-> ((index ÷ stride2 ) % ( (c2 + 1 ) ) ))
  **  ((( &( "a" ) )) # Int  |-> (index ÷ stride1 ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  (IntArray.full board n board_l )
  **  (IntArray.full table total values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition turtle_chess_safety_wit_26 :=
(
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z)  (PreH1 : (index < total)) (PreH2 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH3 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH4 : (1 <= total)) (PreH5 : (total <= 2825761)) (PreH6 : (0 <= index)) (PreH7 : (index <= total)) (PreH8 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "d" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Int  |-> ((index ÷ stride3 ) % ( (c3 + 1 ) ) ))
  **  ((( &( "b" ) )) # Int  |-> ((index ÷ stride2 ) % ( (c2 + 1 ) ) ))
  **  ((( &( "a" ) )) # Int  |-> (index ÷ stride1 ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  (IntArray.full board n board_l )
  **  (IntArray.full table total values )
|--
  “ ((index <> (INT_MIN)) \/ (stride3 <> (-1))) ”
  &&  “ (stride3 <> 0) ”
) \/
(
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z)  (PreH1 : (index < total)) (PreH2 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH3 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH4 : (1 <= total)) (PreH5 : (total <= 2825761)) (PreH6 : (0 <= index)) (PreH7 : (index <= total)) (PreH8 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "d" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Int  |-> ((index ÷ stride3 ) % ( (c3 + 1 ) ) ))
  **  ((( &( "b" ) )) # Int  |-> ((index ÷ stride2 ) % ( (c2 + 1 ) ) ))
  **  ((( &( "a" ) )) # Int  |-> (index ÷ stride1 ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  (IntArray.full board n board_l )
  **  (IntArray.full table total values )
|--
  “ ((index <> (INT_MIN)) \/ (stride3 <> (-1))) ”
  &&  “ (stride3 <> 0) ”
).

Definition turtle_chess_safety_wit_26_split_goal_1 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z)  (PreH1 : (index < total)) (PreH2 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH3 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH4 : (1 <= total)) (PreH5 : (total <= 2825761)) (PreH6 : (0 <= index)) (PreH7 : (index <= total)) (PreH8 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "d" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Int  |-> ((index ÷ stride3 ) % ( (c3 + 1 ) ) ))
  **  ((( &( "b" ) )) # Int  |-> ((index ÷ stride2 ) % ( (c2 + 1 ) ) ))
  **  ((( &( "a" ) )) # Int  |-> (index ÷ stride1 ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  (IntArray.full board n board_l )
  **  (IntArray.full table total values )
|--
  “ ((index <> (INT_MIN)) \/ (stride3 <> (-1))) ”
.

Definition turtle_chess_safety_wit_26_split_goal_2 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z)  (PreH1 : (index < total)) (PreH2 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH3 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH4 : (1 <= total)) (PreH5 : (total <= 2825761)) (PreH6 : (0 <= index)) (PreH7 : (index <= total)) (PreH8 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "d" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Int  |-> ((index ÷ stride3 ) % ( (c3 + 1 ) ) ))
  **  ((( &( "b" ) )) # Int  |-> ((index ÷ stride2 ) % ( (c2 + 1 ) ) ))
  **  ((( &( "a" ) )) # Int  |-> (index ÷ stride1 ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  (IntArray.full board n board_l )
  **  (IntArray.full table total values )
|--
  “ (stride3 <> 0) ”
.

Definition turtle_chess_safety_wit_27 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z) (d: Z) (c: Z) (b: Z) (a: Z)  (PreH1 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH2 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH3 : (1 <= total)) (PreH4 : (total <= 2825761)) (PreH5 : (0 <= index)) (PreH6 : (index < total)) (PreH7 : (TurtleCoordinates n c1 c2 c3 c4 stride1 stride2 stride3 index a b c d )) (PreH8 : (0 <= (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ))) (PreH9 : ((((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) < n)) (PreH10 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )) (PreH11 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  (IntArray.full board n board_l )
  **  (IntArray.full table total values )
|--
  “ ((((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) )) ”
.

Definition turtle_chess_safety_wit_28 :=
(
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z) (d: Z) (c: Z) (b: Z) (a: Z)  (PreH1 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH2 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH3 : (1 <= total)) (PreH4 : (total <= 2825761)) (PreH5 : (0 <= index)) (PreH6 : (index < total)) (PreH7 : (TurtleCoordinates n c1 c2 c3 c4 stride1 stride2 stride3 index a b c d )) (PreH8 : (0 <= (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ))) (PreH9 : ((((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) < n)) (PreH10 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )) (PreH11 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  (IntArray.full board n board_l )
  **  (IntArray.full table total values )
|--
  “ ((4 * d ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (4 * d )) ”
) \/
(
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z) (d: Z) (c: Z) (b: Z) (a: Z)  (PreH1 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH2 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH3 : (1 <= total)) (PreH4 : (total <= 2825761)) (PreH5 : (0 <= index)) (PreH6 : (index < total)) (PreH7 : (TurtleCoordinates n c1 c2 c3 c4 stride1 stride2 stride3 index a b c d )) (PreH8 : (0 <= (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ))) (PreH9 : ((((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) < n)) (PreH10 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )) (PreH11 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  (IntArray.full board n board_l )
  **  (IntArray.full table total values )
|--
  “ ((4 * d ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (4 * d )) ”
).

Definition turtle_chess_safety_wit_28_split_goal_1 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z) (d: Z) (c: Z) (b: Z) (a: Z)  (PreH1 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH2 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH3 : (1 <= total)) (PreH4 : (total <= 2825761)) (PreH5 : (0 <= index)) (PreH6 : (index < total)) (PreH7 : (TurtleCoordinates n c1 c2 c3 c4 stride1 stride2 stride3 index a b c d )) (PreH8 : (0 <= (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ))) (PreH9 : ((((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) < n)) (PreH10 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )) (PreH11 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  (IntArray.full board n board_l )
  **  (IntArray.full table total values )
|--
  “ ((4 * d ) <= INT_MAX) ”
.

Definition turtle_chess_safety_wit_28_split_goal_2 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z) (d: Z) (c: Z) (b: Z) (a: Z)  (PreH1 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH2 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH3 : (1 <= total)) (PreH4 : (total <= 2825761)) (PreH5 : (0 <= index)) (PreH6 : (index < total)) (PreH7 : (TurtleCoordinates n c1 c2 c3 c4 stride1 stride2 stride3 index a b c d )) (PreH8 : (0 <= (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ))) (PreH9 : ((((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) < n)) (PreH10 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )) (PreH11 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  (IntArray.full board n board_l )
  **  (IntArray.full table total values )
|--
  “ ((INT_MIN) <= (4 * d )) ”
.

Definition turtle_chess_safety_wit_29 :=
(
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z) (d: Z) (c: Z) (b: Z) (a: Z)  (PreH1 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH2 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH3 : (1 <= total)) (PreH4 : (total <= 2825761)) (PreH5 : (0 <= index)) (PreH6 : (index < total)) (PreH7 : (TurtleCoordinates n c1 c2 c3 c4 stride1 stride2 stride3 index a b c d )) (PreH8 : (0 <= (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ))) (PreH9 : ((((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) < n)) (PreH10 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )) (PreH11 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  (IntArray.full board n board_l )
  **  (IntArray.full table total values )
|--
  “ (((a + (2 * b ) ) + (3 * c ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((a + (2 * b ) ) + (3 * c ) )) ”
) \/
(
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z) (d: Z) (c: Z) (b: Z) (a: Z)  (PreH1 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH2 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH3 : (1 <= total)) (PreH4 : (total <= 2825761)) (PreH5 : (0 <= index)) (PreH6 : (index < total)) (PreH7 : (TurtleCoordinates n c1 c2 c3 c4 stride1 stride2 stride3 index a b c d )) (PreH8 : (0 <= (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ))) (PreH9 : ((((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) < n)) (PreH10 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )) (PreH11 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  (IntArray.full board n board_l )
  **  (IntArray.full table total values )
|--
  “ (((a + (2 * b ) ) + (3 * c ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((a + (2 * b ) ) + (3 * c ) )) ”
).

Definition turtle_chess_safety_wit_29_split_goal_1 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z) (d: Z) (c: Z) (b: Z) (a: Z)  (PreH1 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH2 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH3 : (1 <= total)) (PreH4 : (total <= 2825761)) (PreH5 : (0 <= index)) (PreH6 : (index < total)) (PreH7 : (TurtleCoordinates n c1 c2 c3 c4 stride1 stride2 stride3 index a b c d )) (PreH8 : (0 <= (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ))) (PreH9 : ((((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) < n)) (PreH10 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )) (PreH11 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  (IntArray.full board n board_l )
  **  (IntArray.full table total values )
|--
  “ (((a + (2 * b ) ) + (3 * c ) ) <= INT_MAX) ”
.

Definition turtle_chess_safety_wit_29_split_goal_2 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z) (d: Z) (c: Z) (b: Z) (a: Z)  (PreH1 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH2 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH3 : (1 <= total)) (PreH4 : (total <= 2825761)) (PreH5 : (0 <= index)) (PreH6 : (index < total)) (PreH7 : (TurtleCoordinates n c1 c2 c3 c4 stride1 stride2 stride3 index a b c d )) (PreH8 : (0 <= (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ))) (PreH9 : ((((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) < n)) (PreH10 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )) (PreH11 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  (IntArray.full board n board_l )
  **  (IntArray.full table total values )
|--
  “ ((INT_MIN) <= ((a + (2 * b ) ) + (3 * c ) )) ”
.

Definition turtle_chess_safety_wit_30 :=
(
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z) (d: Z) (c: Z) (b: Z) (a: Z)  (PreH1 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH2 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH3 : (1 <= total)) (PreH4 : (total <= 2825761)) (PreH5 : (0 <= index)) (PreH6 : (index < total)) (PreH7 : (TurtleCoordinates n c1 c2 c3 c4 stride1 stride2 stride3 index a b c d )) (PreH8 : (0 <= (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ))) (PreH9 : ((((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) < n)) (PreH10 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )) (PreH11 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  (IntArray.full board n board_l )
  **  (IntArray.full table total values )
|--
  “ ((3 * c ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (3 * c )) ”
) \/
(
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z) (d: Z) (c: Z) (b: Z) (a: Z)  (PreH1 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH2 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH3 : (1 <= total)) (PreH4 : (total <= 2825761)) (PreH5 : (0 <= index)) (PreH6 : (index < total)) (PreH7 : (TurtleCoordinates n c1 c2 c3 c4 stride1 stride2 stride3 index a b c d )) (PreH8 : (0 <= (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ))) (PreH9 : ((((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) < n)) (PreH10 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )) (PreH11 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  (IntArray.full board n board_l )
  **  (IntArray.full table total values )
|--
  “ ((3 * c ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (3 * c )) ”
).

Definition turtle_chess_safety_wit_30_split_goal_1 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z) (d: Z) (c: Z) (b: Z) (a: Z)  (PreH1 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH2 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH3 : (1 <= total)) (PreH4 : (total <= 2825761)) (PreH5 : (0 <= index)) (PreH6 : (index < total)) (PreH7 : (TurtleCoordinates n c1 c2 c3 c4 stride1 stride2 stride3 index a b c d )) (PreH8 : (0 <= (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ))) (PreH9 : ((((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) < n)) (PreH10 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )) (PreH11 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  (IntArray.full board n board_l )
  **  (IntArray.full table total values )
|--
  “ ((3 * c ) <= INT_MAX) ”
.

Definition turtle_chess_safety_wit_30_split_goal_2 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z) (d: Z) (c: Z) (b: Z) (a: Z)  (PreH1 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH2 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH3 : (1 <= total)) (PreH4 : (total <= 2825761)) (PreH5 : (0 <= index)) (PreH6 : (index < total)) (PreH7 : (TurtleCoordinates n c1 c2 c3 c4 stride1 stride2 stride3 index a b c d )) (PreH8 : (0 <= (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ))) (PreH9 : ((((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) < n)) (PreH10 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )) (PreH11 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  (IntArray.full board n board_l )
  **  (IntArray.full table total values )
|--
  “ ((INT_MIN) <= (3 * c )) ”
.

Definition turtle_chess_safety_wit_31 :=
(
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z) (d: Z) (c: Z) (b: Z) (a: Z)  (PreH1 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH2 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH3 : (1 <= total)) (PreH4 : (total <= 2825761)) (PreH5 : (0 <= index)) (PreH6 : (index < total)) (PreH7 : (TurtleCoordinates n c1 c2 c3 c4 stride1 stride2 stride3 index a b c d )) (PreH8 : (0 <= (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ))) (PreH9 : ((((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) < n)) (PreH10 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )) (PreH11 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  (IntArray.full board n board_l )
  **  (IntArray.full table total values )
|--
  “ ((a + (2 * b ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (a + (2 * b ) )) ”
) \/
(
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z) (d: Z) (c: Z) (b: Z) (a: Z)  (PreH1 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH2 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH3 : (1 <= total)) (PreH4 : (total <= 2825761)) (PreH5 : (0 <= index)) (PreH6 : (index < total)) (PreH7 : (TurtleCoordinates n c1 c2 c3 c4 stride1 stride2 stride3 index a b c d )) (PreH8 : (0 <= (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ))) (PreH9 : ((((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) < n)) (PreH10 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )) (PreH11 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  (IntArray.full board n board_l )
  **  (IntArray.full table total values )
|--
  “ ((a + (2 * b ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (a + (2 * b ) )) ”
).

Definition turtle_chess_safety_wit_31_split_goal_1 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z) (d: Z) (c: Z) (b: Z) (a: Z)  (PreH1 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH2 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH3 : (1 <= total)) (PreH4 : (total <= 2825761)) (PreH5 : (0 <= index)) (PreH6 : (index < total)) (PreH7 : (TurtleCoordinates n c1 c2 c3 c4 stride1 stride2 stride3 index a b c d )) (PreH8 : (0 <= (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ))) (PreH9 : ((((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) < n)) (PreH10 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )) (PreH11 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  (IntArray.full board n board_l )
  **  (IntArray.full table total values )
|--
  “ ((a + (2 * b ) ) <= INT_MAX) ”
.

Definition turtle_chess_safety_wit_31_split_goal_2 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z) (d: Z) (c: Z) (b: Z) (a: Z)  (PreH1 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH2 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH3 : (1 <= total)) (PreH4 : (total <= 2825761)) (PreH5 : (0 <= index)) (PreH6 : (index < total)) (PreH7 : (TurtleCoordinates n c1 c2 c3 c4 stride1 stride2 stride3 index a b c d )) (PreH8 : (0 <= (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ))) (PreH9 : ((((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) < n)) (PreH10 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )) (PreH11 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  (IntArray.full board n board_l )
  **  (IntArray.full table total values )
|--
  “ ((INT_MIN) <= (a + (2 * b ) )) ”
.

Definition turtle_chess_safety_wit_32 :=
(
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z) (d: Z) (c: Z) (b: Z) (a: Z)  (PreH1 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH2 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH3 : (1 <= total)) (PreH4 : (total <= 2825761)) (PreH5 : (0 <= index)) (PreH6 : (index < total)) (PreH7 : (TurtleCoordinates n c1 c2 c3 c4 stride1 stride2 stride3 index a b c d )) (PreH8 : (0 <= (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ))) (PreH9 : ((((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) < n)) (PreH10 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )) (PreH11 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  (IntArray.full board n board_l )
  **  (IntArray.full table total values )
|--
  “ ((2 * b ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * b )) ”
) \/
(
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z) (d: Z) (c: Z) (b: Z) (a: Z)  (PreH1 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH2 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH3 : (1 <= total)) (PreH4 : (total <= 2825761)) (PreH5 : (0 <= index)) (PreH6 : (index < total)) (PreH7 : (TurtleCoordinates n c1 c2 c3 c4 stride1 stride2 stride3 index a b c d )) (PreH8 : (0 <= (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ))) (PreH9 : ((((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) < n)) (PreH10 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )) (PreH11 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  (IntArray.full board n board_l )
  **  (IntArray.full table total values )
|--
  “ ((2 * b ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * b )) ”
).

Definition turtle_chess_safety_wit_32_split_goal_1 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z) (d: Z) (c: Z) (b: Z) (a: Z)  (PreH1 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH2 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH3 : (1 <= total)) (PreH4 : (total <= 2825761)) (PreH5 : (0 <= index)) (PreH6 : (index < total)) (PreH7 : (TurtleCoordinates n c1 c2 c3 c4 stride1 stride2 stride3 index a b c d )) (PreH8 : (0 <= (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ))) (PreH9 : ((((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) < n)) (PreH10 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )) (PreH11 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  (IntArray.full board n board_l )
  **  (IntArray.full table total values )
|--
  “ ((2 * b ) <= INT_MAX) ”
.

Definition turtle_chess_safety_wit_32_split_goal_2 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z) (d: Z) (c: Z) (b: Z) (a: Z)  (PreH1 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH2 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH3 : (1 <= total)) (PreH4 : (total <= 2825761)) (PreH5 : (0 <= index)) (PreH6 : (index < total)) (PreH7 : (TurtleCoordinates n c1 c2 c3 c4 stride1 stride2 stride3 index a b c d )) (PreH8 : (0 <= (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ))) (PreH9 : ((((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) < n)) (PreH10 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )) (PreH11 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  (IntArray.full board n board_l )
  **  (IntArray.full table total values )
|--
  “ ((INT_MIN) <= (2 * b )) ”
.

Definition turtle_chess_safety_wit_33 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z) (d: Z) (c: Z) (b: Z) (a: Z)  (PreH1 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH2 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH3 : (1 <= total)) (PreH4 : (total <= 2825761)) (PreH5 : (0 <= index)) (PreH6 : (index < total)) (PreH7 : (TurtleCoordinates n c1 c2 c3 c4 stride1 stride2 stride3 index a b c d )) (PreH8 : (0 <= (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ))) (PreH9 : ((((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) < n)) (PreH10 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )) (PreH11 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  (IntArray.full board n board_l )
  **  (IntArray.full table total values )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition turtle_chess_safety_wit_34 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z) (d: Z) (c: Z) (b: Z) (a: Z)  (PreH1 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH2 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH3 : (1 <= total)) (PreH4 : (total <= 2825761)) (PreH5 : (0 <= index)) (PreH6 : (index < total)) (PreH7 : (TurtleCoordinates n c1 c2 c3 c4 stride1 stride2 stride3 index a b c d )) (PreH8 : (0 <= (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ))) (PreH9 : ((((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) < n)) (PreH10 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )) (PreH11 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  (IntArray.full board n board_l )
  **  (IntArray.full table total values )
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition turtle_chess_safety_wit_35 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z) (d: Z) (c: Z) (b: Z) (a: Z)  (PreH1 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH2 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH3 : (1 <= total)) (PreH4 : (total <= 2825761)) (PreH5 : (0 <= index)) (PreH6 : (index < total)) (PreH7 : (TurtleCoordinates n c1 c2 c3 c4 stride1 stride2 stride3 index a b c d )) (PreH8 : (0 <= (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ))) (PreH9 : ((((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) < n)) (PreH10 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )) (PreH11 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  (IntArray.full board n board_l )
  **  (IntArray.full table total values )
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition turtle_chess_safety_wit_36 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z) (d: Z) (c: Z) (b: Z) (a: Z) (retval: Z) (best: Z)  (PreH1 : (TurtlePredecessorMaximum values stride1 stride2 stride3 a b c d 4 best )) (PreH2 : (retval = (best + (Znth (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) board_l 0) ))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= (100 * ((((a + b ) + c ) + d ) + 1 ) ))) (PreH5 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH6 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH7 : (1 <= total)) (PreH8 : (total <= 2825761)) (PreH9 : (0 <= index)) (PreH10 : (index < total)) (PreH11 : (TurtleCoordinates n c1 c2 c3 c4 stride1 stride2 stride3 index a b c d )) (PreH12 : (0 <= (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ))) (PreH13 : ((((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) < n)) (PreH14 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )) (PreH15 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  (IntArray.full table total ((@replace_Znth Z) (index) (retval) (values)) )
  **  ((( &( "value" ) )) # Int  |-> retval)
  **  (IntArray.full board n board_l )
  **  ((( &( "score" ) )) # Int  |-> (Znth (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) board_l 0))
  **  ((( &( "position" ) )) # Int  |-> (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "a" ) )) # Int  |-> a)
|--
  “ ((index + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (index + 1 )) ”
.

Definition turtle_chess_safety_wit_37 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z) (d: Z) (c: Z) (b: Z) (a: Z) (retval: Z) (best: Z)  (PreH1 : (TurtlePredecessorMaximum values stride1 stride2 stride3 a b c d 4 best )) (PreH2 : (retval = (best + (Znth (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) board_l 0) ))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= (100 * ((((a + b ) + c ) + d ) + 1 ) ))) (PreH5 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH6 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH7 : (1 <= total)) (PreH8 : (total <= 2825761)) (PreH9 : (0 <= index)) (PreH10 : (index < total)) (PreH11 : (TurtleCoordinates n c1 c2 c3 c4 stride1 stride2 stride3 index a b c d )) (PreH12 : (0 <= (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ))) (PreH13 : ((((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) < n)) (PreH14 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )) (PreH15 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  (IntArray.full table total ((@replace_Znth Z) (index) (retval) (values)) )
  **  ((( &( "value" ) )) # Int  |-> retval)
  **  (IntArray.full board n board_l )
  **  ((( &( "score" ) )) # Int  |-> (Znth (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) board_l 0))
  **  ((( &( "position" ) )) # Int  |-> (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "a" ) )) # Int  |-> a)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition turtle_chess_safety_wit_38 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z)  (PreH1 : (index >= total)) (PreH2 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH3 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH4 : (1 <= total)) (PreH5 : (total <= 2825761)) (PreH6 : (0 <= index)) (PreH7 : (index <= total)) (PreH8 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  (IntArray.full board n board_l )
  **  (IntArray.full table total values )
|--
  “ ((total - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (total - 1 )) ”
.

Definition turtle_chess_safety_wit_39 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z)  (PreH1 : (index >= total)) (PreH2 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH3 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH4 : (1 <= total)) (PreH5 : (total <= 2825761)) (PreH6 : (0 <= index)) (PreH7 : (index <= total)) (PreH8 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  (IntArray.full board n board_l )
  **  (IntArray.full table total values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition turtle_chess_entail_wit_1 :=
(
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z)  (PreH1 : (TurtleInstance board_l n c1 c2 c3 c4 )),
  ((( &( "index" ) )) # Int  |-> 0)
  **  ((( &( "total" ) )) # Int  |-> ((c1 + 1 ) * ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ) ))
  **  ((( &( "stride1" ) )) # Int  |-> ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ))
  **  ((( &( "stride2" ) )) # Int  |-> ((c3 + 1 ) * (c4 + 1 ) ))
  **  ((( &( "stride3" ) )) # Int  |-> (c4 + 1 ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  (IntArray.full board n board_l )
  **  (IntArray.undef_full table ((c1 + 1 ) * ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ) ) )
|--
  EX (values: (@list Z))  (total: Z)  (stride3: Z)  (stride2: Z)  (stride1: Z)  (index: Z) ,
  “ (TurtleInstance board_l n c1 c2 c3 c4 ) ”
  &&  “ (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total ) ”
  &&  “ (1 <= total) ”
  &&  “ (total <= 2825761) ”
  &&  “ (0 <= index) ”
  &&  “ (index <= total) ”
  &&  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  (IntArray.full board n board_l )
  **  (IntArray.seg table 0 index values )
  **  (IntArray.undef_seg table index total )
) \/
(
forall (board_l: (@list Z)) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z)  (PreH1 : (((@Zlength Z) (board_l)) = n)) (PreH2 : (TurtleInstance board_l n c1 c2 c3 c4 )),
  TT && emp 
|--
  “ (0 <= ((c1 + 1 ) * ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ) )) ”
  &&  “ (((c1 + 1 ) * ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ) ) <= 2825761) ”
  &&  “ (1 <= ((c1 + 1 ) * ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ) )) ”
  &&  “ (TurtleLayout c1 c2 c3 c4 ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ) ((c3 + 1 ) * (c4 + 1 ) ) (c4 + 1 ) ((c1 + 1 ) * ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ) ) ) ”
  &&  emp
).

Definition turtle_chess_entail_wit_1_split_goal_1 :=
forall (board_l: (@list Z)) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z)  (PreH1 : (((@Zlength Z) (board_l)) = n)) (PreH2 : (TurtleInstance board_l n c1 c2 c3 c4 )),
  (0 <= ((c1 + 1 ) * ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ) ))
.

Definition turtle_chess_entail_wit_1_split_goal_2 :=
forall (board_l: (@list Z)) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z)  (PreH1 : (((@Zlength Z) (board_l)) = n)) (PreH2 : (TurtleInstance board_l n c1 c2 c3 c4 )),
  (((c1 + 1 ) * ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ) ) <= 2825761)
.

Definition turtle_chess_entail_wit_1_split_goal_3 :=
forall (board_l: (@list Z)) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z)  (PreH1 : (((@Zlength Z) (board_l)) = n)) (PreH2 : (TurtleInstance board_l n c1 c2 c3 c4 )),
  (1 <= ((c1 + 1 ) * ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ) ))
.

Definition turtle_chess_entail_wit_1_split_goal_4 :=
forall (board_l: (@list Z)) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z)  (PreH1 : (((@Zlength Z) (board_l)) = n)) (PreH2 : (TurtleInstance board_l n c1 c2 c3 c4 )),
  (TurtleLayout c1 c2 c3 c4 ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ) ((c3 + 1 ) * (c4 + 1 ) ) (c4 + 1 ) ((c1 + 1 ) * ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ) ) )
.

Definition turtle_chess_entail_wit_2 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z)  (PreH1 : (index < total)) (PreH2 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH3 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH4 : (1 <= total)) (PreH5 : (total <= 2825761)) (PreH6 : (0 <= index)) (PreH7 : (index <= total)),
  (IntArray.seg table 0 (index + 1 ) ((@app Z) (values) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg table (index + 1 ) total )
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> (index + 1 ))
  **  (IntArray.full board n board_l )
|--
  EX (values_2: (@list Z))  (total_2: Z)  (stride3_2: Z)  (stride2_2: Z)  (stride1_2: Z)  (index_2: Z) ,
  “ (TurtleInstance board_l n c1 c2 c3 c4 ) ”
  &&  “ (TurtleLayout c1 c2 c3 c4 stride1_2 stride2_2 stride3_2 total_2 ) ”
  &&  “ (1 <= total_2) ”
  &&  “ (total_2 <= 2825761) ”
  &&  “ (0 <= index_2) ”
  &&  “ (index_2 <= total_2) ”
  &&  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total_2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3_2)
  **  ((( &( "stride2" ) )) # Int  |-> stride2_2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1_2)
  **  ((( &( "index" ) )) # Int  |-> index_2)
  **  (IntArray.full board n board_l )
  **  (IntArray.seg table 0 index_2 values_2 )
  **  (IntArray.undef_seg table index_2 total_2 )
.

Definition turtle_chess_entail_wit_3 :=
(
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z)  (PreH1 : (index >= total)) (PreH2 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH3 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH4 : (1 <= total)) (PreH5 : (total <= 2825761)) (PreH6 : (0 <= index)) (PreH7 : (index <= total)),
  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> 0)
  **  (IntArray.full board n board_l )
  **  (IntArray.seg table 0 index values )
  **  (IntArray.undef_seg table index total )
|--
  EX (values_2: (@list Z))  (total_2: Z)  (stride3_2: Z)  (stride2_2: Z)  (stride1_2: Z)  (index_2: Z) ,
  “ (TurtleInstance board_l n c1 c2 c3 c4 ) ”
  &&  “ (TurtleLayout c1 c2 c3 c4 stride1_2 stride2_2 stride3_2 total_2 ) ”
  &&  “ (1 <= total_2) ”
  &&  “ (total_2 <= 2825761) ”
  &&  “ (0 <= index_2) ”
  &&  “ (index_2 <= total_2) ”
  &&  “ (TurtleTablePrefix board_l values_2 c1 c2 c3 c4 index_2 ) ”
  &&  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total_2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3_2)
  **  ((( &( "stride2" ) )) # Int  |-> stride2_2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1_2)
  **  ((( &( "index" ) )) # Int  |-> index_2)
  **  (IntArray.full board n board_l )
  **  (IntArray.full table total_2 values_2 )
) \/
(
forall (board_l: (@list Z)) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z)  (PreH1 : (((@Zlength Z) (values)) = (index - 0 ))) (PreH2 : (((@Zlength Z) (board_l)) = n)) (PreH3 : (index >= total)) (PreH4 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH5 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH6 : (1 <= total)) (PreH7 : (total <= 2825761)) (PreH8 : (0 <= index)) (PreH9 : (index <= total)),
  TT && emp 
|--
  “ (TurtleTablePrefix board_l values c1 c2 c3 c4 0 ) ”
  &&  emp
).

Definition turtle_chess_entail_wit_3_split_goal_1 :=
forall (board_l: (@list Z)) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z)  (PreH1 : (((@Zlength Z) (values)) = (index - 0 ))) (PreH2 : (((@Zlength Z) (board_l)) = n)) (PreH3 : (index >= total)) (PreH4 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH5 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH6 : (1 <= total)) (PreH7 : (total <= 2825761)) (PreH8 : (0 <= index)) (PreH9 : (index <= total)),
  (TurtleTablePrefix board_l values c1 c2 c3 c4 0 )
.

Definition turtle_chess_entail_wit_4 :=
(
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z)  (PreH1 : (index < total)) (PreH2 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH3 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH4 : (1 <= total)) (PreH5 : (total <= 2825761)) (PreH6 : (0 <= index)) (PreH7 : (index <= total)) (PreH8 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "d" ) )) # Int  |-> (index % ( stride3 ) ))
  **  ((( &( "c" ) )) # Int  |-> ((index ÷ stride3 ) % ( (c3 + 1 ) ) ))
  **  ((( &( "b" ) )) # Int  |-> ((index ÷ stride2 ) % ( (c2 + 1 ) ) ))
  **  ((( &( "a" ) )) # Int  |-> (index ÷ stride1 ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  (IntArray.full board n board_l )
  **  (IntArray.full table total values )
|--
  EX (values_2: (@list Z))  (total_2: Z)  (stride3_2: Z)  (stride2_2: Z)  (stride1_2: Z)  (index_2: Z)  (d: Z)  (c: Z)  (b: Z)  (a: Z) ,
  “ (TurtleInstance board_l n c1 c2 c3 c4 ) ”
  &&  “ (TurtleLayout c1 c2 c3 c4 stride1_2 stride2_2 stride3_2 total_2 ) ”
  &&  “ (1 <= total_2) ”
  &&  “ (total_2 <= 2825761) ”
  &&  “ (0 <= index_2) ”
  &&  “ (index_2 < total_2) ”
  &&  “ (TurtleCoordinates n c1 c2 c3 c4 stride1_2 stride2_2 stride3_2 index_2 a b c d ) ”
  &&  “ (0 <= (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) )) ”
  &&  “ ((((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) < n) ”
  &&  “ (TurtlePredecessorsBounded values_2 index_2 stride1_2 stride2_2 stride3_2 a b c d ) ”
  &&  “ (TurtleTablePrefix board_l values_2 c1 c2 c3 c4 index_2 ) ”
  &&  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total_2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3_2)
  **  ((( &( "stride2" ) )) # Int  |-> stride2_2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1_2)
  **  ((( &( "index" ) )) # Int  |-> index_2)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  (IntArray.full board n board_l )
  **  (IntArray.full table total_2 values_2 )
) \/
(
forall (board_l: (@list Z)) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z)  (PreH1 : (((@Zlength Z) (values)) = total)) (PreH2 : (((@Zlength Z) (board_l)) = n)) (PreH3 : (index < total)) (PreH4 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH5 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH6 : (1 <= total)) (PreH7 : (total <= 2825761)) (PreH8 : (0 <= index)) (PreH9 : (index <= total)) (PreH10 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  TT && emp 
|--
  “ (TurtlePredecessorsBounded values index stride1 stride2 stride3 (index ÷ stride1 ) ((index ÷ stride2 ) % ( (c2 + 1 ) ) ) ((index ÷ stride3 ) % ( (c3 + 1 ) ) ) (index % ( stride3 ) ) ) ”
  &&  “ (((((index ÷ stride1 ) + (2 * ((index ÷ stride2 ) % ( (c2 + 1 ) ) ) ) ) + (3 * ((index ÷ stride3 ) % ( (c3 + 1 ) ) ) ) ) + (4 * (index % ( stride3 ) ) ) ) < n) ”
  &&  “ (0 <= ((((index ÷ stride1 ) + (2 * ((index ÷ stride2 ) % ( (c2 + 1 ) ) ) ) ) + (3 * ((index ÷ stride3 ) % ( (c3 + 1 ) ) ) ) ) + (4 * (index % ( stride3 ) ) ) )) ”
  &&  “ (TurtleCoordinates n c1 c2 c3 c4 stride1 stride2 stride3 index (index ÷ stride1 ) ((index ÷ stride2 ) % ( (c2 + 1 ) ) ) ((index ÷ stride3 ) % ( (c3 + 1 ) ) ) (index % ( stride3 ) ) ) ”
  &&  emp
).

Definition turtle_chess_entail_wit_4_split_goal_1 :=
forall (board_l: (@list Z)) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z)  (PreH1 : (((@Zlength Z) (values)) = total)) (PreH2 : (((@Zlength Z) (board_l)) = n)) (PreH3 : (index < total)) (PreH4 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH5 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH6 : (1 <= total)) (PreH7 : (total <= 2825761)) (PreH8 : (0 <= index)) (PreH9 : (index <= total)) (PreH10 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  (TurtlePredecessorsBounded values index stride1 stride2 stride3 (index ÷ stride1 ) ((index ÷ stride2 ) % ( (c2 + 1 ) ) ) ((index ÷ stride3 ) % ( (c3 + 1 ) ) ) (index % ( stride3 ) ) )
.

Definition turtle_chess_entail_wit_4_split_goal_2 :=
forall (board_l: (@list Z)) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z)  (PreH1 : (((@Zlength Z) (values)) = total)) (PreH2 : (((@Zlength Z) (board_l)) = n)) (PreH3 : (index < total)) (PreH4 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH5 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH6 : (1 <= total)) (PreH7 : (total <= 2825761)) (PreH8 : (0 <= index)) (PreH9 : (index <= total)) (PreH10 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  (((((index ÷ stride1 ) + (2 * ((index ÷ stride2 ) % ( (c2 + 1 ) ) ) ) ) + (3 * ((index ÷ stride3 ) % ( (c3 + 1 ) ) ) ) ) + (4 * (index % ( stride3 ) ) ) ) < n)
.

Definition turtle_chess_entail_wit_4_split_goal_3 :=
forall (board_l: (@list Z)) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z)  (PreH1 : (((@Zlength Z) (values)) = total)) (PreH2 : (((@Zlength Z) (board_l)) = n)) (PreH3 : (index < total)) (PreH4 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH5 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH6 : (1 <= total)) (PreH7 : (total <= 2825761)) (PreH8 : (0 <= index)) (PreH9 : (index <= total)) (PreH10 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  (0 <= ((((index ÷ stride1 ) + (2 * ((index ÷ stride2 ) % ( (c2 + 1 ) ) ) ) ) + (3 * ((index ÷ stride3 ) % ( (c3 + 1 ) ) ) ) ) + (4 * (index % ( stride3 ) ) ) ))
.

Definition turtle_chess_entail_wit_4_split_goal_4 :=
forall (board_l: (@list Z)) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z)  (PreH1 : (((@Zlength Z) (values)) = total)) (PreH2 : (((@Zlength Z) (board_l)) = n)) (PreH3 : (index < total)) (PreH4 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH5 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH6 : (1 <= total)) (PreH7 : (total <= 2825761)) (PreH8 : (0 <= index)) (PreH9 : (index <= total)) (PreH10 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  (TurtleCoordinates n c1 c2 c3 c4 stride1 stride2 stride3 index (index ÷ stride1 ) ((index ÷ stride2 ) % ( (c2 + 1 ) ) ) ((index ÷ stride3 ) % ( (c3 + 1 ) ) ) (index % ( stride3 ) ) )
.

Definition turtle_chess_entail_wit_5 :=
(
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z) (d: Z) (c: Z) (b: Z) (a: Z) (retval: Z) (best: Z)  (PreH1 : (TurtlePredecessorMaximum values stride1 stride2 stride3 a b c d 4 best )) (PreH2 : (retval = (best + (Znth (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) board_l 0) ))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= (100 * ((((a + b ) + c ) + d ) + 1 ) ))) (PreH5 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH6 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH7 : (1 <= total)) (PreH8 : (total <= 2825761)) (PreH9 : (0 <= index)) (PreH10 : (index < total)) (PreH11 : (TurtleCoordinates n c1 c2 c3 c4 stride1 stride2 stride3 index a b c d )) (PreH12 : (0 <= (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ))) (PreH13 : ((((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) < n)) (PreH14 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )) (PreH15 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  (IntArray.full table total ((@replace_Znth Z) (index) (retval) (values)) )
  **  (IntArray.full board n board_l )
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> (index + 1 ))
|--
  EX (values_2: (@list Z))  (total_2: Z)  (stride3_2: Z)  (stride2_2: Z)  (stride1_2: Z)  (index_2: Z) ,
  “ (TurtleInstance board_l n c1 c2 c3 c4 ) ”
  &&  “ (TurtleLayout c1 c2 c3 c4 stride1_2 stride2_2 stride3_2 total_2 ) ”
  &&  “ (1 <= total_2) ”
  &&  “ (total_2 <= 2825761) ”
  &&  “ (0 <= index_2) ”
  &&  “ (index_2 <= total_2) ”
  &&  “ (TurtleTablePrefix board_l values_2 c1 c2 c3 c4 index_2 ) ”
  &&  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total_2)
  **  ((( &( "stride3" ) )) # Int  |-> stride3_2)
  **  ((( &( "stride2" ) )) # Int  |-> stride2_2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1_2)
  **  ((( &( "index" ) )) # Int  |-> index_2)
  **  (IntArray.full board n board_l )
  **  (IntArray.full table total_2 values_2 )
) \/
(
forall (board_l: (@list Z)) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z) (d: Z) (c: Z) (b: Z) (a: Z) (retval: Z) (best: Z)  (PreH1 : (((@Zlength Z) (board_l)) = n)) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) (index) (retval) (values)))) = total)) (PreH3 : (TurtlePredecessorMaximum values stride1 stride2 stride3 a b c d 4 best )) (PreH4 : (retval = (best + (Znth (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) board_l 0) ))) (PreH5 : (0 <= retval)) (PreH6 : (retval <= (100 * ((((a + b ) + c ) + d ) + 1 ) ))) (PreH7 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH8 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH9 : (1 <= total)) (PreH10 : (total <= 2825761)) (PreH11 : (0 <= index)) (PreH12 : (index < total)) (PreH13 : (TurtleCoordinates n c1 c2 c3 c4 stride1 stride2 stride3 index a b c d )) (PreH14 : (0 <= (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ))) (PreH15 : ((((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) < n)) (PreH16 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )) (PreH17 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  TT && emp 
|--
  “ (TurtleTablePrefix board_l ((@replace_Znth Z) (index) (retval) (values)) c1 c2 c3 c4 (index + 1 ) ) ”
  &&  emp
).

Definition turtle_chess_entail_wit_5_split_goal_1 :=
forall (board_l: (@list Z)) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z) (d: Z) (c: Z) (b: Z) (a: Z) (retval: Z) (best: Z)  (PreH1 : (((@Zlength Z) (board_l)) = n)) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) (index) (retval) (values)))) = total)) (PreH3 : (TurtlePredecessorMaximum values stride1 stride2 stride3 a b c d 4 best )) (PreH4 : (retval = (best + (Znth (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) board_l 0) ))) (PreH5 : (0 <= retval)) (PreH6 : (retval <= (100 * ((((a + b ) + c ) + d ) + 1 ) ))) (PreH7 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH8 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH9 : (1 <= total)) (PreH10 : (total <= 2825761)) (PreH11 : (0 <= index)) (PreH12 : (index < total)) (PreH13 : (TurtleCoordinates n c1 c2 c3 c4 stride1 stride2 stride3 index a b c d )) (PreH14 : (0 <= (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ))) (PreH15 : ((((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) < n)) (PreH16 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )) (PreH17 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  (TurtleTablePrefix board_l ((@replace_Znth Z) (index) (retval) (values)) c1 c2 c3 c4 (index + 1 ) )
.

Definition turtle_chess_return_wit_1 :=
(
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z)  (PreH1 : (index >= total)) (PreH2 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH3 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH4 : (1 <= total)) (PreH5 : (total <= 2825761)) (PreH6 : (0 <= index)) (PreH7 : (index <= total)) (PreH8 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  (IntArray.full table total values )
  **  (IntArray.full board n board_l )
|--
  EX (values_2: (@list Z)) ,
  “ (TurtleOptimal board_l c1 c2 c3 c4 (Znth (total - 1 ) values 0) ) ”
  &&  (IntArray.full board n board_l )
  **  (IntArray.full table ((c1 + 1 ) * ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ) ) values_2 )
) \/
(
forall (board_l: (@list Z)) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z)  (PreH1 : (((@Zlength Z) (board_l)) = n)) (PreH2 : (((@Zlength Z) (values)) = total)) (PreH3 : (index >= total)) (PreH4 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH5 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH6 : (1 <= total)) (PreH7 : (total <= 2825761)) (PreH8 : (0 <= index)) (PreH9 : (index <= total)) (PreH10 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  (IntArray.full table total values )
|--
  EX (values_2: (@list Z)) ,
  “ (TurtleOptimal board_l c1 c2 c3 c4 (Znth (total - 1 ) values 0) ) ”
  &&  (IntArray.full table ((c1 + 1 ) * ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ) ) values_2 )
).

Definition turtle_chess_partial_solve_wit_1 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z)  (PreH1 : (index < total)) (PreH2 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH3 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH4 : (1 <= total)) (PreH5 : (total <= 2825761)) (PreH6 : (0 <= index)) (PreH7 : (index <= total)),
  (IntArray.full board n board_l )
  **  (IntArray.seg table 0 index values )
  **  (IntArray.undef_seg table index total )
|--
  “ (index < total) ”
  &&  “ (TurtleInstance board_l n c1 c2 c3 c4 ) ”
  &&  “ (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total ) ”
  &&  “ (1 <= total) ”
  &&  “ (total <= 2825761) ”
  &&  “ (0 <= index) ”
  &&  “ (index <= total) ”
  &&  (((table + (index * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg table (index + 1 ) total )
  **  (IntArray.full board n board_l )
  **  (IntArray.seg table 0 index values )
.

Definition turtle_chess_partial_solve_wit_2 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z) (d: Z) (c: Z) (b: Z) (a: Z)  (PreH1 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH2 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH3 : (1 <= total)) (PreH4 : (total <= 2825761)) (PreH5 : (0 <= index)) (PreH6 : (index < total)) (PreH7 : (TurtleCoordinates n c1 c2 c3 c4 stride1 stride2 stride3 index a b c d )) (PreH8 : (0 <= (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ))) (PreH9 : ((((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) < n)) (PreH10 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )) (PreH11 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  (IntArray.full board n board_l )
  **  (IntArray.full table total values )
|--
  “ (TurtleInstance board_l n c1 c2 c3 c4 ) ”
  &&  “ (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total ) ”
  &&  “ (1 <= total) ”
  &&  “ (total <= 2825761) ”
  &&  “ (0 <= index) ”
  &&  “ (index < total) ”
  &&  “ (TurtleCoordinates n c1 c2 c3 c4 stride1 stride2 stride3 index a b c d ) ”
  &&  “ (0 <= (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) )) ”
  &&  “ ((((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) < n) ”
  &&  “ (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d ) ”
  &&  “ (TurtleTablePrefix board_l values c1 c2 c3 c4 index ) ”
  &&  (((board + ((((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) * sizeof(INT)))) # Int  |-> (Znth (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) board_l 0))
  **  (IntArray.missing_i board (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) 0 n board_l )
  **  (IntArray.full table total values )
.

Definition turtle_chess_partial_solve_wit_3_pure :=
(
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z) (d: Z) (c: Z) (b: Z) (a: Z)  (PreH1 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH2 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH3 : (1 <= total)) (PreH4 : (total <= 2825761)) (PreH5 : (0 <= index)) (PreH6 : (index < total)) (PreH7 : (TurtleCoordinates n c1 c2 c3 c4 stride1 stride2 stride3 index a b c d )) (PreH8 : (0 <= (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ))) (PreH9 : ((((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) < n)) (PreH10 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )) (PreH11 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "value" ) )) # Int  |->_)
  **  (IntArray.full board n board_l )
  **  ((( &( "score" ) )) # Int  |-> (Znth (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) board_l 0))
  **  ((( &( "position" ) )) # Int  |-> (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  (IntArray.full table total values )
|--
  “ ((Znth (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) board_l 0) <= 100) ”
  &&  “ (0 <= (Znth (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) board_l 0)) ”
  &&  “ (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d )) ”
  &&  “ (TurtleCellShape stride1 stride2 stride3 a b c d ) ”
) \/
(
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z) (d: Z) (c: Z) (b: Z) (a: Z)  (PreH1 : (a <= INT_MAX)) (PreH2 : (b <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (d <= INT_MAX)) (PreH5 : (index <= INT_MAX)) (PreH6 : (stride1 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride3 <= INT_MAX)) (PreH9 : (total <= INT_MAX)) (PreH10 : (c4 <= INT_MAX)) (PreH11 : (c3 <= INT_MAX)) (PreH12 : (c2 <= INT_MAX)) (PreH13 : (c1 <= INT_MAX)) (PreH14 : (n <= INT_MAX)) (PreH15 : ((((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) <= INT_MAX)) (PreH16 : ((Znth (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) board_l 0) <= INT_MAX)) (PreH17 : (a >= INT_MIN)) (PreH18 : (b >= INT_MIN)) (PreH19 : (c >= INT_MIN)) (PreH20 : (d >= INT_MIN)) (PreH21 : (index >= INT_MIN)) (PreH22 : (stride1 >= INT_MIN)) (PreH23 : (stride2 >= INT_MIN)) (PreH24 : (stride3 >= INT_MIN)) (PreH25 : (total >= INT_MIN)) (PreH26 : (c4 >= INT_MIN)) (PreH27 : (c3 >= INT_MIN)) (PreH28 : (c2 >= INT_MIN)) (PreH29 : (c1 >= INT_MIN)) (PreH30 : (n >= INT_MIN)) (PreH31 : ((((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) >= INT_MIN)) (PreH32 : ((Znth (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) board_l 0) >= INT_MIN)) (PreH33 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH34 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH35 : (1 <= total)) (PreH36 : (total <= 2825761)) (PreH37 : (0 <= index)) (PreH38 : (index < total)) (PreH39 : (TurtleCoordinates n c1 c2 c3 c4 stride1 stride2 stride3 index a b c d )) (PreH40 : (0 <= (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ))) (PreH41 : ((((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) < n)) (PreH42 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )) (PreH43 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "value" ) )) # Int  |->_)
  **  (IntArray.full board n board_l )
  **  ((( &( "score" ) )) # Int  |-> (Znth (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) board_l 0))
  **  ((( &( "position" ) )) # Int  |-> (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  (IntArray.full table total values )
|--
  “ (TurtleCellShape stride1 stride2 stride3 a b c d ) ”
  &&  “ (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d )) ”
  &&  “ (0 <= (Znth (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) board_l 0)) ”
  &&  “ ((Znth (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) board_l 0) <= 100) ”
).

Definition turtle_chess_partial_solve_wit_3_pure_split_goal_1 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z) (d: Z) (c: Z) (b: Z) (a: Z)  (PreH1 : (a <= INT_MAX)) (PreH2 : (b <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (d <= INT_MAX)) (PreH5 : (index <= INT_MAX)) (PreH6 : (stride1 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride3 <= INT_MAX)) (PreH9 : (total <= INT_MAX)) (PreH10 : (c4 <= INT_MAX)) (PreH11 : (c3 <= INT_MAX)) (PreH12 : (c2 <= INT_MAX)) (PreH13 : (c1 <= INT_MAX)) (PreH14 : (n <= INT_MAX)) (PreH15 : ((((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) <= INT_MAX)) (PreH16 : ((Znth (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) board_l 0) <= INT_MAX)) (PreH17 : (a >= INT_MIN)) (PreH18 : (b >= INT_MIN)) (PreH19 : (c >= INT_MIN)) (PreH20 : (d >= INT_MIN)) (PreH21 : (index >= INT_MIN)) (PreH22 : (stride1 >= INT_MIN)) (PreH23 : (stride2 >= INT_MIN)) (PreH24 : (stride3 >= INT_MIN)) (PreH25 : (total >= INT_MIN)) (PreH26 : (c4 >= INT_MIN)) (PreH27 : (c3 >= INT_MIN)) (PreH28 : (c2 >= INT_MIN)) (PreH29 : (c1 >= INT_MIN)) (PreH30 : (n >= INT_MIN)) (PreH31 : ((((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) >= INT_MIN)) (PreH32 : ((Znth (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) board_l 0) >= INT_MIN)) (PreH33 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH34 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH35 : (1 <= total)) (PreH36 : (total <= 2825761)) (PreH37 : (0 <= index)) (PreH38 : (index < total)) (PreH39 : (TurtleCoordinates n c1 c2 c3 c4 stride1 stride2 stride3 index a b c d )) (PreH40 : (0 <= (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ))) (PreH41 : ((((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) < n)) (PreH42 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )) (PreH43 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "value" ) )) # Int  |->_)
  **  (IntArray.full board n board_l )
  **  ((( &( "score" ) )) # Int  |-> (Znth (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) board_l 0))
  **  ((( &( "position" ) )) # Int  |-> (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  (IntArray.full table total values )
|--
  “ (TurtleCellShape stride1 stride2 stride3 a b c d ) ”
.

Definition turtle_chess_partial_solve_wit_3_pure_split_goal_2 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z) (d: Z) (c: Z) (b: Z) (a: Z)  (PreH1 : (a <= INT_MAX)) (PreH2 : (b <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (d <= INT_MAX)) (PreH5 : (index <= INT_MAX)) (PreH6 : (stride1 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride3 <= INT_MAX)) (PreH9 : (total <= INT_MAX)) (PreH10 : (c4 <= INT_MAX)) (PreH11 : (c3 <= INT_MAX)) (PreH12 : (c2 <= INT_MAX)) (PreH13 : (c1 <= INT_MAX)) (PreH14 : (n <= INT_MAX)) (PreH15 : ((((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) <= INT_MAX)) (PreH16 : ((Znth (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) board_l 0) <= INT_MAX)) (PreH17 : (a >= INT_MIN)) (PreH18 : (b >= INT_MIN)) (PreH19 : (c >= INT_MIN)) (PreH20 : (d >= INT_MIN)) (PreH21 : (index >= INT_MIN)) (PreH22 : (stride1 >= INT_MIN)) (PreH23 : (stride2 >= INT_MIN)) (PreH24 : (stride3 >= INT_MIN)) (PreH25 : (total >= INT_MIN)) (PreH26 : (c4 >= INT_MIN)) (PreH27 : (c3 >= INT_MIN)) (PreH28 : (c2 >= INT_MIN)) (PreH29 : (c1 >= INT_MIN)) (PreH30 : (n >= INT_MIN)) (PreH31 : ((((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) >= INT_MIN)) (PreH32 : ((Znth (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) board_l 0) >= INT_MIN)) (PreH33 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH34 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH35 : (1 <= total)) (PreH36 : (total <= 2825761)) (PreH37 : (0 <= index)) (PreH38 : (index < total)) (PreH39 : (TurtleCoordinates n c1 c2 c3 c4 stride1 stride2 stride3 index a b c d )) (PreH40 : (0 <= (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ))) (PreH41 : ((((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) < n)) (PreH42 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )) (PreH43 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "value" ) )) # Int  |->_)
  **  (IntArray.full board n board_l )
  **  ((( &( "score" ) )) # Int  |-> (Znth (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) board_l 0))
  **  ((( &( "position" ) )) # Int  |-> (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  (IntArray.full table total values )
|--
  “ (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d )) ”
.

Definition turtle_chess_partial_solve_wit_3_pure_split_goal_3 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z) (d: Z) (c: Z) (b: Z) (a: Z)  (PreH1 : (a <= INT_MAX)) (PreH2 : (b <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (d <= INT_MAX)) (PreH5 : (index <= INT_MAX)) (PreH6 : (stride1 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride3 <= INT_MAX)) (PreH9 : (total <= INT_MAX)) (PreH10 : (c4 <= INT_MAX)) (PreH11 : (c3 <= INT_MAX)) (PreH12 : (c2 <= INT_MAX)) (PreH13 : (c1 <= INT_MAX)) (PreH14 : (n <= INT_MAX)) (PreH15 : ((((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) <= INT_MAX)) (PreH16 : ((Znth (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) board_l 0) <= INT_MAX)) (PreH17 : (a >= INT_MIN)) (PreH18 : (b >= INT_MIN)) (PreH19 : (c >= INT_MIN)) (PreH20 : (d >= INT_MIN)) (PreH21 : (index >= INT_MIN)) (PreH22 : (stride1 >= INT_MIN)) (PreH23 : (stride2 >= INT_MIN)) (PreH24 : (stride3 >= INT_MIN)) (PreH25 : (total >= INT_MIN)) (PreH26 : (c4 >= INT_MIN)) (PreH27 : (c3 >= INT_MIN)) (PreH28 : (c2 >= INT_MIN)) (PreH29 : (c1 >= INT_MIN)) (PreH30 : (n >= INT_MIN)) (PreH31 : ((((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) >= INT_MIN)) (PreH32 : ((Znth (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) board_l 0) >= INT_MIN)) (PreH33 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH34 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH35 : (1 <= total)) (PreH36 : (total <= 2825761)) (PreH37 : (0 <= index)) (PreH38 : (index < total)) (PreH39 : (TurtleCoordinates n c1 c2 c3 c4 stride1 stride2 stride3 index a b c d )) (PreH40 : (0 <= (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ))) (PreH41 : ((((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) < n)) (PreH42 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )) (PreH43 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "value" ) )) # Int  |->_)
  **  (IntArray.full board n board_l )
  **  ((( &( "score" ) )) # Int  |-> (Znth (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) board_l 0))
  **  ((( &( "position" ) )) # Int  |-> (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  (IntArray.full table total values )
|--
  “ (0 <= (Znth (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) board_l 0)) ”
.

Definition turtle_chess_partial_solve_wit_3_pure_split_goal_4 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z) (d: Z) (c: Z) (b: Z) (a: Z)  (PreH1 : (a <= INT_MAX)) (PreH2 : (b <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (d <= INT_MAX)) (PreH5 : (index <= INT_MAX)) (PreH6 : (stride1 <= INT_MAX)) (PreH7 : (stride2 <= INT_MAX)) (PreH8 : (stride3 <= INT_MAX)) (PreH9 : (total <= INT_MAX)) (PreH10 : (c4 <= INT_MAX)) (PreH11 : (c3 <= INT_MAX)) (PreH12 : (c2 <= INT_MAX)) (PreH13 : (c1 <= INT_MAX)) (PreH14 : (n <= INT_MAX)) (PreH15 : ((((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) <= INT_MAX)) (PreH16 : ((Znth (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) board_l 0) <= INT_MAX)) (PreH17 : (a >= INT_MIN)) (PreH18 : (b >= INT_MIN)) (PreH19 : (c >= INT_MIN)) (PreH20 : (d >= INT_MIN)) (PreH21 : (index >= INT_MIN)) (PreH22 : (stride1 >= INT_MIN)) (PreH23 : (stride2 >= INT_MIN)) (PreH24 : (stride3 >= INT_MIN)) (PreH25 : (total >= INT_MIN)) (PreH26 : (c4 >= INT_MIN)) (PreH27 : (c3 >= INT_MIN)) (PreH28 : (c2 >= INT_MIN)) (PreH29 : (c1 >= INT_MIN)) (PreH30 : (n >= INT_MIN)) (PreH31 : ((((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) >= INT_MIN)) (PreH32 : ((Znth (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) board_l 0) >= INT_MIN)) (PreH33 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH34 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH35 : (1 <= total)) (PreH36 : (total <= 2825761)) (PreH37 : (0 <= index)) (PreH38 : (index < total)) (PreH39 : (TurtleCoordinates n c1 c2 c3 c4 stride1 stride2 stride3 index a b c d )) (PreH40 : (0 <= (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ))) (PreH41 : ((((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) < n)) (PreH42 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )) (PreH43 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  ((( &( "value" ) )) # Int  |->_)
  **  (IntArray.full board n board_l )
  **  ((( &( "score" ) )) # Int  |-> (Znth (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) board_l 0))
  **  ((( &( "position" ) )) # Int  |-> (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "c4" ) )) # Int  |-> c4)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "stride3" ) )) # Int  |-> stride3)
  **  ((( &( "stride2" ) )) # Int  |-> stride2)
  **  ((( &( "stride1" ) )) # Int  |-> stride1)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  (IntArray.full table total values )
|--
  “ ((Znth (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) board_l 0) <= 100) ”
.

Definition turtle_chess_partial_solve_wit_3_aux :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z) (d: Z) (c: Z) (b: Z) (a: Z)  (PreH1 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH2 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH3 : (1 <= total)) (PreH4 : (total <= 2825761)) (PreH5 : (0 <= index)) (PreH6 : (index < total)) (PreH7 : (TurtleCoordinates n c1 c2 c3 c4 stride1 stride2 stride3 index a b c d )) (PreH8 : (0 <= (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ))) (PreH9 : ((((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) < n)) (PreH10 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )) (PreH11 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  (IntArray.full board n board_l )
  **  (IntArray.full table total values )
|--
  “ (1 <= total) ”
  &&  “ (total <= 2825761) ”
  &&  “ (0 <= index) ”
  &&  “ (index < total) ”
  &&  “ (TurtleCellShape stride1 stride2 stride3 a b c d ) ”
  &&  “ (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d )) ”
  &&  “ (0 <= (Znth (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) board_l 0)) ”
  &&  “ ((Znth (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) board_l 0) <= 100) ”
  &&  “ (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d ) ”
  &&  “ (TurtleInstance board_l n c1 c2 c3 c4 ) ”
  &&  “ (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total ) ”
  &&  “ (1 <= total) ”
  &&  “ (total <= 2825761) ”
  &&  “ (0 <= index) ”
  &&  “ (index < total) ”
  &&  “ (TurtleCoordinates n c1 c2 c3 c4 stride1 stride2 stride3 index a b c d ) ”
  &&  “ (0 <= (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) )) ”
  &&  “ ((((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) < n) ”
  &&  “ (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d ) ”
  &&  “ (TurtleTablePrefix board_l values c1 c2 c3 c4 index ) ”
  &&  (IntArray.full table total values )
  **  (IntArray.full board n board_l )
.

Definition turtle_chess_partial_solve_wit_3 := turtle_chess_partial_solve_wit_3_pure -> turtle_chess_partial_solve_wit_3_aux.

Definition turtle_chess_partial_solve_wit_4 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z) (d: Z) (c: Z) (b: Z) (a: Z) (retval: Z) (best: Z)  (PreH1 : (TurtlePredecessorMaximum values stride1 stride2 stride3 a b c d 4 best )) (PreH2 : (retval = (best + (Znth (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) board_l 0) ))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= (100 * ((((a + b ) + c ) + d ) + 1 ) ))) (PreH5 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH6 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH7 : (1 <= total)) (PreH8 : (total <= 2825761)) (PreH9 : (0 <= index)) (PreH10 : (index < total)) (PreH11 : (TurtleCoordinates n c1 c2 c3 c4 stride1 stride2 stride3 index a b c d )) (PreH12 : (0 <= (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ))) (PreH13 : ((((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) < n)) (PreH14 : (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d )) (PreH15 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  (IntArray.full table total values )
  **  (IntArray.full board n board_l )
|--
  “ (TurtlePredecessorMaximum values stride1 stride2 stride3 a b c d 4 best ) ”
  &&  “ (retval = (best + (Znth (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) board_l 0) )) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= (100 * ((((a + b ) + c ) + d ) + 1 ) )) ”
  &&  “ (TurtleInstance board_l n c1 c2 c3 c4 ) ”
  &&  “ (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total ) ”
  &&  “ (1 <= total) ”
  &&  “ (total <= 2825761) ”
  &&  “ (0 <= index) ”
  &&  “ (index < total) ”
  &&  “ (TurtleCoordinates n c1 c2 c3 c4 stride1 stride2 stride3 index a b c d ) ”
  &&  “ (0 <= (((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) )) ”
  &&  “ ((((a + (2 * b ) ) + (3 * c ) ) + (4 * d ) ) < n) ”
  &&  “ (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d ) ”
  &&  “ (TurtleTablePrefix board_l values c1 c2 c3 c4 index ) ”
  &&  (((table + (index * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i table index 0 total values )
  **  (IntArray.full board n board_l )
.

Definition turtle_chess_partial_solve_wit_5 :=
forall (board_l: (@list Z)) (board: Z) (n: Z) (c1: Z) (c2: Z) (c3: Z) (c4: Z) (table: Z) (values: (@list Z)) (total: Z) (stride3: Z) (stride2: Z) (stride1: Z) (index: Z)  (PreH1 : (index >= total)) (PreH2 : (TurtleInstance board_l n c1 c2 c3 c4 )) (PreH3 : (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total )) (PreH4 : (1 <= total)) (PreH5 : (total <= 2825761)) (PreH6 : (0 <= index)) (PreH7 : (index <= total)) (PreH8 : (TurtleTablePrefix board_l values c1 c2 c3 c4 index )),
  (IntArray.full board n board_l )
  **  (IntArray.full table total values )
|--
  “ (index >= total) ”
  &&  “ (TurtleInstance board_l n c1 c2 c3 c4 ) ”
  &&  “ (TurtleLayout c1 c2 c3 c4 stride1 stride2 stride3 total ) ”
  &&  “ (1 <= total) ”
  &&  “ (total <= 2825761) ”
  &&  “ (0 <= index) ”
  &&  “ (index <= total) ”
  &&  “ (TurtleTablePrefix board_l values c1 c2 c3 c4 index ) ”
  &&  (((table + ((total - 1 ) * sizeof(INT)))) # Int  |-> (Znth (total - 1 ) values 0))
  **  (IntArray.missing_i table (total - 1 ) 0 total values )
  **  (IntArray.full board n board_l )
.

Module Type VC_Correct.


Axiom proof_of_count_cards_safety_wit_1 : count_cards_safety_wit_1.
Axiom proof_of_count_cards_safety_wit_2 : count_cards_safety_wit_2.
Axiom proof_of_count_cards_safety_wit_3 : count_cards_safety_wit_3.
Axiom proof_of_count_cards_safety_wit_4 : count_cards_safety_wit_4.
Axiom proof_of_count_cards_safety_wit_5 : count_cards_safety_wit_5.
Axiom proof_of_count_cards_safety_wit_6 : count_cards_safety_wit_6.
Axiom proof_of_count_cards_safety_wit_7 : count_cards_safety_wit_7.
Axiom proof_of_count_cards_safety_wit_8 : count_cards_safety_wit_8.
Axiom proof_of_count_cards_safety_wit_9 : count_cards_safety_wit_9.
Axiom proof_of_count_cards_safety_wit_10 : count_cards_safety_wit_10.
Axiom proof_of_count_cards_safety_wit_11 : count_cards_safety_wit_11.
Axiom proof_of_count_cards_safety_wit_12 : count_cards_safety_wit_12.
Axiom proof_of_count_cards_safety_wit_13 : count_cards_safety_wit_13.
Axiom proof_of_count_cards_safety_wit_14 : count_cards_safety_wit_14.
Axiom proof_of_count_cards_entail_wit_1 : count_cards_entail_wit_1.
Axiom proof_of_count_cards_entail_wit_2 : count_cards_entail_wit_2.
Axiom proof_of_count_cards_entail_wit_3 : count_cards_entail_wit_3.
Axiom proof_of_count_cards_entail_wit_4 : count_cards_entail_wit_4.
Axiom proof_of_count_cards_entail_wit_5 : count_cards_entail_wit_5.
Axiom proof_of_count_cards_return_wit_1 : count_cards_return_wit_1.
Axiom proof_of_count_cards_partial_solve_wit_1 : count_cards_partial_solve_wit_1.
Axiom proof_of_count_cards_partial_solve_wit_2 : count_cards_partial_solve_wit_2.
Axiom proof_of_count_cards_partial_solve_wit_3 : count_cards_partial_solve_wit_3.
Axiom proof_of_count_cards_partial_solve_wit_4 : count_cards_partial_solve_wit_4.
Axiom proof_of_turtle_predecessor_safety_wit_1 : turtle_predecessor_safety_wit_1.
Axiom proof_of_turtle_predecessor_safety_wit_2 : turtle_predecessor_safety_wit_2.
Axiom proof_of_turtle_predecessor_safety_wit_3 : turtle_predecessor_safety_wit_3.
Axiom proof_of_turtle_predecessor_return_wit_1 : turtle_predecessor_return_wit_1.
Axiom proof_of_turtle_predecessor_return_wit_2 : turtle_predecessor_return_wit_2.
Axiom proof_of_turtle_predecessor_partial_solve_wit_1 : turtle_predecessor_partial_solve_wit_1.
Axiom proof_of_turtle_cell_safety_wit_1 : turtle_cell_safety_wit_1.
Axiom proof_of_turtle_cell_safety_wit_2 : turtle_cell_safety_wit_2.
Axiom proof_of_turtle_cell_safety_wit_3 : turtle_cell_safety_wit_3.
Axiom proof_of_turtle_cell_safety_wit_4 : turtle_cell_safety_wit_4.
Axiom proof_of_turtle_cell_safety_wit_5 : turtle_cell_safety_wit_5.
Axiom proof_of_turtle_cell_safety_wit_6 : turtle_cell_safety_wit_6.
Axiom proof_of_turtle_cell_safety_wit_7 : turtle_cell_safety_wit_7.
Axiom proof_of_turtle_cell_safety_wit_8 : turtle_cell_safety_wit_8.
Axiom proof_of_turtle_cell_safety_wit_9 : turtle_cell_safety_wit_9.
Axiom proof_of_turtle_cell_safety_wit_10 : turtle_cell_safety_wit_10.
Axiom proof_of_turtle_cell_safety_wit_11 : turtle_cell_safety_wit_11.
Axiom proof_of_turtle_cell_safety_wit_12 : turtle_cell_safety_wit_12.
Axiom proof_of_turtle_cell_safety_wit_13 : turtle_cell_safety_wit_13.
Axiom proof_of_turtle_cell_safety_wit_14 : turtle_cell_safety_wit_14.
Axiom proof_of_turtle_cell_safety_wit_15 : turtle_cell_safety_wit_15.
Axiom proof_of_turtle_cell_safety_wit_16 : turtle_cell_safety_wit_16.
Axiom proof_of_turtle_cell_safety_wit_17 : turtle_cell_safety_wit_17.
Axiom proof_of_turtle_cell_safety_wit_18 : turtle_cell_safety_wit_18.
Axiom proof_of_turtle_cell_safety_wit_19 : turtle_cell_safety_wit_19.
Axiom proof_of_turtle_cell_safety_wit_20 : turtle_cell_safety_wit_20.
Axiom proof_of_turtle_cell_safety_wit_21 : turtle_cell_safety_wit_21.
Axiom proof_of_turtle_cell_safety_wit_22 : turtle_cell_safety_wit_22.
Axiom proof_of_turtle_cell_safety_wit_23 : turtle_cell_safety_wit_23.
Axiom proof_of_turtle_cell_safety_wit_24 : turtle_cell_safety_wit_24.
Axiom proof_of_turtle_cell_safety_wit_25 : turtle_cell_safety_wit_25.
Axiom proof_of_turtle_cell_return_wit_1 : turtle_cell_return_wit_1.
Axiom proof_of_turtle_cell_return_wit_2 : turtle_cell_return_wit_2.
Axiom proof_of_turtle_cell_return_wit_3 : turtle_cell_return_wit_3.
Axiom proof_of_turtle_cell_return_wit_4 : turtle_cell_return_wit_4.
Axiom proof_of_turtle_cell_return_wit_5 : turtle_cell_return_wit_5.
Axiom proof_of_turtle_cell_return_wit_6 : turtle_cell_return_wit_6.
Axiom proof_of_turtle_cell_return_wit_7 : turtle_cell_return_wit_7.
Axiom proof_of_turtle_cell_return_wit_8 : turtle_cell_return_wit_8.
Axiom proof_of_turtle_cell_return_wit_9 : turtle_cell_return_wit_9.
Axiom proof_of_turtle_cell_return_wit_10 : turtle_cell_return_wit_10.
Axiom proof_of_turtle_cell_return_wit_11 : turtle_cell_return_wit_11.
Axiom proof_of_turtle_cell_return_wit_12 : turtle_cell_return_wit_12.
Axiom proof_of_turtle_cell_return_wit_13 : turtle_cell_return_wit_13.
Axiom proof_of_turtle_cell_return_wit_14 : turtle_cell_return_wit_14.
Axiom proof_of_turtle_cell_return_wit_15 : turtle_cell_return_wit_15.
Axiom proof_of_turtle_cell_return_wit_16 : turtle_cell_return_wit_16.
Axiom proof_of_turtle_cell_partial_solve_wit_1_pure : turtle_cell_partial_solve_wit_1_pure.
Axiom proof_of_turtle_cell_partial_solve_wit_1 : turtle_cell_partial_solve_wit_1.
Axiom proof_of_turtle_cell_partial_solve_wit_2_pure : turtle_cell_partial_solve_wit_2_pure.
Axiom proof_of_turtle_cell_partial_solve_wit_2 : turtle_cell_partial_solve_wit_2.
Axiom proof_of_turtle_cell_partial_solve_wit_3_pure : turtle_cell_partial_solve_wit_3_pure.
Axiom proof_of_turtle_cell_partial_solve_wit_3 : turtle_cell_partial_solve_wit_3.
Axiom proof_of_turtle_cell_partial_solve_wit_4_pure : turtle_cell_partial_solve_wit_4_pure.
Axiom proof_of_turtle_cell_partial_solve_wit_4 : turtle_cell_partial_solve_wit_4.
Axiom proof_of_turtle_cell_partial_solve_wit_5_pure : turtle_cell_partial_solve_wit_5_pure.
Axiom proof_of_turtle_cell_partial_solve_wit_5 : turtle_cell_partial_solve_wit_5.
Axiom proof_of_turtle_cell_partial_solve_wit_6_pure : turtle_cell_partial_solve_wit_6_pure.
Axiom proof_of_turtle_cell_partial_solve_wit_6 : turtle_cell_partial_solve_wit_6.
Axiom proof_of_turtle_cell_partial_solve_wit_7_pure : turtle_cell_partial_solve_wit_7_pure.
Axiom proof_of_turtle_cell_partial_solve_wit_7 : turtle_cell_partial_solve_wit_7.
Axiom proof_of_turtle_cell_partial_solve_wit_8_pure : turtle_cell_partial_solve_wit_8_pure.
Axiom proof_of_turtle_cell_partial_solve_wit_8 : turtle_cell_partial_solve_wit_8.
Axiom proof_of_turtle_cell_partial_solve_wit_9_pure : turtle_cell_partial_solve_wit_9_pure.
Axiom proof_of_turtle_cell_partial_solve_wit_9 : turtle_cell_partial_solve_wit_9.
Axiom proof_of_turtle_cell_partial_solve_wit_10_pure : turtle_cell_partial_solve_wit_10_pure.
Axiom proof_of_turtle_cell_partial_solve_wit_10 : turtle_cell_partial_solve_wit_10.
Axiom proof_of_turtle_cell_partial_solve_wit_11_pure : turtle_cell_partial_solve_wit_11_pure.
Axiom proof_of_turtle_cell_partial_solve_wit_11 : turtle_cell_partial_solve_wit_11.
Axiom proof_of_turtle_cell_partial_solve_wit_12_pure : turtle_cell_partial_solve_wit_12_pure.
Axiom proof_of_turtle_cell_partial_solve_wit_12 : turtle_cell_partial_solve_wit_12.
Axiom proof_of_turtle_cell_partial_solve_wit_13_pure : turtle_cell_partial_solve_wit_13_pure.
Axiom proof_of_turtle_cell_partial_solve_wit_13 : turtle_cell_partial_solve_wit_13.
Axiom proof_of_turtle_cell_partial_solve_wit_14_pure : turtle_cell_partial_solve_wit_14_pure.
Axiom proof_of_turtle_cell_partial_solve_wit_14 : turtle_cell_partial_solve_wit_14.
Axiom proof_of_turtle_cell_partial_solve_wit_15_pure : turtle_cell_partial_solve_wit_15_pure.
Axiom proof_of_turtle_cell_partial_solve_wit_15 : turtle_cell_partial_solve_wit_15.
Axiom proof_of_turtle_chess_safety_wit_1 : turtle_chess_safety_wit_1.
Axiom proof_of_turtle_chess_safety_wit_2 : turtle_chess_safety_wit_2.
Axiom proof_of_turtle_chess_safety_wit_3 : turtle_chess_safety_wit_3.
Axiom proof_of_turtle_chess_safety_wit_4 : turtle_chess_safety_wit_4.
Axiom proof_of_turtle_chess_safety_wit_5 : turtle_chess_safety_wit_5.
Axiom proof_of_turtle_chess_safety_wit_6 : turtle_chess_safety_wit_6.
Axiom proof_of_turtle_chess_safety_wit_7 : turtle_chess_safety_wit_7.
Axiom proof_of_turtle_chess_safety_wit_8 : turtle_chess_safety_wit_8.
Axiom proof_of_turtle_chess_safety_wit_9 : turtle_chess_safety_wit_9.
Axiom proof_of_turtle_chess_safety_wit_10 : turtle_chess_safety_wit_10.
Axiom proof_of_turtle_chess_safety_wit_11 : turtle_chess_safety_wit_11.
Axiom proof_of_turtle_chess_safety_wit_12 : turtle_chess_safety_wit_12.
Axiom proof_of_turtle_chess_safety_wit_13 : turtle_chess_safety_wit_13.
Axiom proof_of_turtle_chess_safety_wit_14 : turtle_chess_safety_wit_14.
Axiom proof_of_turtle_chess_safety_wit_15 : turtle_chess_safety_wit_15.
Axiom proof_of_turtle_chess_safety_wit_16 : turtle_chess_safety_wit_16.
Axiom proof_of_turtle_chess_safety_wit_17 : turtle_chess_safety_wit_17.
Axiom proof_of_turtle_chess_safety_wit_18 : turtle_chess_safety_wit_18.
Axiom proof_of_turtle_chess_safety_wit_19 : turtle_chess_safety_wit_19.
Axiom proof_of_turtle_chess_safety_wit_20 : turtle_chess_safety_wit_20.
Axiom proof_of_turtle_chess_safety_wit_21 : turtle_chess_safety_wit_21.
Axiom proof_of_turtle_chess_safety_wit_22 : turtle_chess_safety_wit_22.
Axiom proof_of_turtle_chess_safety_wit_23 : turtle_chess_safety_wit_23.
Axiom proof_of_turtle_chess_safety_wit_24 : turtle_chess_safety_wit_24.
Axiom proof_of_turtle_chess_safety_wit_25 : turtle_chess_safety_wit_25.
Axiom proof_of_turtle_chess_safety_wit_26 : turtle_chess_safety_wit_26.
Axiom proof_of_turtle_chess_safety_wit_27 : turtle_chess_safety_wit_27.
Axiom proof_of_turtle_chess_safety_wit_28 : turtle_chess_safety_wit_28.
Axiom proof_of_turtle_chess_safety_wit_29 : turtle_chess_safety_wit_29.
Axiom proof_of_turtle_chess_safety_wit_30 : turtle_chess_safety_wit_30.
Axiom proof_of_turtle_chess_safety_wit_31 : turtle_chess_safety_wit_31.
Axiom proof_of_turtle_chess_safety_wit_32 : turtle_chess_safety_wit_32.
Axiom proof_of_turtle_chess_safety_wit_33 : turtle_chess_safety_wit_33.
Axiom proof_of_turtle_chess_safety_wit_34 : turtle_chess_safety_wit_34.
Axiom proof_of_turtle_chess_safety_wit_35 : turtle_chess_safety_wit_35.
Axiom proof_of_turtle_chess_safety_wit_36 : turtle_chess_safety_wit_36.
Axiom proof_of_turtle_chess_safety_wit_37 : turtle_chess_safety_wit_37.
Axiom proof_of_turtle_chess_safety_wit_38 : turtle_chess_safety_wit_38.
Axiom proof_of_turtle_chess_safety_wit_39 : turtle_chess_safety_wit_39.
Axiom proof_of_turtle_chess_entail_wit_1 : turtle_chess_entail_wit_1.
Axiom proof_of_turtle_chess_entail_wit_2 : turtle_chess_entail_wit_2.
Axiom proof_of_turtle_chess_entail_wit_3 : turtle_chess_entail_wit_3.
Axiom proof_of_turtle_chess_entail_wit_4 : turtle_chess_entail_wit_4.
Axiom proof_of_turtle_chess_entail_wit_5 : turtle_chess_entail_wit_5.
Axiom proof_of_turtle_chess_return_wit_1 : turtle_chess_return_wit_1.
Axiom proof_of_turtle_chess_partial_solve_wit_1 : turtle_chess_partial_solve_wit_1.
Axiom proof_of_turtle_chess_partial_solve_wit_2 : turtle_chess_partial_solve_wit_2.
Axiom proof_of_turtle_chess_partial_solve_wit_3_pure : turtle_chess_partial_solve_wit_3_pure.
Axiom proof_of_turtle_chess_partial_solve_wit_3 : turtle_chess_partial_solve_wit_3.
Axiom proof_of_turtle_chess_partial_solve_wit_4 : turtle_chess_partial_solve_wit_4.
Axiom proof_of_turtle_chess_partial_solve_wit_5 : turtle_chess_partial_solve_wit_5.

End VC_Correct.
