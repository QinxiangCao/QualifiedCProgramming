From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2003.P1039 Require Import P1039_c_program.
From SimpleC.Verification Require Import array2_strategy_goal.
From SimpleC.Verification Require Import array2_strategy_proof.
From SimpleC.EE.LLM_bench.NOIP.y2003.P1039 Require Import P1039_c_program_spec.
Import P1039_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2003.P1039.P1039_lib.
Local Open Scope sac_scope.

(*----- Function p1039_is_possible -----*)

Definition p1039_is_possible_safety_wit_1 :=
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= statement_count)) (PreH2 : (statement_count <= 100)) (PreH3 : (1 <= person_count)) (PreH4 : (person_count <= 20)) (PreH5 : (0 <= liar_count)) (PreH6 : (liar_count <= person_count)) (PreH7 : (0 <= guilty)) (PreH8 : (guilty < person_count)) (PreH9 : (0 <= day)) (PreH10 : (day < 7)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((((((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)) /\ (0 <= (Znth 1 (Znth i rows inhabitant) 0))) /\ ((Znth 1 (Znth i rows inhabitant) 0) <= 2)) /\ (0 <= (Znth 2 (Znth i rows inhabitant) 0))) /\ ((((Znth 1 (Znth i rows inhabitant) 0) = 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < 7)) \/ (((Znth 1 (Znth i rows inhabitant) 0) <> 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < person_count)))))),
  ((( &( "forced_liars" ) )) # Int  |->_)
  **  ((( &( "statements" ) )) # Ptr  |-> statements)
  **  ((( &( "statement_count" ) )) # Int  |-> statement_count)
  **  ((( &( "person_count" ) )) # Int  |-> person_count)
  **  ((( &( "liar_count" ) )) # Int  |-> liar_count)
  **  ((( &( "guilty" ) )) # Int  |-> guilty)
  **  ((( &( "day" ) )) # Int  |-> day)
  **  (IntArray2.full statements statement_count 3 rows )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p1039_is_possible_safety_wit_2 :=
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= statement_count)) (PreH2 : (statement_count <= 100)) (PreH3 : (1 <= person_count)) (PreH4 : (person_count <= 20)) (PreH5 : (0 <= liar_count)) (PreH6 : (liar_count <= person_count)) (PreH7 : (0 <= guilty)) (PreH8 : (guilty < person_count)) (PreH9 : (0 <= day)) (PreH10 : (day < 7)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((((((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)) /\ (0 <= (Znth 1 (Znth i rows inhabitant) 0))) /\ ((Znth 1 (Znth i rows inhabitant) 0) <= 2)) /\ (0 <= (Znth 2 (Znth i rows inhabitant) 0))) /\ ((((Znth 1 (Znth i rows inhabitant) 0) = 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < 7)) \/ (((Znth 1 (Znth i rows inhabitant) 0) <> 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < person_count)))))),
  ((( &( "forced_truthful" ) )) # Int  |->_)
  **  ((( &( "forced_liars" ) )) # Int  |-> 0)
  **  ((( &( "statements" ) )) # Ptr  |-> statements)
  **  ((( &( "statement_count" ) )) # Int  |-> statement_count)
  **  ((( &( "person_count" ) )) # Int  |-> person_count)
  **  ((( &( "liar_count" ) )) # Int  |-> liar_count)
  **  ((( &( "guilty" ) )) # Int  |-> guilty)
  **  ((( &( "day" ) )) # Int  |-> day)
  **  (IntArray2.full statements statement_count 3 rows )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p1039_is_possible_safety_wit_3 :=
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= statement_count)) (PreH2 : (statement_count <= 100)) (PreH3 : (1 <= person_count)) (PreH4 : (person_count <= 20)) (PreH5 : (0 <= liar_count)) (PreH6 : (liar_count <= person_count)) (PreH7 : (0 <= guilty)) (PreH8 : (guilty < person_count)) (PreH9 : (0 <= day)) (PreH10 : (day < 7)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((((((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)) /\ (0 <= (Znth 1 (Znth i rows inhabitant) 0))) /\ ((Znth 1 (Znth i rows inhabitant) 0) <= 2)) /\ (0 <= (Znth 2 (Znth i rows inhabitant) 0))) /\ ((((Znth 1 (Znth i rows inhabitant) 0) = 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < 7)) \/ (((Znth 1 (Znth i rows inhabitant) 0) <> 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < person_count)))))),
  ((( &( "person" ) )) # Int  |->_)
  **  ((( &( "forced_truthful" ) )) # Int  |-> 0)
  **  ((( &( "forced_liars" ) )) # Int  |-> 0)
  **  ((( &( "statements" ) )) # Ptr  |-> statements)
  **  ((( &( "statement_count" ) )) # Int  |-> statement_count)
  **  ((( &( "person_count" ) )) # Int  |-> person_count)
  **  ((( &( "liar_count" ) )) # Int  |-> liar_count)
  **  ((( &( "guilty" ) )) # Int  |-> guilty)
  **  ((( &( "day" ) )) # Int  |-> day)
  **  (IntArray2.full statements statement_count 3 rows )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p1039_is_possible_safety_wit_4 :=
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (person: Z) (forced_liars: Z) (forced_truthful: Z)  `(Inhabited (@list Z)) (PreH1 : (person < person_count)) (PreH2 : (0 <= statement_count)) (PreH3 : (statement_count <= 100)) (PreH4 : (1 <= person_count)) (PreH5 : (person_count <= 20)) (PreH6 : (0 <= person)) (PreH7 : (person <= person_count)) (PreH8 : (0 <= forced_liars)) (PreH9 : (forced_liars <= person)) (PreH10 : (0 <= forced_truthful)) (PreH11 : (forced_truthful <= person)) (PreH12 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH13 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH14 : (NoConflict rows guilty day person )) (PreH15 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)))),
  ((( &( "said_true" ) )) # Int  |->_)
  **  ((( &( "statements" ) )) # Ptr  |-> statements)
  **  ((( &( "statement_count" ) )) # Int  |-> statement_count)
  **  ((( &( "person_count" ) )) # Int  |-> person_count)
  **  ((( &( "liar_count" ) )) # Int  |-> liar_count)
  **  ((( &( "guilty" ) )) # Int  |-> guilty)
  **  ((( &( "day" ) )) # Int  |-> day)
  **  ((( &( "person" ) )) # Int  |-> person)
  **  ((( &( "forced_liars" ) )) # Int  |-> forced_liars)
  **  ((( &( "forced_truthful" ) )) # Int  |-> forced_truthful)
  **  (IntArray2.full statements statement_count 3 rows )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p1039_is_possible_safety_wit_5 :=
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (person: Z) (forced_liars: Z) (forced_truthful: Z)  `(Inhabited (@list Z)) (PreH1 : (person < person_count)) (PreH2 : (0 <= statement_count)) (PreH3 : (statement_count <= 100)) (PreH4 : (1 <= person_count)) (PreH5 : (person_count <= 20)) (PreH6 : (0 <= person)) (PreH7 : (person <= person_count)) (PreH8 : (0 <= forced_liars)) (PreH9 : (forced_liars <= person)) (PreH10 : (0 <= forced_truthful)) (PreH11 : (forced_truthful <= person)) (PreH12 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH13 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH14 : (NoConflict rows guilty day person )) (PreH15 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)))),
  ((( &( "said_false" ) )) # Int  |->_)
  **  ((( &( "said_true" ) )) # Int  |-> 0)
  **  ((( &( "statements" ) )) # Ptr  |-> statements)
  **  ((( &( "statement_count" ) )) # Int  |-> statement_count)
  **  ((( &( "person_count" ) )) # Int  |-> person_count)
  **  ((( &( "liar_count" ) )) # Int  |-> liar_count)
  **  ((( &( "guilty" ) )) # Int  |-> guilty)
  **  ((( &( "day" ) )) # Int  |-> day)
  **  ((( &( "person" ) )) # Int  |-> person)
  **  ((( &( "forced_liars" ) )) # Int  |-> forced_liars)
  **  ((( &( "forced_truthful" ) )) # Int  |-> forced_truthful)
  **  (IntArray2.full statements statement_count 3 rows )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p1039_is_possible_safety_wit_6 :=
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (person: Z) (forced_liars: Z) (forced_truthful: Z)  `(Inhabited (@list Z)) (PreH1 : (person < person_count)) (PreH2 : (0 <= statement_count)) (PreH3 : (statement_count <= 100)) (PreH4 : (1 <= person_count)) (PreH5 : (person_count <= 20)) (PreH6 : (0 <= person)) (PreH7 : (person <= person_count)) (PreH8 : (0 <= forced_liars)) (PreH9 : (forced_liars <= person)) (PreH10 : (0 <= forced_truthful)) (PreH11 : (forced_truthful <= person)) (PreH12 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH13 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH14 : (NoConflict rows guilty day person )) (PreH15 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "said_false" ) )) # Int  |-> 0)
  **  ((( &( "said_true" ) )) # Int  |-> 0)
  **  ((( &( "statements" ) )) # Ptr  |-> statements)
  **  ((( &( "statement_count" ) )) # Int  |-> statement_count)
  **  ((( &( "person_count" ) )) # Int  |-> person_count)
  **  ((( &( "liar_count" ) )) # Int  |-> liar_count)
  **  ((( &( "guilty" ) )) # Int  |-> guilty)
  **  ((( &( "day" ) )) # Int  |-> day)
  **  ((( &( "person" ) )) # Int  |-> person)
  **  ((( &( "forced_liars" ) )) # Int  |-> forced_liars)
  **  ((( &( "forced_truthful" ) )) # Int  |-> forced_truthful)
  **  (IntArray2.full statements statement_count 3 rows )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p1039_is_possible_safety_wit_7 :=
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (i < statement_count)) (PreH2 : (0 <= statement_count)) (PreH3 : (statement_count <= 100)) (PreH4 : (1 <= person_count)) (PreH5 : (person_count <= 20)) (PreH6 : (0 <= person)) (PreH7 : (person < person_count)) (PreH8 : (0 <= i)) (PreH9 : (i <= statement_count)) (PreH10 : (0 <= forced_liars)) (PreH11 : (forced_liars <= person)) (PreH12 : (0 <= forced_truthful)) (PreH13 : (forced_truthful <= person)) (PreH14 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH15 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH16 : (NoConflict rows guilty day person )) (PreH17 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH18 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH19 : (0 <= said_true)) (PreH20 : (said_true <= 1)) (PreH21 : (0 <= said_false)) (PreH22 : (said_false <= 1)) (PreH23 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  ((( &( "statements" ) )) # Ptr  |-> statements)
  **  ((( &( "statement_count" ) )) # Int  |-> statement_count)
  **  ((( &( "person_count" ) )) # Int  |-> person_count)
  **  ((( &( "liar_count" ) )) # Int  |-> liar_count)
  **  ((( &( "guilty" ) )) # Int  |-> guilty)
  **  ((( &( "day" ) )) # Int  |-> day)
  **  ((( &( "person" ) )) # Int  |-> person)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "forced_liars" ) )) # Int  |-> forced_liars)
  **  ((( &( "forced_truthful" ) )) # Int  |-> forced_truthful)
  **  ((( &( "said_true" ) )) # Int  |-> said_true)
  **  ((( &( "said_false" ) )) # Int  |-> said_false)
  **  (IntArray2.full statements statement_count 3 rows )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p1039_is_possible_safety_wit_8 :=
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (0) ((Znth i rows inhabitant)) (0)) = person)) (PreH2 : (i < statement_count)) (PreH3 : (0 <= statement_count)) (PreH4 : (statement_count <= 100)) (PreH5 : (1 <= person_count)) (PreH6 : (person_count <= 20)) (PreH7 : (0 <= person)) (PreH8 : (person < person_count)) (PreH9 : (0 <= i)) (PreH10 : (i <= statement_count)) (PreH11 : (0 <= forced_liars)) (PreH12 : (forced_liars <= person)) (PreH13 : (0 <= forced_truthful)) (PreH14 : (forced_truthful <= person)) (PreH15 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH16 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH17 : (NoConflict rows guilty day person )) (PreH18 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH19 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH20 : (0 <= said_true)) (PreH21 : (said_true <= 1)) (PreH22 : (0 <= said_false)) (PreH23 : (said_false <= 1)) (PreH24 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  ((( &( "kind" ) )) # Int  |->_)
  **  (IntArray2.full statements statement_count 3 rows )
  **  ((( &( "statements" ) )) # Ptr  |-> statements)
  **  ((( &( "statement_count" ) )) # Int  |-> statement_count)
  **  ((( &( "person_count" ) )) # Int  |-> person_count)
  **  ((( &( "liar_count" ) )) # Int  |-> liar_count)
  **  ((( &( "guilty" ) )) # Int  |-> guilty)
  **  ((( &( "day" ) )) # Int  |-> day)
  **  ((( &( "person" ) )) # Int  |-> person)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "forced_liars" ) )) # Int  |-> forced_liars)
  **  ((( &( "forced_truthful" ) )) # Int  |-> forced_truthful)
  **  ((( &( "said_true" ) )) # Int  |-> said_true)
  **  ((( &( "said_false" ) )) # Int  |-> said_false)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p1039_is_possible_safety_wit_9 :=
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (0) ((Znth i rows inhabitant)) (0)) = person)) (PreH2 : (i < statement_count)) (PreH3 : (0 <= statement_count)) (PreH4 : (statement_count <= 100)) (PreH5 : (1 <= person_count)) (PreH6 : (person_count <= 20)) (PreH7 : (0 <= person)) (PreH8 : (person < person_count)) (PreH9 : (0 <= i)) (PreH10 : (i <= statement_count)) (PreH11 : (0 <= forced_liars)) (PreH12 : (forced_liars <= person)) (PreH13 : (0 <= forced_truthful)) (PreH14 : (forced_truthful <= person)) (PreH15 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH16 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH17 : (NoConflict rows guilty day person )) (PreH18 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH19 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH20 : (0 <= said_true)) (PreH21 : (said_true <= 1)) (PreH22 : (0 <= said_false)) (PreH23 : (said_false <= 1)) (PreH24 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  ((( &( "subject" ) )) # Int  |->_)
  **  (IntArray2.full statements statement_count 3 rows )
  **  ((( &( "kind" ) )) # Int  |-> ((@Znth Z) (1) ((Znth i rows inhabitant)) (0)))
  **  ((( &( "statements" ) )) # Ptr  |-> statements)
  **  ((( &( "statement_count" ) )) # Int  |-> statement_count)
  **  ((( &( "person_count" ) )) # Int  |-> person_count)
  **  ((( &( "liar_count" ) )) # Int  |-> liar_count)
  **  ((( &( "guilty" ) )) # Int  |-> guilty)
  **  ((( &( "day" ) )) # Int  |-> day)
  **  ((( &( "person" ) )) # Int  |-> person)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "forced_liars" ) )) # Int  |-> forced_liars)
  **  ((( &( "forced_truthful" ) )) # Int  |-> forced_truthful)
  **  ((( &( "said_true" ) )) # Int  |-> said_true)
  **  ((( &( "said_false" ) )) # Int  |-> said_false)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p1039_is_possible_safety_wit_10 :=
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (0) ((Znth i rows inhabitant)) (0)) = person)) (PreH2 : (i < statement_count)) (PreH3 : (0 <= statement_count)) (PreH4 : (statement_count <= 100)) (PreH5 : (1 <= person_count)) (PreH6 : (person_count <= 20)) (PreH7 : (0 <= person)) (PreH8 : (person < person_count)) (PreH9 : (0 <= i)) (PreH10 : (i <= statement_count)) (PreH11 : (0 <= forced_liars)) (PreH12 : (forced_liars <= person)) (PreH13 : (0 <= forced_truthful)) (PreH14 : (forced_truthful <= person)) (PreH15 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH16 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH17 : (NoConflict rows guilty day person )) (PreH18 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH19 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH20 : (0 <= said_true)) (PreH21 : (said_true <= 1)) (PreH22 : (0 <= said_false)) (PreH23 : (said_false <= 1)) (PreH24 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  ((( &( "holds" ) )) # Int  |->_)
  **  (IntArray2.full statements statement_count 3 rows )
  **  ((( &( "subject" ) )) # Int  |-> ((@Znth Z) (2) ((Znth i rows inhabitant)) (0)))
  **  ((( &( "kind" ) )) # Int  |-> ((@Znth Z) (1) ((Znth i rows inhabitant)) (0)))
  **  ((( &( "statements" ) )) # Ptr  |-> statements)
  **  ((( &( "statement_count" ) )) # Int  |-> statement_count)
  **  ((( &( "person_count" ) )) # Int  |-> person_count)
  **  ((( &( "liar_count" ) )) # Int  |-> liar_count)
  **  ((( &( "guilty" ) )) # Int  |-> guilty)
  **  ((( &( "day" ) )) # Int  |-> day)
  **  ((( &( "person" ) )) # Int  |-> person)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "forced_liars" ) )) # Int  |-> forced_liars)
  **  ((( &( "forced_truthful" ) )) # Int  |-> forced_truthful)
  **  ((( &( "said_true" ) )) # Int  |-> said_true)
  **  ((( &( "said_false" ) )) # Int  |-> said_false)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p1039_is_possible_safety_wit_11 :=
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) <> 2)) (PreH2 : (((@Znth Z) (0) ((Znth i rows inhabitant)) (0)) = person)) (PreH3 : (i < statement_count)) (PreH4 : (0 <= statement_count)) (PreH5 : (statement_count <= 100)) (PreH6 : (1 <= person_count)) (PreH7 : (person_count <= 20)) (PreH8 : (0 <= person)) (PreH9 : (person < person_count)) (PreH10 : (0 <= i)) (PreH11 : (i <= statement_count)) (PreH12 : (0 <= forced_liars)) (PreH13 : (forced_liars <= person)) (PreH14 : (0 <= forced_truthful)) (PreH15 : (forced_truthful <= person)) (PreH16 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH17 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH18 : (NoConflict rows guilty day person )) (PreH19 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH20 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH21 : (0 <= said_true)) (PreH22 : (said_true <= 1)) (PreH23 : (0 <= said_false)) (PreH24 : (said_false <= 1)) (PreH25 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  ((( &( "holds" ) )) # Int  |->_)
  **  (IntArray2.full statements statement_count 3 rows )
  **  ((( &( "subject" ) )) # Int  |-> ((@Znth Z) (2) ((Znth i rows inhabitant)) (0)))
  **  ((( &( "kind" ) )) # Int  |-> ((@Znth Z) (1) ((Znth i rows inhabitant)) (0)))
  **  ((( &( "statements" ) )) # Ptr  |-> statements)
  **  ((( &( "statement_count" ) )) # Int  |-> statement_count)
  **  ((( &( "person_count" ) )) # Int  |-> person_count)
  **  ((( &( "liar_count" ) )) # Int  |-> liar_count)
  **  ((( &( "guilty" ) )) # Int  |-> guilty)
  **  ((( &( "day" ) )) # Int  |-> day)
  **  ((( &( "person" ) )) # Int  |-> person)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "forced_liars" ) )) # Int  |-> forced_liars)
  **  ((( &( "forced_truthful" ) )) # Int  |-> forced_truthful)
  **  ((( &( "said_true" ) )) # Int  |-> said_true)
  **  ((( &( "said_false" ) )) # Int  |-> said_false)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p1039_is_possible_safety_wit_12 :=
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (2) ((Znth i rows inhabitant)) (0)) = day)) (PreH2 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) = 2)) (PreH3 : (((@Znth Z) (0) ((Znth i rows inhabitant)) (0)) = person)) (PreH4 : (i < statement_count)) (PreH5 : (0 <= statement_count)) (PreH6 : (statement_count <= 100)) (PreH7 : (1 <= person_count)) (PreH8 : (person_count <= 20)) (PreH9 : (0 <= person)) (PreH10 : (person < person_count)) (PreH11 : (0 <= i)) (PreH12 : (i <= statement_count)) (PreH13 : (0 <= forced_liars)) (PreH14 : (forced_liars <= person)) (PreH15 : (0 <= forced_truthful)) (PreH16 : (forced_truthful <= person)) (PreH17 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH18 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH19 : (NoConflict rows guilty day person )) (PreH20 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH21 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH22 : (0 <= said_true)) (PreH23 : (said_true <= 1)) (PreH24 : (0 <= said_false)) (PreH25 : (said_false <= 1)) (PreH26 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  ((( &( "holds" ) )) # Int  |-> 1)
  **  (IntArray2.full statements statement_count 3 rows )
  **  ((( &( "subject" ) )) # Int  |-> ((@Znth Z) (2) ((Znth i rows inhabitant)) (0)))
  **  ((( &( "kind" ) )) # Int  |-> ((@Znth Z) (1) ((Znth i rows inhabitant)) (0)))
  **  ((( &( "statements" ) )) # Ptr  |-> statements)
  **  ((( &( "statement_count" ) )) # Int  |-> statement_count)
  **  ((( &( "person_count" ) )) # Int  |-> person_count)
  **  ((( &( "liar_count" ) )) # Int  |-> liar_count)
  **  ((( &( "guilty" ) )) # Int  |-> guilty)
  **  ((( &( "day" ) )) # Int  |-> day)
  **  ((( &( "person" ) )) # Int  |-> person)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "forced_liars" ) )) # Int  |-> forced_liars)
  **  ((( &( "forced_truthful" ) )) # Int  |-> forced_truthful)
  **  ((( &( "said_true" ) )) # Int  |-> said_true)
  **  ((( &( "said_false" ) )) # Int  |-> said_false)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p1039_is_possible_safety_wit_13 :=
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (2) ((Znth i rows inhabitant)) (0)) <> guilty)) (PreH2 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) = 1)) (PreH3 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) <> 2)) (PreH4 : (((@Znth Z) (0) ((Znth i rows inhabitant)) (0)) = person)) (PreH5 : (i < statement_count)) (PreH6 : (0 <= statement_count)) (PreH7 : (statement_count <= 100)) (PreH8 : (1 <= person_count)) (PreH9 : (person_count <= 20)) (PreH10 : (0 <= person)) (PreH11 : (person < person_count)) (PreH12 : (0 <= i)) (PreH13 : (i <= statement_count)) (PreH14 : (0 <= forced_liars)) (PreH15 : (forced_liars <= person)) (PreH16 : (0 <= forced_truthful)) (PreH17 : (forced_truthful <= person)) (PreH18 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH19 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH20 : (NoConflict rows guilty day person )) (PreH21 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH22 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH23 : (0 <= said_true)) (PreH24 : (said_true <= 1)) (PreH25 : (0 <= said_false)) (PreH26 : (said_false <= 1)) (PreH27 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  ((( &( "holds" ) )) # Int  |-> 1)
  **  (IntArray2.full statements statement_count 3 rows )
  **  ((( &( "subject" ) )) # Int  |-> ((@Znth Z) (2) ((Znth i rows inhabitant)) (0)))
  **  ((( &( "kind" ) )) # Int  |-> ((@Znth Z) (1) ((Znth i rows inhabitant)) (0)))
  **  ((( &( "statements" ) )) # Ptr  |-> statements)
  **  ((( &( "statement_count" ) )) # Int  |-> statement_count)
  **  ((( &( "person_count" ) )) # Int  |-> person_count)
  **  ((( &( "liar_count" ) )) # Int  |-> liar_count)
  **  ((( &( "guilty" ) )) # Int  |-> guilty)
  **  ((( &( "day" ) )) # Int  |-> day)
  **  ((( &( "person" ) )) # Int  |-> person)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "forced_liars" ) )) # Int  |-> forced_liars)
  **  ((( &( "forced_truthful" ) )) # Int  |-> forced_truthful)
  **  ((( &( "said_true" ) )) # Int  |-> said_true)
  **  ((( &( "said_false" ) )) # Int  |-> said_false)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p1039_is_possible_safety_wit_14 :=
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (2) ((Znth i rows inhabitant)) (0)) = guilty)) (PreH2 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) <> 1)) (PreH3 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) <> 2)) (PreH4 : (((@Znth Z) (0) ((Znth i rows inhabitant)) (0)) = person)) (PreH5 : (i < statement_count)) (PreH6 : (0 <= statement_count)) (PreH7 : (statement_count <= 100)) (PreH8 : (1 <= person_count)) (PreH9 : (person_count <= 20)) (PreH10 : (0 <= person)) (PreH11 : (person < person_count)) (PreH12 : (0 <= i)) (PreH13 : (i <= statement_count)) (PreH14 : (0 <= forced_liars)) (PreH15 : (forced_liars <= person)) (PreH16 : (0 <= forced_truthful)) (PreH17 : (forced_truthful <= person)) (PreH18 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH19 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH20 : (NoConflict rows guilty day person )) (PreH21 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH22 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH23 : (0 <= said_true)) (PreH24 : (said_true <= 1)) (PreH25 : (0 <= said_false)) (PreH26 : (said_false <= 1)) (PreH27 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  ((( &( "holds" ) )) # Int  |-> 1)
  **  (IntArray2.full statements statement_count 3 rows )
  **  ((( &( "subject" ) )) # Int  |-> ((@Znth Z) (2) ((Znth i rows inhabitant)) (0)))
  **  ((( &( "kind" ) )) # Int  |-> ((@Znth Z) (1) ((Znth i rows inhabitant)) (0)))
  **  ((( &( "statements" ) )) # Ptr  |-> statements)
  **  ((( &( "statement_count" ) )) # Int  |-> statement_count)
  **  ((( &( "person_count" ) )) # Int  |-> person_count)
  **  ((( &( "liar_count" ) )) # Int  |-> liar_count)
  **  ((( &( "guilty" ) )) # Int  |-> guilty)
  **  ((( &( "day" ) )) # Int  |-> day)
  **  ((( &( "person" ) )) # Int  |-> person)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "forced_liars" ) )) # Int  |-> forced_liars)
  **  ((( &( "forced_truthful" ) )) # Int  |-> forced_truthful)
  **  ((( &( "said_true" ) )) # Int  |-> said_true)
  **  ((( &( "said_false" ) )) # Int  |-> said_false)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p1039_is_possible_safety_wit_15 :=
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (2) ((Znth i rows inhabitant)) (0)) <> day)) (PreH2 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) = 2)) (PreH3 : (((@Znth Z) (0) ((Znth i rows inhabitant)) (0)) = person)) (PreH4 : (i < statement_count)) (PreH5 : (0 <= statement_count)) (PreH6 : (statement_count <= 100)) (PreH7 : (1 <= person_count)) (PreH8 : (person_count <= 20)) (PreH9 : (0 <= person)) (PreH10 : (person < person_count)) (PreH11 : (0 <= i)) (PreH12 : (i <= statement_count)) (PreH13 : (0 <= forced_liars)) (PreH14 : (forced_liars <= person)) (PreH15 : (0 <= forced_truthful)) (PreH16 : (forced_truthful <= person)) (PreH17 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH18 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH19 : (NoConflict rows guilty day person )) (PreH20 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH21 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH22 : (0 <= said_true)) (PreH23 : (said_true <= 1)) (PreH24 : (0 <= said_false)) (PreH25 : (said_false <= 1)) (PreH26 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  ((( &( "holds" ) )) # Int  |-> 0)
  **  (IntArray2.full statements statement_count 3 rows )
  **  ((( &( "subject" ) )) # Int  |-> ((@Znth Z) (2) ((Znth i rows inhabitant)) (0)))
  **  ((( &( "kind" ) )) # Int  |-> ((@Znth Z) (1) ((Znth i rows inhabitant)) (0)))
  **  ((( &( "statements" ) )) # Ptr  |-> statements)
  **  ((( &( "statement_count" ) )) # Int  |-> statement_count)
  **  ((( &( "person_count" ) )) # Int  |-> person_count)
  **  ((( &( "liar_count" ) )) # Int  |-> liar_count)
  **  ((( &( "guilty" ) )) # Int  |-> guilty)
  **  ((( &( "day" ) )) # Int  |-> day)
  **  ((( &( "person" ) )) # Int  |-> person)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "forced_liars" ) )) # Int  |-> forced_liars)
  **  ((( &( "forced_truthful" ) )) # Int  |-> forced_truthful)
  **  ((( &( "said_true" ) )) # Int  |-> said_true)
  **  ((( &( "said_false" ) )) # Int  |-> said_false)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p1039_is_possible_safety_wit_16 :=
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (2) ((Znth i rows inhabitant)) (0)) = guilty)) (PreH2 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) = 1)) (PreH3 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) <> 2)) (PreH4 : (((@Znth Z) (0) ((Znth i rows inhabitant)) (0)) = person)) (PreH5 : (i < statement_count)) (PreH6 : (0 <= statement_count)) (PreH7 : (statement_count <= 100)) (PreH8 : (1 <= person_count)) (PreH9 : (person_count <= 20)) (PreH10 : (0 <= person)) (PreH11 : (person < person_count)) (PreH12 : (0 <= i)) (PreH13 : (i <= statement_count)) (PreH14 : (0 <= forced_liars)) (PreH15 : (forced_liars <= person)) (PreH16 : (0 <= forced_truthful)) (PreH17 : (forced_truthful <= person)) (PreH18 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH19 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH20 : (NoConflict rows guilty day person )) (PreH21 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH22 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH23 : (0 <= said_true)) (PreH24 : (said_true <= 1)) (PreH25 : (0 <= said_false)) (PreH26 : (said_false <= 1)) (PreH27 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  ((( &( "holds" ) )) # Int  |-> 0)
  **  (IntArray2.full statements statement_count 3 rows )
  **  ((( &( "subject" ) )) # Int  |-> ((@Znth Z) (2) ((Znth i rows inhabitant)) (0)))
  **  ((( &( "kind" ) )) # Int  |-> ((@Znth Z) (1) ((Znth i rows inhabitant)) (0)))
  **  ((( &( "statements" ) )) # Ptr  |-> statements)
  **  ((( &( "statement_count" ) )) # Int  |-> statement_count)
  **  ((( &( "person_count" ) )) # Int  |-> person_count)
  **  ((( &( "liar_count" ) )) # Int  |-> liar_count)
  **  ((( &( "guilty" ) )) # Int  |-> guilty)
  **  ((( &( "day" ) )) # Int  |-> day)
  **  ((( &( "person" ) )) # Int  |-> person)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "forced_liars" ) )) # Int  |-> forced_liars)
  **  ((( &( "forced_truthful" ) )) # Int  |-> forced_truthful)
  **  ((( &( "said_true" ) )) # Int  |-> said_true)
  **  ((( &( "said_false" ) )) # Int  |-> said_false)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p1039_is_possible_safety_wit_17 :=
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (2) ((Znth i rows inhabitant)) (0)) <> guilty)) (PreH2 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) <> 1)) (PreH3 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) <> 2)) (PreH4 : (((@Znth Z) (0) ((Znth i rows inhabitant)) (0)) = person)) (PreH5 : (i < statement_count)) (PreH6 : (0 <= statement_count)) (PreH7 : (statement_count <= 100)) (PreH8 : (1 <= person_count)) (PreH9 : (person_count <= 20)) (PreH10 : (0 <= person)) (PreH11 : (person < person_count)) (PreH12 : (0 <= i)) (PreH13 : (i <= statement_count)) (PreH14 : (0 <= forced_liars)) (PreH15 : (forced_liars <= person)) (PreH16 : (0 <= forced_truthful)) (PreH17 : (forced_truthful <= person)) (PreH18 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH19 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH20 : (NoConflict rows guilty day person )) (PreH21 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH22 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH23 : (0 <= said_true)) (PreH24 : (said_true <= 1)) (PreH25 : (0 <= said_false)) (PreH26 : (said_false <= 1)) (PreH27 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  ((( &( "holds" ) )) # Int  |-> 0)
  **  (IntArray2.full statements statement_count 3 rows )
  **  ((( &( "subject" ) )) # Int  |-> ((@Znth Z) (2) ((Znth i rows inhabitant)) (0)))
  **  ((( &( "kind" ) )) # Int  |-> ((@Znth Z) (1) ((Znth i rows inhabitant)) (0)))
  **  ((( &( "statements" ) )) # Ptr  |-> statements)
  **  ((( &( "statement_count" ) )) # Int  |-> statement_count)
  **  ((( &( "person_count" ) )) # Int  |-> person_count)
  **  ((( &( "liar_count" ) )) # Int  |-> liar_count)
  **  ((( &( "guilty" ) )) # Int  |-> guilty)
  **  ((( &( "day" ) )) # Int  |-> day)
  **  ((( &( "person" ) )) # Int  |-> person)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "forced_liars" ) )) # Int  |-> forced_liars)
  **  ((( &( "forced_truthful" ) )) # Int  |-> forced_truthful)
  **  ((( &( "said_true" ) )) # Int  |-> said_true)
  **  ((( &( "said_false" ) )) # Int  |-> said_false)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p1039_is_possible_safety_wit_18 :=
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (2) ((Znth i rows inhabitant)) (0)) = day)) (PreH2 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) = 2)) (PreH3 : (((@Znth Z) (0) ((Znth i rows inhabitant)) (0)) = person)) (PreH4 : (i < statement_count)) (PreH5 : (0 <= statement_count)) (PreH6 : (statement_count <= 100)) (PreH7 : (1 <= person_count)) (PreH8 : (person_count <= 20)) (PreH9 : (0 <= person)) (PreH10 : (person < person_count)) (PreH11 : (0 <= i)) (PreH12 : (i <= statement_count)) (PreH13 : (0 <= forced_liars)) (PreH14 : (forced_liars <= person)) (PreH15 : (0 <= forced_truthful)) (PreH16 : (forced_truthful <= person)) (PreH17 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH18 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH19 : (NoConflict rows guilty day person )) (PreH20 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH21 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH22 : (0 <= said_true)) (PreH23 : (said_true <= 1)) (PreH24 : (0 <= said_false)) (PreH25 : (said_false <= 1)) (PreH26 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  (IntArray2.full statements statement_count 3 rows )
  **  ((( &( "statements" ) )) # Ptr  |-> statements)
  **  ((( &( "statement_count" ) )) # Int  |-> statement_count)
  **  ((( &( "person_count" ) )) # Int  |-> person_count)
  **  ((( &( "liar_count" ) )) # Int  |-> liar_count)
  **  ((( &( "guilty" ) )) # Int  |-> guilty)
  **  ((( &( "day" ) )) # Int  |-> day)
  **  ((( &( "person" ) )) # Int  |-> person)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "forced_liars" ) )) # Int  |-> forced_liars)
  **  ((( &( "forced_truthful" ) )) # Int  |-> forced_truthful)
  **  ((( &( "said_true" ) )) # Int  |-> 1)
  **  ((( &( "said_false" ) )) # Int  |-> said_false)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p1039_is_possible_safety_wit_19 :=
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (2) ((Znth i rows inhabitant)) (0)) = day)) (PreH2 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) = 2)) (PreH3 : (((@Znth Z) (0) ((Znth i rows inhabitant)) (0)) = person)) (PreH4 : (i < statement_count)) (PreH5 : (0 <= statement_count)) (PreH6 : (statement_count <= 100)) (PreH7 : (1 <= person_count)) (PreH8 : (person_count <= 20)) (PreH9 : (0 <= person)) (PreH10 : (person < person_count)) (PreH11 : (0 <= i)) (PreH12 : (i <= statement_count)) (PreH13 : (0 <= forced_liars)) (PreH14 : (forced_liars <= person)) (PreH15 : (0 <= forced_truthful)) (PreH16 : (forced_truthful <= person)) (PreH17 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH18 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH19 : (NoConflict rows guilty day person )) (PreH20 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH21 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH22 : (0 <= said_true)) (PreH23 : (said_true <= 1)) (PreH24 : (0 <= said_false)) (PreH25 : (said_false <= 1)) (PreH26 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  (IntArray2.full statements statement_count 3 rows )
  **  ((( &( "statements" ) )) # Ptr  |-> statements)
  **  ((( &( "statement_count" ) )) # Int  |-> statement_count)
  **  ((( &( "person_count" ) )) # Int  |-> person_count)
  **  ((( &( "liar_count" ) )) # Int  |-> liar_count)
  **  ((( &( "guilty" ) )) # Int  |-> guilty)
  **  ((( &( "day" ) )) # Int  |-> day)
  **  ((( &( "person" ) )) # Int  |-> person)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "forced_liars" ) )) # Int  |-> forced_liars)
  **  ((( &( "forced_truthful" ) )) # Int  |-> forced_truthful)
  **  ((( &( "said_true" ) )) # Int  |-> 1)
  **  ((( &( "said_false" ) )) # Int  |-> said_false)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p1039_is_possible_safety_wit_20 :=
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (2) ((Znth i rows inhabitant)) (0)) <> guilty)) (PreH2 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) = 1)) (PreH3 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) <> 2)) (PreH4 : (((@Znth Z) (0) ((Znth i rows inhabitant)) (0)) = person)) (PreH5 : (i < statement_count)) (PreH6 : (0 <= statement_count)) (PreH7 : (statement_count <= 100)) (PreH8 : (1 <= person_count)) (PreH9 : (person_count <= 20)) (PreH10 : (0 <= person)) (PreH11 : (person < person_count)) (PreH12 : (0 <= i)) (PreH13 : (i <= statement_count)) (PreH14 : (0 <= forced_liars)) (PreH15 : (forced_liars <= person)) (PreH16 : (0 <= forced_truthful)) (PreH17 : (forced_truthful <= person)) (PreH18 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH19 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH20 : (NoConflict rows guilty day person )) (PreH21 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH22 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH23 : (0 <= said_true)) (PreH24 : (said_true <= 1)) (PreH25 : (0 <= said_false)) (PreH26 : (said_false <= 1)) (PreH27 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  (IntArray2.full statements statement_count 3 rows )
  **  ((( &( "statements" ) )) # Ptr  |-> statements)
  **  ((( &( "statement_count" ) )) # Int  |-> statement_count)
  **  ((( &( "person_count" ) )) # Int  |-> person_count)
  **  ((( &( "liar_count" ) )) # Int  |-> liar_count)
  **  ((( &( "guilty" ) )) # Int  |-> guilty)
  **  ((( &( "day" ) )) # Int  |-> day)
  **  ((( &( "person" ) )) # Int  |-> person)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "forced_liars" ) )) # Int  |-> forced_liars)
  **  ((( &( "forced_truthful" ) )) # Int  |-> forced_truthful)
  **  ((( &( "said_true" ) )) # Int  |-> 1)
  **  ((( &( "said_false" ) )) # Int  |-> said_false)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p1039_is_possible_safety_wit_21 :=
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (2) ((Znth i rows inhabitant)) (0)) <> guilty)) (PreH2 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) = 1)) (PreH3 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) <> 2)) (PreH4 : (((@Znth Z) (0) ((Znth i rows inhabitant)) (0)) = person)) (PreH5 : (i < statement_count)) (PreH6 : (0 <= statement_count)) (PreH7 : (statement_count <= 100)) (PreH8 : (1 <= person_count)) (PreH9 : (person_count <= 20)) (PreH10 : (0 <= person)) (PreH11 : (person < person_count)) (PreH12 : (0 <= i)) (PreH13 : (i <= statement_count)) (PreH14 : (0 <= forced_liars)) (PreH15 : (forced_liars <= person)) (PreH16 : (0 <= forced_truthful)) (PreH17 : (forced_truthful <= person)) (PreH18 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH19 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH20 : (NoConflict rows guilty day person )) (PreH21 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH22 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH23 : (0 <= said_true)) (PreH24 : (said_true <= 1)) (PreH25 : (0 <= said_false)) (PreH26 : (said_false <= 1)) (PreH27 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  (IntArray2.full statements statement_count 3 rows )
  **  ((( &( "statements" ) )) # Ptr  |-> statements)
  **  ((( &( "statement_count" ) )) # Int  |-> statement_count)
  **  ((( &( "person_count" ) )) # Int  |-> person_count)
  **  ((( &( "liar_count" ) )) # Int  |-> liar_count)
  **  ((( &( "guilty" ) )) # Int  |-> guilty)
  **  ((( &( "day" ) )) # Int  |-> day)
  **  ((( &( "person" ) )) # Int  |-> person)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "forced_liars" ) )) # Int  |-> forced_liars)
  **  ((( &( "forced_truthful" ) )) # Int  |-> forced_truthful)
  **  ((( &( "said_true" ) )) # Int  |-> 1)
  **  ((( &( "said_false" ) )) # Int  |-> said_false)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p1039_is_possible_safety_wit_22 :=
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (2) ((Znth i rows inhabitant)) (0)) = guilty)) (PreH2 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) <> 1)) (PreH3 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) <> 2)) (PreH4 : (((@Znth Z) (0) ((Znth i rows inhabitant)) (0)) = person)) (PreH5 : (i < statement_count)) (PreH6 : (0 <= statement_count)) (PreH7 : (statement_count <= 100)) (PreH8 : (1 <= person_count)) (PreH9 : (person_count <= 20)) (PreH10 : (0 <= person)) (PreH11 : (person < person_count)) (PreH12 : (0 <= i)) (PreH13 : (i <= statement_count)) (PreH14 : (0 <= forced_liars)) (PreH15 : (forced_liars <= person)) (PreH16 : (0 <= forced_truthful)) (PreH17 : (forced_truthful <= person)) (PreH18 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH19 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH20 : (NoConflict rows guilty day person )) (PreH21 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH22 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH23 : (0 <= said_true)) (PreH24 : (said_true <= 1)) (PreH25 : (0 <= said_false)) (PreH26 : (said_false <= 1)) (PreH27 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  (IntArray2.full statements statement_count 3 rows )
  **  ((( &( "statements" ) )) # Ptr  |-> statements)
  **  ((( &( "statement_count" ) )) # Int  |-> statement_count)
  **  ((( &( "person_count" ) )) # Int  |-> person_count)
  **  ((( &( "liar_count" ) )) # Int  |-> liar_count)
  **  ((( &( "guilty" ) )) # Int  |-> guilty)
  **  ((( &( "day" ) )) # Int  |-> day)
  **  ((( &( "person" ) )) # Int  |-> person)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "forced_liars" ) )) # Int  |-> forced_liars)
  **  ((( &( "forced_truthful" ) )) # Int  |-> forced_truthful)
  **  ((( &( "said_true" ) )) # Int  |-> 1)
  **  ((( &( "said_false" ) )) # Int  |-> said_false)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p1039_is_possible_safety_wit_23 :=
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (2) ((Znth i rows inhabitant)) (0)) = guilty)) (PreH2 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) <> 1)) (PreH3 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) <> 2)) (PreH4 : (((@Znth Z) (0) ((Znth i rows inhabitant)) (0)) = person)) (PreH5 : (i < statement_count)) (PreH6 : (0 <= statement_count)) (PreH7 : (statement_count <= 100)) (PreH8 : (1 <= person_count)) (PreH9 : (person_count <= 20)) (PreH10 : (0 <= person)) (PreH11 : (person < person_count)) (PreH12 : (0 <= i)) (PreH13 : (i <= statement_count)) (PreH14 : (0 <= forced_liars)) (PreH15 : (forced_liars <= person)) (PreH16 : (0 <= forced_truthful)) (PreH17 : (forced_truthful <= person)) (PreH18 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH19 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH20 : (NoConflict rows guilty day person )) (PreH21 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH22 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH23 : (0 <= said_true)) (PreH24 : (said_true <= 1)) (PreH25 : (0 <= said_false)) (PreH26 : (said_false <= 1)) (PreH27 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  (IntArray2.full statements statement_count 3 rows )
  **  ((( &( "statements" ) )) # Ptr  |-> statements)
  **  ((( &( "statement_count" ) )) # Int  |-> statement_count)
  **  ((( &( "person_count" ) )) # Int  |-> person_count)
  **  ((( &( "liar_count" ) )) # Int  |-> liar_count)
  **  ((( &( "guilty" ) )) # Int  |-> guilty)
  **  ((( &( "day" ) )) # Int  |-> day)
  **  ((( &( "person" ) )) # Int  |-> person)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "forced_liars" ) )) # Int  |-> forced_liars)
  **  ((( &( "forced_truthful" ) )) # Int  |-> forced_truthful)
  **  ((( &( "said_true" ) )) # Int  |-> 1)
  **  ((( &( "said_false" ) )) # Int  |-> said_false)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p1039_is_possible_safety_wit_24 :=
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (2) ((Znth i rows inhabitant)) (0)) <> day)) (PreH2 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) = 2)) (PreH3 : (((@Znth Z) (0) ((Znth i rows inhabitant)) (0)) = person)) (PreH4 : (i < statement_count)) (PreH5 : (0 <= statement_count)) (PreH6 : (statement_count <= 100)) (PreH7 : (1 <= person_count)) (PreH8 : (person_count <= 20)) (PreH9 : (0 <= person)) (PreH10 : (person < person_count)) (PreH11 : (0 <= i)) (PreH12 : (i <= statement_count)) (PreH13 : (0 <= forced_liars)) (PreH14 : (forced_liars <= person)) (PreH15 : (0 <= forced_truthful)) (PreH16 : (forced_truthful <= person)) (PreH17 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH18 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH19 : (NoConflict rows guilty day person )) (PreH20 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH21 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH22 : (0 <= said_true)) (PreH23 : (said_true <= 1)) (PreH24 : (0 <= said_false)) (PreH25 : (said_false <= 1)) (PreH26 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  (IntArray2.full statements statement_count 3 rows )
  **  ((( &( "statements" ) )) # Ptr  |-> statements)
  **  ((( &( "statement_count" ) )) # Int  |-> statement_count)
  **  ((( &( "person_count" ) )) # Int  |-> person_count)
  **  ((( &( "liar_count" ) )) # Int  |-> liar_count)
  **  ((( &( "guilty" ) )) # Int  |-> guilty)
  **  ((( &( "day" ) )) # Int  |-> day)
  **  ((( &( "person" ) )) # Int  |-> person)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "forced_liars" ) )) # Int  |-> forced_liars)
  **  ((( &( "forced_truthful" ) )) # Int  |-> forced_truthful)
  **  ((( &( "said_true" ) )) # Int  |-> said_true)
  **  ((( &( "said_false" ) )) # Int  |-> 1)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p1039_is_possible_safety_wit_25 :=
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (2) ((Znth i rows inhabitant)) (0)) <> day)) (PreH2 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) = 2)) (PreH3 : (((@Znth Z) (0) ((Znth i rows inhabitant)) (0)) = person)) (PreH4 : (i < statement_count)) (PreH5 : (0 <= statement_count)) (PreH6 : (statement_count <= 100)) (PreH7 : (1 <= person_count)) (PreH8 : (person_count <= 20)) (PreH9 : (0 <= person)) (PreH10 : (person < person_count)) (PreH11 : (0 <= i)) (PreH12 : (i <= statement_count)) (PreH13 : (0 <= forced_liars)) (PreH14 : (forced_liars <= person)) (PreH15 : (0 <= forced_truthful)) (PreH16 : (forced_truthful <= person)) (PreH17 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH18 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH19 : (NoConflict rows guilty day person )) (PreH20 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH21 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH22 : (0 <= said_true)) (PreH23 : (said_true <= 1)) (PreH24 : (0 <= said_false)) (PreH25 : (said_false <= 1)) (PreH26 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  (IntArray2.full statements statement_count 3 rows )
  **  ((( &( "statements" ) )) # Ptr  |-> statements)
  **  ((( &( "statement_count" ) )) # Int  |-> statement_count)
  **  ((( &( "person_count" ) )) # Int  |-> person_count)
  **  ((( &( "liar_count" ) )) # Int  |-> liar_count)
  **  ((( &( "guilty" ) )) # Int  |-> guilty)
  **  ((( &( "day" ) )) # Int  |-> day)
  **  ((( &( "person" ) )) # Int  |-> person)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "forced_liars" ) )) # Int  |-> forced_liars)
  **  ((( &( "forced_truthful" ) )) # Int  |-> forced_truthful)
  **  ((( &( "said_true" ) )) # Int  |-> said_true)
  **  ((( &( "said_false" ) )) # Int  |-> 1)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p1039_is_possible_safety_wit_26 :=
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (2) ((Znth i rows inhabitant)) (0)) = guilty)) (PreH2 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) = 1)) (PreH3 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) <> 2)) (PreH4 : (((@Znth Z) (0) ((Znth i rows inhabitant)) (0)) = person)) (PreH5 : (i < statement_count)) (PreH6 : (0 <= statement_count)) (PreH7 : (statement_count <= 100)) (PreH8 : (1 <= person_count)) (PreH9 : (person_count <= 20)) (PreH10 : (0 <= person)) (PreH11 : (person < person_count)) (PreH12 : (0 <= i)) (PreH13 : (i <= statement_count)) (PreH14 : (0 <= forced_liars)) (PreH15 : (forced_liars <= person)) (PreH16 : (0 <= forced_truthful)) (PreH17 : (forced_truthful <= person)) (PreH18 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH19 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH20 : (NoConflict rows guilty day person )) (PreH21 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH22 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH23 : (0 <= said_true)) (PreH24 : (said_true <= 1)) (PreH25 : (0 <= said_false)) (PreH26 : (said_false <= 1)) (PreH27 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  (IntArray2.full statements statement_count 3 rows )
  **  ((( &( "statements" ) )) # Ptr  |-> statements)
  **  ((( &( "statement_count" ) )) # Int  |-> statement_count)
  **  ((( &( "person_count" ) )) # Int  |-> person_count)
  **  ((( &( "liar_count" ) )) # Int  |-> liar_count)
  **  ((( &( "guilty" ) )) # Int  |-> guilty)
  **  ((( &( "day" ) )) # Int  |-> day)
  **  ((( &( "person" ) )) # Int  |-> person)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "forced_liars" ) )) # Int  |-> forced_liars)
  **  ((( &( "forced_truthful" ) )) # Int  |-> forced_truthful)
  **  ((( &( "said_true" ) )) # Int  |-> said_true)
  **  ((( &( "said_false" ) )) # Int  |-> 1)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p1039_is_possible_safety_wit_27 :=
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (2) ((Znth i rows inhabitant)) (0)) = guilty)) (PreH2 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) = 1)) (PreH3 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) <> 2)) (PreH4 : (((@Znth Z) (0) ((Znth i rows inhabitant)) (0)) = person)) (PreH5 : (i < statement_count)) (PreH6 : (0 <= statement_count)) (PreH7 : (statement_count <= 100)) (PreH8 : (1 <= person_count)) (PreH9 : (person_count <= 20)) (PreH10 : (0 <= person)) (PreH11 : (person < person_count)) (PreH12 : (0 <= i)) (PreH13 : (i <= statement_count)) (PreH14 : (0 <= forced_liars)) (PreH15 : (forced_liars <= person)) (PreH16 : (0 <= forced_truthful)) (PreH17 : (forced_truthful <= person)) (PreH18 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH19 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH20 : (NoConflict rows guilty day person )) (PreH21 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH22 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH23 : (0 <= said_true)) (PreH24 : (said_true <= 1)) (PreH25 : (0 <= said_false)) (PreH26 : (said_false <= 1)) (PreH27 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  (IntArray2.full statements statement_count 3 rows )
  **  ((( &( "statements" ) )) # Ptr  |-> statements)
  **  ((( &( "statement_count" ) )) # Int  |-> statement_count)
  **  ((( &( "person_count" ) )) # Int  |-> person_count)
  **  ((( &( "liar_count" ) )) # Int  |-> liar_count)
  **  ((( &( "guilty" ) )) # Int  |-> guilty)
  **  ((( &( "day" ) )) # Int  |-> day)
  **  ((( &( "person" ) )) # Int  |-> person)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "forced_liars" ) )) # Int  |-> forced_liars)
  **  ((( &( "forced_truthful" ) )) # Int  |-> forced_truthful)
  **  ((( &( "said_true" ) )) # Int  |-> said_true)
  **  ((( &( "said_false" ) )) # Int  |-> 1)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p1039_is_possible_safety_wit_28 :=
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (2) ((Znth i rows inhabitant)) (0)) <> guilty)) (PreH2 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) <> 1)) (PreH3 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) <> 2)) (PreH4 : (((@Znth Z) (0) ((Znth i rows inhabitant)) (0)) = person)) (PreH5 : (i < statement_count)) (PreH6 : (0 <= statement_count)) (PreH7 : (statement_count <= 100)) (PreH8 : (1 <= person_count)) (PreH9 : (person_count <= 20)) (PreH10 : (0 <= person)) (PreH11 : (person < person_count)) (PreH12 : (0 <= i)) (PreH13 : (i <= statement_count)) (PreH14 : (0 <= forced_liars)) (PreH15 : (forced_liars <= person)) (PreH16 : (0 <= forced_truthful)) (PreH17 : (forced_truthful <= person)) (PreH18 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH19 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH20 : (NoConflict rows guilty day person )) (PreH21 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH22 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH23 : (0 <= said_true)) (PreH24 : (said_true <= 1)) (PreH25 : (0 <= said_false)) (PreH26 : (said_false <= 1)) (PreH27 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  (IntArray2.full statements statement_count 3 rows )
  **  ((( &( "statements" ) )) # Ptr  |-> statements)
  **  ((( &( "statement_count" ) )) # Int  |-> statement_count)
  **  ((( &( "person_count" ) )) # Int  |-> person_count)
  **  ((( &( "liar_count" ) )) # Int  |-> liar_count)
  **  ((( &( "guilty" ) )) # Int  |-> guilty)
  **  ((( &( "day" ) )) # Int  |-> day)
  **  ((( &( "person" ) )) # Int  |-> person)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "forced_liars" ) )) # Int  |-> forced_liars)
  **  ((( &( "forced_truthful" ) )) # Int  |-> forced_truthful)
  **  ((( &( "said_true" ) )) # Int  |-> said_true)
  **  ((( &( "said_false" ) )) # Int  |-> 1)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p1039_is_possible_safety_wit_29 :=
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (2) ((Znth i rows inhabitant)) (0)) <> guilty)) (PreH2 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) <> 1)) (PreH3 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) <> 2)) (PreH4 : (((@Znth Z) (0) ((Znth i rows inhabitant)) (0)) = person)) (PreH5 : (i < statement_count)) (PreH6 : (0 <= statement_count)) (PreH7 : (statement_count <= 100)) (PreH8 : (1 <= person_count)) (PreH9 : (person_count <= 20)) (PreH10 : (0 <= person)) (PreH11 : (person < person_count)) (PreH12 : (0 <= i)) (PreH13 : (i <= statement_count)) (PreH14 : (0 <= forced_liars)) (PreH15 : (forced_liars <= person)) (PreH16 : (0 <= forced_truthful)) (PreH17 : (forced_truthful <= person)) (PreH18 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH19 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH20 : (NoConflict rows guilty day person )) (PreH21 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH22 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH23 : (0 <= said_true)) (PreH24 : (said_true <= 1)) (PreH25 : (0 <= said_false)) (PreH26 : (said_false <= 1)) (PreH27 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  (IntArray2.full statements statement_count 3 rows )
  **  ((( &( "statements" ) )) # Ptr  |-> statements)
  **  ((( &( "statement_count" ) )) # Int  |-> statement_count)
  **  ((( &( "person_count" ) )) # Int  |-> person_count)
  **  ((( &( "liar_count" ) )) # Int  |-> liar_count)
  **  ((( &( "guilty" ) )) # Int  |-> guilty)
  **  ((( &( "day" ) )) # Int  |-> day)
  **  ((( &( "person" ) )) # Int  |-> person)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "forced_liars" ) )) # Int  |-> forced_liars)
  **  ((( &( "forced_truthful" ) )) # Int  |-> forced_truthful)
  **  ((( &( "said_true" ) )) # Int  |-> said_true)
  **  ((( &( "said_false" ) )) # Int  |-> 1)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p1039_is_possible_safety_wit_30 :=
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (0) ((Znth i rows inhabitant)) (0)) <> person)) (PreH2 : (i < statement_count)) (PreH3 : (0 <= statement_count)) (PreH4 : (statement_count <= 100)) (PreH5 : (1 <= person_count)) (PreH6 : (person_count <= 20)) (PreH7 : (0 <= person)) (PreH8 : (person < person_count)) (PreH9 : (0 <= i)) (PreH10 : (i <= statement_count)) (PreH11 : (0 <= forced_liars)) (PreH12 : (forced_liars <= person)) (PreH13 : (0 <= forced_truthful)) (PreH14 : (forced_truthful <= person)) (PreH15 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH16 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH17 : (NoConflict rows guilty day person )) (PreH18 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH19 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH20 : (0 <= said_true)) (PreH21 : (said_true <= 1)) (PreH22 : (0 <= said_false)) (PreH23 : (said_false <= 1)) (PreH24 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  (IntArray2.full statements statement_count 3 rows )
  **  ((( &( "statements" ) )) # Ptr  |-> statements)
  **  ((( &( "statement_count" ) )) # Int  |-> statement_count)
  **  ((( &( "person_count" ) )) # Int  |-> person_count)
  **  ((( &( "liar_count" ) )) # Int  |-> liar_count)
  **  ((( &( "guilty" ) )) # Int  |-> guilty)
  **  ((( &( "day" ) )) # Int  |-> day)
  **  ((( &( "person" ) )) # Int  |-> person)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "forced_liars" ) )) # Int  |-> forced_liars)
  **  ((( &( "forced_truthful" ) )) # Int  |-> forced_truthful)
  **  ((( &( "said_true" ) )) # Int  |-> said_true)
  **  ((( &( "said_false" ) )) # Int  |-> said_false)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p1039_is_possible_safety_wit_31 :=
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (0) ((Znth i rows inhabitant)) (0)) <> person)) (PreH2 : (i < statement_count)) (PreH3 : (0 <= statement_count)) (PreH4 : (statement_count <= 100)) (PreH5 : (1 <= person_count)) (PreH6 : (person_count <= 20)) (PreH7 : (0 <= person)) (PreH8 : (person < person_count)) (PreH9 : (0 <= i)) (PreH10 : (i <= statement_count)) (PreH11 : (0 <= forced_liars)) (PreH12 : (forced_liars <= person)) (PreH13 : (0 <= forced_truthful)) (PreH14 : (forced_truthful <= person)) (PreH15 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH16 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH17 : (NoConflict rows guilty day person )) (PreH18 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH19 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH20 : (0 <= said_true)) (PreH21 : (said_true <= 1)) (PreH22 : (0 <= said_false)) (PreH23 : (said_false <= 1)) (PreH24 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  (IntArray2.full statements statement_count 3 rows )
  **  ((( &( "statements" ) )) # Ptr  |-> statements)
  **  ((( &( "statement_count" ) )) # Int  |-> statement_count)
  **  ((( &( "person_count" ) )) # Int  |-> person_count)
  **  ((( &( "liar_count" ) )) # Int  |-> liar_count)
  **  ((( &( "guilty" ) )) # Int  |-> guilty)
  **  ((( &( "day" ) )) # Int  |-> day)
  **  ((( &( "person" ) )) # Int  |-> person)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "forced_liars" ) )) # Int  |-> forced_liars)
  **  ((( &( "forced_truthful" ) )) # Int  |-> forced_truthful)
  **  ((( &( "said_true" ) )) # Int  |-> said_true)
  **  ((( &( "said_false" ) )) # Int  |-> said_false)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p1039_is_possible_safety_wit_32 :=
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (said_false <> 0)) (PreH2 : (said_true <> 0)) (PreH3 : (i >= statement_count)) (PreH4 : (0 <= statement_count)) (PreH5 : (statement_count <= 100)) (PreH6 : (1 <= person_count)) (PreH7 : (person_count <= 20)) (PreH8 : (0 <= person)) (PreH9 : (person < person_count)) (PreH10 : (0 <= i)) (PreH11 : (i <= statement_count)) (PreH12 : (0 <= forced_liars)) (PreH13 : (forced_liars <= person)) (PreH14 : (0 <= forced_truthful)) (PreH15 : (forced_truthful <= person)) (PreH16 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH17 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH18 : (NoConflict rows guilty day person )) (PreH19 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH20 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH21 : (0 <= said_true)) (PreH22 : (said_true <= 1)) (PreH23 : (0 <= said_false)) (PreH24 : (said_false <= 1)) (PreH25 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  ((( &( "statements" ) )) # Ptr  |-> statements)
  **  ((( &( "statement_count" ) )) # Int  |-> statement_count)
  **  ((( &( "person_count" ) )) # Int  |-> person_count)
  **  ((( &( "liar_count" ) )) # Int  |-> liar_count)
  **  ((( &( "guilty" ) )) # Int  |-> guilty)
  **  ((( &( "day" ) )) # Int  |-> day)
  **  ((( &( "person" ) )) # Int  |-> person)
  **  ((( &( "forced_liars" ) )) # Int  |-> forced_liars)
  **  ((( &( "forced_truthful" ) )) # Int  |-> forced_truthful)
  **  ((( &( "said_true" ) )) # Int  |-> said_true)
  **  ((( &( "said_false" ) )) # Int  |-> said_false)
  **  (IntArray2.full statements statement_count 3 rows )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p1039_is_possible_safety_wit_33 :=
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (said_true = 0)) (PreH2 : (i >= statement_count)) (PreH3 : (0 <= statement_count)) (PreH4 : (statement_count <= 100)) (PreH5 : (1 <= person_count)) (PreH6 : (person_count <= 20)) (PreH7 : (0 <= person)) (PreH8 : (person < person_count)) (PreH9 : (0 <= i)) (PreH10 : (i <= statement_count)) (PreH11 : (0 <= forced_liars)) (PreH12 : (forced_liars <= person)) (PreH13 : (0 <= forced_truthful)) (PreH14 : (forced_truthful <= person)) (PreH15 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH16 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH17 : (NoConflict rows guilty day person )) (PreH18 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH19 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH20 : (0 <= said_true)) (PreH21 : (said_true <= 1)) (PreH22 : (0 <= said_false)) (PreH23 : (said_false <= 1)) (PreH24 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  ((( &( "statements" ) )) # Ptr  |-> statements)
  **  ((( &( "statement_count" ) )) # Int  |-> statement_count)
  **  ((( &( "person_count" ) )) # Int  |-> person_count)
  **  ((( &( "liar_count" ) )) # Int  |-> liar_count)
  **  ((( &( "guilty" ) )) # Int  |-> guilty)
  **  ((( &( "day" ) )) # Int  |-> day)
  **  ((( &( "person" ) )) # Int  |-> person)
  **  ((( &( "forced_liars" ) )) # Int  |-> forced_liars)
  **  ((( &( "forced_truthful" ) )) # Int  |-> forced_truthful)
  **  ((( &( "said_true" ) )) # Int  |-> said_true)
  **  ((( &( "said_false" ) )) # Int  |-> said_false)
  **  (IntArray2.full statements statement_count 3 rows )
|--
  “ ((forced_liars + said_false ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (forced_liars + said_false )) ”
.

Definition p1039_is_possible_safety_wit_34 :=
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (said_false = 0)) (PreH2 : (said_true <> 0)) (PreH3 : (i >= statement_count)) (PreH4 : (0 <= statement_count)) (PreH5 : (statement_count <= 100)) (PreH6 : (1 <= person_count)) (PreH7 : (person_count <= 20)) (PreH8 : (0 <= person)) (PreH9 : (person < person_count)) (PreH10 : (0 <= i)) (PreH11 : (i <= statement_count)) (PreH12 : (0 <= forced_liars)) (PreH13 : (forced_liars <= person)) (PreH14 : (0 <= forced_truthful)) (PreH15 : (forced_truthful <= person)) (PreH16 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH17 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH18 : (NoConflict rows guilty day person )) (PreH19 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH20 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH21 : (0 <= said_true)) (PreH22 : (said_true <= 1)) (PreH23 : (0 <= said_false)) (PreH24 : (said_false <= 1)) (PreH25 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  ((( &( "statements" ) )) # Ptr  |-> statements)
  **  ((( &( "statement_count" ) )) # Int  |-> statement_count)
  **  ((( &( "person_count" ) )) # Int  |-> person_count)
  **  ((( &( "liar_count" ) )) # Int  |-> liar_count)
  **  ((( &( "guilty" ) )) # Int  |-> guilty)
  **  ((( &( "day" ) )) # Int  |-> day)
  **  ((( &( "person" ) )) # Int  |-> person)
  **  ((( &( "forced_liars" ) )) # Int  |-> forced_liars)
  **  ((( &( "forced_truthful" ) )) # Int  |-> forced_truthful)
  **  ((( &( "said_true" ) )) # Int  |-> said_true)
  **  ((( &( "said_false" ) )) # Int  |-> said_false)
  **  (IntArray2.full statements statement_count 3 rows )
|--
  “ ((forced_liars + said_false ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (forced_liars + said_false )) ”
.

Definition p1039_is_possible_safety_wit_35 :=
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (said_true = 0)) (PreH2 : (i >= statement_count)) (PreH3 : (0 <= statement_count)) (PreH4 : (statement_count <= 100)) (PreH5 : (1 <= person_count)) (PreH6 : (person_count <= 20)) (PreH7 : (0 <= person)) (PreH8 : (person < person_count)) (PreH9 : (0 <= i)) (PreH10 : (i <= statement_count)) (PreH11 : (0 <= forced_liars)) (PreH12 : (forced_liars <= person)) (PreH13 : (0 <= forced_truthful)) (PreH14 : (forced_truthful <= person)) (PreH15 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH16 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH17 : (NoConflict rows guilty day person )) (PreH18 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH19 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH20 : (0 <= said_true)) (PreH21 : (said_true <= 1)) (PreH22 : (0 <= said_false)) (PreH23 : (said_false <= 1)) (PreH24 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  ((( &( "statements" ) )) # Ptr  |-> statements)
  **  ((( &( "statement_count" ) )) # Int  |-> statement_count)
  **  ((( &( "person_count" ) )) # Int  |-> person_count)
  **  ((( &( "liar_count" ) )) # Int  |-> liar_count)
  **  ((( &( "guilty" ) )) # Int  |-> guilty)
  **  ((( &( "day" ) )) # Int  |-> day)
  **  ((( &( "person" ) )) # Int  |-> person)
  **  ((( &( "forced_liars" ) )) # Int  |-> (forced_liars + said_false ))
  **  ((( &( "forced_truthful" ) )) # Int  |-> forced_truthful)
  **  ((( &( "said_true" ) )) # Int  |-> said_true)
  **  ((( &( "said_false" ) )) # Int  |-> said_false)
  **  (IntArray2.full statements statement_count 3 rows )
|--
  “ ((forced_truthful + said_true ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (forced_truthful + said_true )) ”
.

Definition p1039_is_possible_safety_wit_36 :=
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (said_false = 0)) (PreH2 : (said_true <> 0)) (PreH3 : (i >= statement_count)) (PreH4 : (0 <= statement_count)) (PreH5 : (statement_count <= 100)) (PreH6 : (1 <= person_count)) (PreH7 : (person_count <= 20)) (PreH8 : (0 <= person)) (PreH9 : (person < person_count)) (PreH10 : (0 <= i)) (PreH11 : (i <= statement_count)) (PreH12 : (0 <= forced_liars)) (PreH13 : (forced_liars <= person)) (PreH14 : (0 <= forced_truthful)) (PreH15 : (forced_truthful <= person)) (PreH16 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH17 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH18 : (NoConflict rows guilty day person )) (PreH19 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH20 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH21 : (0 <= said_true)) (PreH22 : (said_true <= 1)) (PreH23 : (0 <= said_false)) (PreH24 : (said_false <= 1)) (PreH25 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  ((( &( "statements" ) )) # Ptr  |-> statements)
  **  ((( &( "statement_count" ) )) # Int  |-> statement_count)
  **  ((( &( "person_count" ) )) # Int  |-> person_count)
  **  ((( &( "liar_count" ) )) # Int  |-> liar_count)
  **  ((( &( "guilty" ) )) # Int  |-> guilty)
  **  ((( &( "day" ) )) # Int  |-> day)
  **  ((( &( "person" ) )) # Int  |-> person)
  **  ((( &( "forced_liars" ) )) # Int  |-> (forced_liars + said_false ))
  **  ((( &( "forced_truthful" ) )) # Int  |-> forced_truthful)
  **  ((( &( "said_true" ) )) # Int  |-> said_true)
  **  ((( &( "said_false" ) )) # Int  |-> said_false)
  **  (IntArray2.full statements statement_count 3 rows )
|--
  “ ((forced_truthful + said_true ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (forced_truthful + said_true )) ”
.

Definition p1039_is_possible_safety_wit_37 :=
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (said_true = 0)) (PreH2 : (i >= statement_count)) (PreH3 : (0 <= statement_count)) (PreH4 : (statement_count <= 100)) (PreH5 : (1 <= person_count)) (PreH6 : (person_count <= 20)) (PreH7 : (0 <= person)) (PreH8 : (person < person_count)) (PreH9 : (0 <= i)) (PreH10 : (i <= statement_count)) (PreH11 : (0 <= forced_liars)) (PreH12 : (forced_liars <= person)) (PreH13 : (0 <= forced_truthful)) (PreH14 : (forced_truthful <= person)) (PreH15 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH16 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH17 : (NoConflict rows guilty day person )) (PreH18 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH19 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH20 : (0 <= said_true)) (PreH21 : (said_true <= 1)) (PreH22 : (0 <= said_false)) (PreH23 : (said_false <= 1)) (PreH24 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  ((( &( "statements" ) )) # Ptr  |-> statements)
  **  ((( &( "statement_count" ) )) # Int  |-> statement_count)
  **  ((( &( "person_count" ) )) # Int  |-> person_count)
  **  ((( &( "liar_count" ) )) # Int  |-> liar_count)
  **  ((( &( "guilty" ) )) # Int  |-> guilty)
  **  ((( &( "day" ) )) # Int  |-> day)
  **  ((( &( "person" ) )) # Int  |-> person)
  **  ((( &( "forced_liars" ) )) # Int  |-> (forced_liars + said_false ))
  **  ((( &( "forced_truthful" ) )) # Int  |-> (forced_truthful + said_true ))
  **  (IntArray2.full statements statement_count 3 rows )
|--
  “ ((person + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (person + 1 )) ”
.

Definition p1039_is_possible_safety_wit_38 :=
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (said_true = 0)) (PreH2 : (i >= statement_count)) (PreH3 : (0 <= statement_count)) (PreH4 : (statement_count <= 100)) (PreH5 : (1 <= person_count)) (PreH6 : (person_count <= 20)) (PreH7 : (0 <= person)) (PreH8 : (person < person_count)) (PreH9 : (0 <= i)) (PreH10 : (i <= statement_count)) (PreH11 : (0 <= forced_liars)) (PreH12 : (forced_liars <= person)) (PreH13 : (0 <= forced_truthful)) (PreH14 : (forced_truthful <= person)) (PreH15 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH16 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH17 : (NoConflict rows guilty day person )) (PreH18 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH19 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH20 : (0 <= said_true)) (PreH21 : (said_true <= 1)) (PreH22 : (0 <= said_false)) (PreH23 : (said_false <= 1)) (PreH24 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  ((( &( "statements" ) )) # Ptr  |-> statements)
  **  ((( &( "statement_count" ) )) # Int  |-> statement_count)
  **  ((( &( "person_count" ) )) # Int  |-> person_count)
  **  ((( &( "liar_count" ) )) # Int  |-> liar_count)
  **  ((( &( "guilty" ) )) # Int  |-> guilty)
  **  ((( &( "day" ) )) # Int  |-> day)
  **  ((( &( "person" ) )) # Int  |-> person)
  **  ((( &( "forced_liars" ) )) # Int  |-> (forced_liars + said_false ))
  **  ((( &( "forced_truthful" ) )) # Int  |-> (forced_truthful + said_true ))
  **  (IntArray2.full statements statement_count 3 rows )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p1039_is_possible_safety_wit_39 :=
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (said_false = 0)) (PreH2 : (said_true <> 0)) (PreH3 : (i >= statement_count)) (PreH4 : (0 <= statement_count)) (PreH5 : (statement_count <= 100)) (PreH6 : (1 <= person_count)) (PreH7 : (person_count <= 20)) (PreH8 : (0 <= person)) (PreH9 : (person < person_count)) (PreH10 : (0 <= i)) (PreH11 : (i <= statement_count)) (PreH12 : (0 <= forced_liars)) (PreH13 : (forced_liars <= person)) (PreH14 : (0 <= forced_truthful)) (PreH15 : (forced_truthful <= person)) (PreH16 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH17 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH18 : (NoConflict rows guilty day person )) (PreH19 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH20 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH21 : (0 <= said_true)) (PreH22 : (said_true <= 1)) (PreH23 : (0 <= said_false)) (PreH24 : (said_false <= 1)) (PreH25 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  ((( &( "statements" ) )) # Ptr  |-> statements)
  **  ((( &( "statement_count" ) )) # Int  |-> statement_count)
  **  ((( &( "person_count" ) )) # Int  |-> person_count)
  **  ((( &( "liar_count" ) )) # Int  |-> liar_count)
  **  ((( &( "guilty" ) )) # Int  |-> guilty)
  **  ((( &( "day" ) )) # Int  |-> day)
  **  ((( &( "person" ) )) # Int  |-> person)
  **  ((( &( "forced_liars" ) )) # Int  |-> (forced_liars + said_false ))
  **  ((( &( "forced_truthful" ) )) # Int  |-> (forced_truthful + said_true ))
  **  (IntArray2.full statements statement_count 3 rows )
|--
  “ ((person + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (person + 1 )) ”
.

Definition p1039_is_possible_safety_wit_40 :=
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (said_false = 0)) (PreH2 : (said_true <> 0)) (PreH3 : (i >= statement_count)) (PreH4 : (0 <= statement_count)) (PreH5 : (statement_count <= 100)) (PreH6 : (1 <= person_count)) (PreH7 : (person_count <= 20)) (PreH8 : (0 <= person)) (PreH9 : (person < person_count)) (PreH10 : (0 <= i)) (PreH11 : (i <= statement_count)) (PreH12 : (0 <= forced_liars)) (PreH13 : (forced_liars <= person)) (PreH14 : (0 <= forced_truthful)) (PreH15 : (forced_truthful <= person)) (PreH16 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH17 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH18 : (NoConflict rows guilty day person )) (PreH19 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH20 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH21 : (0 <= said_true)) (PreH22 : (said_true <= 1)) (PreH23 : (0 <= said_false)) (PreH24 : (said_false <= 1)) (PreH25 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  ((( &( "statements" ) )) # Ptr  |-> statements)
  **  ((( &( "statement_count" ) )) # Int  |-> statement_count)
  **  ((( &( "person_count" ) )) # Int  |-> person_count)
  **  ((( &( "liar_count" ) )) # Int  |-> liar_count)
  **  ((( &( "guilty" ) )) # Int  |-> guilty)
  **  ((( &( "day" ) )) # Int  |-> day)
  **  ((( &( "person" ) )) # Int  |-> person)
  **  ((( &( "forced_liars" ) )) # Int  |-> (forced_liars + said_false ))
  **  ((( &( "forced_truthful" ) )) # Int  |-> (forced_truthful + said_true ))
  **  (IntArray2.full statements statement_count 3 rows )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p1039_is_possible_safety_wit_41 :=
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (person: Z) (forced_liars: Z) (forced_truthful: Z)  `(Inhabited (@list Z)) (PreH1 : (forced_liars <= liar_count)) (PreH2 : (person >= person_count)) (PreH3 : (0 <= statement_count)) (PreH4 : (statement_count <= 100)) (PreH5 : (1 <= person_count)) (PreH6 : (person_count <= 20)) (PreH7 : (0 <= person)) (PreH8 : (person <= person_count)) (PreH9 : (0 <= forced_liars)) (PreH10 : (forced_liars <= person)) (PreH11 : (0 <= forced_truthful)) (PreH12 : (forced_truthful <= person)) (PreH13 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH14 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH15 : (NoConflict rows guilty day person )) (PreH16 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)))),
  ((( &( "statements" ) )) # Ptr  |-> statements)
  **  ((( &( "statement_count" ) )) # Int  |-> statement_count)
  **  ((( &( "person_count" ) )) # Int  |-> person_count)
  **  ((( &( "liar_count" ) )) # Int  |-> liar_count)
  **  ((( &( "guilty" ) )) # Int  |-> guilty)
  **  ((( &( "day" ) )) # Int  |-> day)
  **  ((( &( "forced_liars" ) )) # Int  |-> forced_liars)
  **  ((( &( "forced_truthful" ) )) # Int  |-> forced_truthful)
  **  (IntArray2.full statements statement_count 3 rows )
|--
  “ ((person_count - forced_truthful ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (person_count - forced_truthful )) ”
.

Definition p1039_is_possible_entail_wit_1 :=
(
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= statement_count)) (PreH2 : (statement_count <= 100)) (PreH3 : (1 <= person_count)) (PreH4 : (person_count <= 20)) (PreH5 : (0 <= liar_count)) (PreH6 : (liar_count <= person_count)) (PreH7 : (0 <= guilty)) (PreH8 : (guilty < person_count)) (PreH9 : (0 <= day)) (PreH10 : (day < 7)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((((((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)) /\ (0 <= (Znth 1 (Znth i rows inhabitant) 0))) /\ ((Znth 1 (Znth i rows inhabitant) 0) <= 2)) /\ (0 <= (Znth 2 (Znth i rows inhabitant) 0))) /\ ((((Znth 1 (Znth i rows inhabitant) 0) = 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < 7)) \/ (((Znth 1 (Znth i rows inhabitant) 0) <> 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < person_count)))))),
  (IntArray2.full statements statement_count 3 rows )
|--
  “ (0 <= statement_count) ”
  &&  “ (statement_count <= 100) ”
  &&  “ (1 <= person_count) ”
  &&  “ (person_count <= 20) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= person_count) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 0) ”
  &&  “ ((ForcedCount (rows) (guilty) (day) (0) (0)) = 0) ”
  &&  “ ((ForcedCount (rows) (guilty) (day) (0) (1)) = 0) ”
  &&  “ (NoConflict rows guilty day 0 ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count))) ”
  &&  (IntArray2.full statements statement_count 3 rows )
) \/
(
forall (rows: (@list (@list Z))) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= statement_count)) (PreH2 : (statement_count <= 100)) (PreH3 : (1 <= person_count)) (PreH4 : (person_count <= 20)) (PreH5 : (0 <= liar_count)) (PreH6 : (liar_count <= person_count)) (PreH7 : (0 <= guilty)) (PreH8 : (guilty < person_count)) (PreH9 : (0 <= day)) (PreH10 : (day < 7)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((((((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)) /\ (0 <= (Znth 1 (Znth i rows inhabitant) 0))) /\ ((Znth 1 (Znth i rows inhabitant) 0) <= 2)) /\ (0 <= (Znth 2 (Znth i rows inhabitant) 0))) /\ ((((Znth 1 (Znth i rows inhabitant) 0) = 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < 7)) \/ (((Znth 1 (Znth i rows inhabitant) 0) <> 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < person_count)))))),
  TT && emp 
|--
  “ forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count))) ”
  &&  “ (NoConflict rows guilty day 0 ) ”
  &&  “ ((ForcedCount (rows) (guilty) (day) (0) (1)) = 0) ”
  &&  “ ((ForcedCount (rows) (guilty) (day) (0) (0)) = 0) ”
  &&  emp
).

Definition p1039_is_possible_entail_wit_1_split_goal_1 :=
forall (rows: (@list (@list Z))) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= statement_count)) (PreH2 : (statement_count <= 100)) (PreH3 : (1 <= person_count)) (PreH4 : (person_count <= 20)) (PreH5 : (0 <= liar_count)) (PreH6 : (liar_count <= person_count)) (PreH7 : (0 <= guilty)) (PreH8 : (guilty < person_count)) (PreH9 : (0 <= day)) (PreH10 : (day < 7)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((((((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)) /\ (0 <= (Znth 1 (Znth i rows inhabitant) 0))) /\ ((Znth 1 (Znth i rows inhabitant) 0) <= 2)) /\ (0 <= (Znth 2 (Znth i rows inhabitant) 0))) /\ ((((Znth 1 (Znth i rows inhabitant) 0) = 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < 7)) \/ (((Znth 1 (Znth i rows inhabitant) 0) <> 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < person_count)))))),
  forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)))
.

Definition p1039_is_possible_entail_wit_1_split_goal_2 :=
forall (rows: (@list (@list Z))) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= statement_count)) (PreH2 : (statement_count <= 100)) (PreH3 : (1 <= person_count)) (PreH4 : (person_count <= 20)) (PreH5 : (0 <= liar_count)) (PreH6 : (liar_count <= person_count)) (PreH7 : (0 <= guilty)) (PreH8 : (guilty < person_count)) (PreH9 : (0 <= day)) (PreH10 : (day < 7)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((((((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)) /\ (0 <= (Znth 1 (Znth i rows inhabitant) 0))) /\ ((Znth 1 (Znth i rows inhabitant) 0) <= 2)) /\ (0 <= (Znth 2 (Znth i rows inhabitant) 0))) /\ ((((Znth 1 (Znth i rows inhabitant) 0) = 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < 7)) \/ (((Znth 1 (Znth i rows inhabitant) 0) <> 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < person_count)))))),
  (NoConflict rows guilty day 0 )
.

Definition p1039_is_possible_entail_wit_1_split_goal_3 :=
forall (rows: (@list (@list Z))) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= statement_count)) (PreH2 : (statement_count <= 100)) (PreH3 : (1 <= person_count)) (PreH4 : (person_count <= 20)) (PreH5 : (0 <= liar_count)) (PreH6 : (liar_count <= person_count)) (PreH7 : (0 <= guilty)) (PreH8 : (guilty < person_count)) (PreH9 : (0 <= day)) (PreH10 : (day < 7)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((((((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)) /\ (0 <= (Znth 1 (Znth i rows inhabitant) 0))) /\ ((Znth 1 (Znth i rows inhabitant) 0) <= 2)) /\ (0 <= (Znth 2 (Znth i rows inhabitant) 0))) /\ ((((Znth 1 (Znth i rows inhabitant) 0) = 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < 7)) \/ (((Znth 1 (Znth i rows inhabitant) 0) <> 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < person_count)))))),
  ((ForcedCount (rows) (guilty) (day) (0) (1)) = 0)
.

Definition p1039_is_possible_entail_wit_1_split_goal_4 :=
forall (rows: (@list (@list Z))) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= statement_count)) (PreH2 : (statement_count <= 100)) (PreH3 : (1 <= person_count)) (PreH4 : (person_count <= 20)) (PreH5 : (0 <= liar_count)) (PreH6 : (liar_count <= person_count)) (PreH7 : (0 <= guilty)) (PreH8 : (guilty < person_count)) (PreH9 : (0 <= day)) (PreH10 : (day < 7)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((((((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)) /\ (0 <= (Znth 1 (Znth i rows inhabitant) 0))) /\ ((Znth 1 (Znth i rows inhabitant) 0) <= 2)) /\ (0 <= (Znth 2 (Znth i rows inhabitant) 0))) /\ ((((Znth 1 (Znth i rows inhabitant) 0) = 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < 7)) \/ (((Znth 1 (Znth i rows inhabitant) 0) <> 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < person_count)))))),
  ((ForcedCount (rows) (guilty) (day) (0) (0)) = 0)
.

Definition p1039_is_possible_entail_wit_2 :=
(
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (guilty: Z) (day: Z) (person: Z) (forced_liars: Z) (forced_truthful: Z)  `(Inhabited (@list Z)) (PreH1 : (person < person_count)) (PreH2 : (0 <= statement_count)) (PreH3 : (statement_count <= 100)) (PreH4 : (1 <= person_count)) (PreH5 : (person_count <= 20)) (PreH6 : (0 <= person)) (PreH7 : (person <= person_count)) (PreH8 : (0 <= forced_liars)) (PreH9 : (forced_liars <= person)) (PreH10 : (0 <= forced_truthful)) (PreH11 : (forced_truthful <= person)) (PreH12 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH13 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH14 : (NoConflict rows guilty day person )) (PreH15 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)))),
  (IntArray2.full statements statement_count 3 rows )
|--
  “ (0 <= statement_count) ”
  &&  “ (statement_count <= 100) ”
  &&  “ (1 <= person_count) ”
  &&  “ (person_count <= 20) ”
  &&  “ (0 <= person) ”
  &&  “ (person < person_count) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= statement_count) ”
  &&  “ (0 <= forced_liars) ”
  &&  “ (forced_liars <= person) ”
  &&  “ (0 <= forced_truthful) ”
  &&  “ (forced_truthful <= person) ”
  &&  “ ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars) ”
  &&  “ ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful) ”
  &&  “ (NoConflict rows guilty day person ) ”
  &&  “ (0 = (Z.b2z ((Said (((@sublist (@list Z)) (0) (0) (rows))) (guilty) (day) (person) (1))))) ”
  &&  “ (0 = (Z.b2z ((Said (((@sublist (@list Z)) (0) (0) (rows))) (guilty) (day) (person) (0))))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 1) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 1) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count))) ”
  &&  (IntArray2.full statements statement_count 3 rows )
) \/
(
forall (rows: (@list (@list Z))) (statement_count: Z) (person_count: Z) (guilty: Z) (day: Z) (person: Z) (forced_liars: Z) (forced_truthful: Z)  `(Inhabited (@list Z)) (PreH1 : (person < person_count)) (PreH2 : (0 <= statement_count)) (PreH3 : (statement_count <= 100)) (PreH4 : (1 <= person_count)) (PreH5 : (person_count <= 20)) (PreH6 : (0 <= person)) (PreH7 : (person <= person_count)) (PreH8 : (0 <= forced_liars)) (PreH9 : (forced_liars <= person)) (PreH10 : (0 <= forced_truthful)) (PreH11 : (forced_truthful <= person)) (PreH12 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH13 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH14 : (NoConflict rows guilty day person )) (PreH15 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)))),
  TT && emp 
|--
  “ (0 = (Z.b2z ((Said (((@sublist (@list Z)) (0) (0) (rows))) (guilty) (day) (person) (0))))) ”
  &&  “ (0 = (Z.b2z ((Said (((@sublist (@list Z)) (0) (0) (rows))) (guilty) (day) (person) (1))))) ”
  &&  emp
).

Definition p1039_is_possible_entail_wit_2_split_goal_1 :=
forall (rows: (@list (@list Z))) (statement_count: Z) (person_count: Z) (guilty: Z) (day: Z) (person: Z) (forced_liars: Z) (forced_truthful: Z)  `(Inhabited (@list Z)) (PreH1 : (person < person_count)) (PreH2 : (0 <= statement_count)) (PreH3 : (statement_count <= 100)) (PreH4 : (1 <= person_count)) (PreH5 : (person_count <= 20)) (PreH6 : (0 <= person)) (PreH7 : (person <= person_count)) (PreH8 : (0 <= forced_liars)) (PreH9 : (forced_liars <= person)) (PreH10 : (0 <= forced_truthful)) (PreH11 : (forced_truthful <= person)) (PreH12 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH13 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH14 : (NoConflict rows guilty day person )) (PreH15 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)))),
  (0 = (Z.b2z ((Said (((@sublist (@list Z)) (0) (0) (rows))) (guilty) (day) (person) (0)))))
.

Definition p1039_is_possible_entail_wit_2_split_goal_2 :=
forall (rows: (@list (@list Z))) (statement_count: Z) (person_count: Z) (guilty: Z) (day: Z) (person: Z) (forced_liars: Z) (forced_truthful: Z)  `(Inhabited (@list Z)) (PreH1 : (person < person_count)) (PreH2 : (0 <= statement_count)) (PreH3 : (statement_count <= 100)) (PreH4 : (1 <= person_count)) (PreH5 : (person_count <= 20)) (PreH6 : (0 <= person)) (PreH7 : (person <= person_count)) (PreH8 : (0 <= forced_liars)) (PreH9 : (forced_liars <= person)) (PreH10 : (0 <= forced_truthful)) (PreH11 : (forced_truthful <= person)) (PreH12 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH13 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH14 : (NoConflict rows guilty day person )) (PreH15 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)))),
  (0 = (Z.b2z ((Said (((@sublist (@list Z)) (0) (0) (rows))) (guilty) (day) (person) (1)))))
.

Definition p1039_is_possible_entail_wit_3_1 :=
(
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (2) ((Znth i rows inhabitant)) (0)) = day)) (PreH2 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) = 2)) (PreH3 : (((@Znth Z) (0) ((Znth i rows inhabitant)) (0)) = person)) (PreH4 : (i < statement_count)) (PreH5 : (0 <= statement_count)) (PreH6 : (statement_count <= 100)) (PreH7 : (1 <= person_count)) (PreH8 : (person_count <= 20)) (PreH9 : (0 <= person)) (PreH10 : (person < person_count)) (PreH11 : (0 <= i)) (PreH12 : (i <= statement_count)) (PreH13 : (0 <= forced_liars)) (PreH14 : (forced_liars <= person)) (PreH15 : (0 <= forced_truthful)) (PreH16 : (forced_truthful <= person)) (PreH17 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH18 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH19 : (NoConflict rows guilty day person )) (PreH20 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH21 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH22 : (0 <= said_true)) (PreH23 : (said_true <= 1)) (PreH24 : (0 <= said_false)) (PreH25 : (said_false <= 1)) (PreH26 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  (IntArray2.full statements statement_count 3 rows )
|--
  “ (0 <= statement_count) ”
  &&  “ (statement_count <= 100) ”
  &&  “ (1 <= person_count) ”
  &&  “ (person_count <= 20) ”
  &&  “ (0 <= person) ”
  &&  “ (person < person_count) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= statement_count) ”
  &&  “ (0 <= forced_liars) ”
  &&  “ (forced_liars <= person) ”
  &&  “ (0 <= forced_truthful) ”
  &&  “ (forced_truthful <= person) ”
  &&  “ ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars) ”
  &&  “ ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful) ”
  &&  “ (NoConflict rows guilty day person ) ”
  &&  “ (1 = (Z.b2z ((Said (((@sublist (@list Z)) (0) ((i + 1 )) (rows))) (guilty) (day) (person) (1))))) ”
  &&  “ (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) ((i + 1 )) (rows))) (guilty) (day) (person) (0))))) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 <= 1) ”
  &&  “ (0 <= said_false) ”
  &&  “ (said_false <= 1) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count))) ”
  &&  (IntArray2.full statements statement_count 3 rows )
) \/
(
forall (rows: (@list (@list Z))) (statement_count: Z) (person_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (2) ((Znth i rows inhabitant)) (0)) = day)) (PreH2 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) = 2)) (PreH3 : (((@Znth Z) (0) ((Znth i rows inhabitant)) (0)) = person)) (PreH4 : (i < statement_count)) (PreH5 : (0 <= statement_count)) (PreH6 : (statement_count <= 100)) (PreH7 : (1 <= person_count)) (PreH8 : (person_count <= 20)) (PreH9 : (0 <= person)) (PreH10 : (person < person_count)) (PreH11 : (0 <= i)) (PreH12 : (i <= statement_count)) (PreH13 : (0 <= forced_liars)) (PreH14 : (forced_liars <= person)) (PreH15 : (0 <= forced_truthful)) (PreH16 : (forced_truthful <= person)) (PreH17 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH18 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH19 : (NoConflict rows guilty day person )) (PreH20 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH21 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH22 : (0 <= said_true)) (PreH23 : (said_true <= 1)) (PreH24 : (0 <= said_false)) (PreH25 : (said_false <= 1)) (PreH26 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  TT && emp 
|--
  “ (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) ((i + 1 )) (rows))) (guilty) (day) (person) (0))))) ”
  &&  “ (1 = (Z.b2z ((Said (((@sublist (@list Z)) (0) ((i + 1 )) (rows))) (guilty) (day) (person) (1))))) ”
  &&  emp
).

Definition p1039_is_possible_entail_wit_3_1_split_goal_1 :=
forall (rows: (@list (@list Z))) (statement_count: Z) (person_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (2) ((Znth i rows inhabitant)) (0)) = day)) (PreH2 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) = 2)) (PreH3 : (((@Znth Z) (0) ((Znth i rows inhabitant)) (0)) = person)) (PreH4 : (i < statement_count)) (PreH5 : (0 <= statement_count)) (PreH6 : (statement_count <= 100)) (PreH7 : (1 <= person_count)) (PreH8 : (person_count <= 20)) (PreH9 : (0 <= person)) (PreH10 : (person < person_count)) (PreH11 : (0 <= i)) (PreH12 : (i <= statement_count)) (PreH13 : (0 <= forced_liars)) (PreH14 : (forced_liars <= person)) (PreH15 : (0 <= forced_truthful)) (PreH16 : (forced_truthful <= person)) (PreH17 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH18 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH19 : (NoConflict rows guilty day person )) (PreH20 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH21 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH22 : (0 <= said_true)) (PreH23 : (said_true <= 1)) (PreH24 : (0 <= said_false)) (PreH25 : (said_false <= 1)) (PreH26 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) ((i + 1 )) (rows))) (guilty) (day) (person) (0)))))
.

Definition p1039_is_possible_entail_wit_3_1_split_goal_2 :=
forall (rows: (@list (@list Z))) (statement_count: Z) (person_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (2) ((Znth i rows inhabitant)) (0)) = day)) (PreH2 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) = 2)) (PreH3 : (((@Znth Z) (0) ((Znth i rows inhabitant)) (0)) = person)) (PreH4 : (i < statement_count)) (PreH5 : (0 <= statement_count)) (PreH6 : (statement_count <= 100)) (PreH7 : (1 <= person_count)) (PreH8 : (person_count <= 20)) (PreH9 : (0 <= person)) (PreH10 : (person < person_count)) (PreH11 : (0 <= i)) (PreH12 : (i <= statement_count)) (PreH13 : (0 <= forced_liars)) (PreH14 : (forced_liars <= person)) (PreH15 : (0 <= forced_truthful)) (PreH16 : (forced_truthful <= person)) (PreH17 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH18 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH19 : (NoConflict rows guilty day person )) (PreH20 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH21 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH22 : (0 <= said_true)) (PreH23 : (said_true <= 1)) (PreH24 : (0 <= said_false)) (PreH25 : (said_false <= 1)) (PreH26 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  (1 = (Z.b2z ((Said (((@sublist (@list Z)) (0) ((i + 1 )) (rows))) (guilty) (day) (person) (1)))))
.

Definition p1039_is_possible_entail_wit_3_2 :=
(
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (2) ((Znth i rows inhabitant)) (0)) <> guilty)) (PreH2 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) = 1)) (PreH3 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) <> 2)) (PreH4 : (((@Znth Z) (0) ((Znth i rows inhabitant)) (0)) = person)) (PreH5 : (i < statement_count)) (PreH6 : (0 <= statement_count)) (PreH7 : (statement_count <= 100)) (PreH8 : (1 <= person_count)) (PreH9 : (person_count <= 20)) (PreH10 : (0 <= person)) (PreH11 : (person < person_count)) (PreH12 : (0 <= i)) (PreH13 : (i <= statement_count)) (PreH14 : (0 <= forced_liars)) (PreH15 : (forced_liars <= person)) (PreH16 : (0 <= forced_truthful)) (PreH17 : (forced_truthful <= person)) (PreH18 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH19 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH20 : (NoConflict rows guilty day person )) (PreH21 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH22 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH23 : (0 <= said_true)) (PreH24 : (said_true <= 1)) (PreH25 : (0 <= said_false)) (PreH26 : (said_false <= 1)) (PreH27 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  (IntArray2.full statements statement_count 3 rows )
|--
  “ (0 <= statement_count) ”
  &&  “ (statement_count <= 100) ”
  &&  “ (1 <= person_count) ”
  &&  “ (person_count <= 20) ”
  &&  “ (0 <= person) ”
  &&  “ (person < person_count) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= statement_count) ”
  &&  “ (0 <= forced_liars) ”
  &&  “ (forced_liars <= person) ”
  &&  “ (0 <= forced_truthful) ”
  &&  “ (forced_truthful <= person) ”
  &&  “ ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars) ”
  &&  “ ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful) ”
  &&  “ (NoConflict rows guilty day person ) ”
  &&  “ (1 = (Z.b2z ((Said (((@sublist (@list Z)) (0) ((i + 1 )) (rows))) (guilty) (day) (person) (1))))) ”
  &&  “ (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) ((i + 1 )) (rows))) (guilty) (day) (person) (0))))) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 <= 1) ”
  &&  “ (0 <= said_false) ”
  &&  “ (said_false <= 1) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count))) ”
  &&  (IntArray2.full statements statement_count 3 rows )
) \/
(
forall (rows: (@list (@list Z))) (statement_count: Z) (person_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (2) ((Znth i rows inhabitant)) (0)) <> guilty)) (PreH2 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) = 1)) (PreH3 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) <> 2)) (PreH4 : (((@Znth Z) (0) ((Znth i rows inhabitant)) (0)) = person)) (PreH5 : (i < statement_count)) (PreH6 : (0 <= statement_count)) (PreH7 : (statement_count <= 100)) (PreH8 : (1 <= person_count)) (PreH9 : (person_count <= 20)) (PreH10 : (0 <= person)) (PreH11 : (person < person_count)) (PreH12 : (0 <= i)) (PreH13 : (i <= statement_count)) (PreH14 : (0 <= forced_liars)) (PreH15 : (forced_liars <= person)) (PreH16 : (0 <= forced_truthful)) (PreH17 : (forced_truthful <= person)) (PreH18 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH19 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH20 : (NoConflict rows guilty day person )) (PreH21 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH22 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH23 : (0 <= said_true)) (PreH24 : (said_true <= 1)) (PreH25 : (0 <= said_false)) (PreH26 : (said_false <= 1)) (PreH27 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  TT && emp 
|--
  “ (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) ((i + 1 )) (rows))) (guilty) (day) (person) (0))))) ”
  &&  “ (1 = (Z.b2z ((Said (((@sublist (@list Z)) (0) ((i + 1 )) (rows))) (guilty) (day) (person) (1))))) ”
  &&  emp
).

Definition p1039_is_possible_entail_wit_3_2_split_goal_1 :=
forall (rows: (@list (@list Z))) (statement_count: Z) (person_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (2) ((Znth i rows inhabitant)) (0)) <> guilty)) (PreH2 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) = 1)) (PreH3 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) <> 2)) (PreH4 : (((@Znth Z) (0) ((Znth i rows inhabitant)) (0)) = person)) (PreH5 : (i < statement_count)) (PreH6 : (0 <= statement_count)) (PreH7 : (statement_count <= 100)) (PreH8 : (1 <= person_count)) (PreH9 : (person_count <= 20)) (PreH10 : (0 <= person)) (PreH11 : (person < person_count)) (PreH12 : (0 <= i)) (PreH13 : (i <= statement_count)) (PreH14 : (0 <= forced_liars)) (PreH15 : (forced_liars <= person)) (PreH16 : (0 <= forced_truthful)) (PreH17 : (forced_truthful <= person)) (PreH18 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH19 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH20 : (NoConflict rows guilty day person )) (PreH21 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH22 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH23 : (0 <= said_true)) (PreH24 : (said_true <= 1)) (PreH25 : (0 <= said_false)) (PreH26 : (said_false <= 1)) (PreH27 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) ((i + 1 )) (rows))) (guilty) (day) (person) (0)))))
.

Definition p1039_is_possible_entail_wit_3_2_split_goal_2 :=
forall (rows: (@list (@list Z))) (statement_count: Z) (person_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (2) ((Znth i rows inhabitant)) (0)) <> guilty)) (PreH2 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) = 1)) (PreH3 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) <> 2)) (PreH4 : (((@Znth Z) (0) ((Znth i rows inhabitant)) (0)) = person)) (PreH5 : (i < statement_count)) (PreH6 : (0 <= statement_count)) (PreH7 : (statement_count <= 100)) (PreH8 : (1 <= person_count)) (PreH9 : (person_count <= 20)) (PreH10 : (0 <= person)) (PreH11 : (person < person_count)) (PreH12 : (0 <= i)) (PreH13 : (i <= statement_count)) (PreH14 : (0 <= forced_liars)) (PreH15 : (forced_liars <= person)) (PreH16 : (0 <= forced_truthful)) (PreH17 : (forced_truthful <= person)) (PreH18 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH19 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH20 : (NoConflict rows guilty day person )) (PreH21 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH22 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH23 : (0 <= said_true)) (PreH24 : (said_true <= 1)) (PreH25 : (0 <= said_false)) (PreH26 : (said_false <= 1)) (PreH27 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  (1 = (Z.b2z ((Said (((@sublist (@list Z)) (0) ((i + 1 )) (rows))) (guilty) (day) (person) (1)))))
.

Definition p1039_is_possible_entail_wit_3_3 :=
(
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (2) ((Znth i rows inhabitant)) (0)) = guilty)) (PreH2 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) <> 1)) (PreH3 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) <> 2)) (PreH4 : (((@Znth Z) (0) ((Znth i rows inhabitant)) (0)) = person)) (PreH5 : (i < statement_count)) (PreH6 : (0 <= statement_count)) (PreH7 : (statement_count <= 100)) (PreH8 : (1 <= person_count)) (PreH9 : (person_count <= 20)) (PreH10 : (0 <= person)) (PreH11 : (person < person_count)) (PreH12 : (0 <= i)) (PreH13 : (i <= statement_count)) (PreH14 : (0 <= forced_liars)) (PreH15 : (forced_liars <= person)) (PreH16 : (0 <= forced_truthful)) (PreH17 : (forced_truthful <= person)) (PreH18 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH19 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH20 : (NoConflict rows guilty day person )) (PreH21 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH22 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH23 : (0 <= said_true)) (PreH24 : (said_true <= 1)) (PreH25 : (0 <= said_false)) (PreH26 : (said_false <= 1)) (PreH27 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  (IntArray2.full statements statement_count 3 rows )
|--
  “ (0 <= statement_count) ”
  &&  “ (statement_count <= 100) ”
  &&  “ (1 <= person_count) ”
  &&  “ (person_count <= 20) ”
  &&  “ (0 <= person) ”
  &&  “ (person < person_count) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= statement_count) ”
  &&  “ (0 <= forced_liars) ”
  &&  “ (forced_liars <= person) ”
  &&  “ (0 <= forced_truthful) ”
  &&  “ (forced_truthful <= person) ”
  &&  “ ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars) ”
  &&  “ ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful) ”
  &&  “ (NoConflict rows guilty day person ) ”
  &&  “ (1 = (Z.b2z ((Said (((@sublist (@list Z)) (0) ((i + 1 )) (rows))) (guilty) (day) (person) (1))))) ”
  &&  “ (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) ((i + 1 )) (rows))) (guilty) (day) (person) (0))))) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 <= 1) ”
  &&  “ (0 <= said_false) ”
  &&  “ (said_false <= 1) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count))) ”
  &&  (IntArray2.full statements statement_count 3 rows )
) \/
(
forall (rows: (@list (@list Z))) (statement_count: Z) (person_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (2) ((Znth i rows inhabitant)) (0)) = guilty)) (PreH2 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) <> 1)) (PreH3 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) <> 2)) (PreH4 : (((@Znth Z) (0) ((Znth i rows inhabitant)) (0)) = person)) (PreH5 : (i < statement_count)) (PreH6 : (0 <= statement_count)) (PreH7 : (statement_count <= 100)) (PreH8 : (1 <= person_count)) (PreH9 : (person_count <= 20)) (PreH10 : (0 <= person)) (PreH11 : (person < person_count)) (PreH12 : (0 <= i)) (PreH13 : (i <= statement_count)) (PreH14 : (0 <= forced_liars)) (PreH15 : (forced_liars <= person)) (PreH16 : (0 <= forced_truthful)) (PreH17 : (forced_truthful <= person)) (PreH18 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH19 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH20 : (NoConflict rows guilty day person )) (PreH21 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH22 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH23 : (0 <= said_true)) (PreH24 : (said_true <= 1)) (PreH25 : (0 <= said_false)) (PreH26 : (said_false <= 1)) (PreH27 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  TT && emp 
|--
  “ (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) ((i + 1 )) (rows))) (guilty) (day) (person) (0))))) ”
  &&  “ (1 = (Z.b2z ((Said (((@sublist (@list Z)) (0) ((i + 1 )) (rows))) (guilty) (day) (person) (1))))) ”
  &&  emp
).

Definition p1039_is_possible_entail_wit_3_3_split_goal_1 :=
forall (rows: (@list (@list Z))) (statement_count: Z) (person_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (2) ((Znth i rows inhabitant)) (0)) = guilty)) (PreH2 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) <> 1)) (PreH3 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) <> 2)) (PreH4 : (((@Znth Z) (0) ((Znth i rows inhabitant)) (0)) = person)) (PreH5 : (i < statement_count)) (PreH6 : (0 <= statement_count)) (PreH7 : (statement_count <= 100)) (PreH8 : (1 <= person_count)) (PreH9 : (person_count <= 20)) (PreH10 : (0 <= person)) (PreH11 : (person < person_count)) (PreH12 : (0 <= i)) (PreH13 : (i <= statement_count)) (PreH14 : (0 <= forced_liars)) (PreH15 : (forced_liars <= person)) (PreH16 : (0 <= forced_truthful)) (PreH17 : (forced_truthful <= person)) (PreH18 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH19 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH20 : (NoConflict rows guilty day person )) (PreH21 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH22 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH23 : (0 <= said_true)) (PreH24 : (said_true <= 1)) (PreH25 : (0 <= said_false)) (PreH26 : (said_false <= 1)) (PreH27 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) ((i + 1 )) (rows))) (guilty) (day) (person) (0)))))
.

Definition p1039_is_possible_entail_wit_3_3_split_goal_2 :=
forall (rows: (@list (@list Z))) (statement_count: Z) (person_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (2) ((Znth i rows inhabitant)) (0)) = guilty)) (PreH2 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) <> 1)) (PreH3 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) <> 2)) (PreH4 : (((@Znth Z) (0) ((Znth i rows inhabitant)) (0)) = person)) (PreH5 : (i < statement_count)) (PreH6 : (0 <= statement_count)) (PreH7 : (statement_count <= 100)) (PreH8 : (1 <= person_count)) (PreH9 : (person_count <= 20)) (PreH10 : (0 <= person)) (PreH11 : (person < person_count)) (PreH12 : (0 <= i)) (PreH13 : (i <= statement_count)) (PreH14 : (0 <= forced_liars)) (PreH15 : (forced_liars <= person)) (PreH16 : (0 <= forced_truthful)) (PreH17 : (forced_truthful <= person)) (PreH18 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH19 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH20 : (NoConflict rows guilty day person )) (PreH21 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH22 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH23 : (0 <= said_true)) (PreH24 : (said_true <= 1)) (PreH25 : (0 <= said_false)) (PreH26 : (said_false <= 1)) (PreH27 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  (1 = (Z.b2z ((Said (((@sublist (@list Z)) (0) ((i + 1 )) (rows))) (guilty) (day) (person) (1)))))
.

Definition p1039_is_possible_entail_wit_3_4 :=
(
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (2) ((Znth i rows inhabitant)) (0)) <> day)) (PreH2 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) = 2)) (PreH3 : (((@Znth Z) (0) ((Znth i rows inhabitant)) (0)) = person)) (PreH4 : (i < statement_count)) (PreH5 : (0 <= statement_count)) (PreH6 : (statement_count <= 100)) (PreH7 : (1 <= person_count)) (PreH8 : (person_count <= 20)) (PreH9 : (0 <= person)) (PreH10 : (person < person_count)) (PreH11 : (0 <= i)) (PreH12 : (i <= statement_count)) (PreH13 : (0 <= forced_liars)) (PreH14 : (forced_liars <= person)) (PreH15 : (0 <= forced_truthful)) (PreH16 : (forced_truthful <= person)) (PreH17 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH18 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH19 : (NoConflict rows guilty day person )) (PreH20 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH21 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH22 : (0 <= said_true)) (PreH23 : (said_true <= 1)) (PreH24 : (0 <= said_false)) (PreH25 : (said_false <= 1)) (PreH26 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  (IntArray2.full statements statement_count 3 rows )
|--
  “ (0 <= statement_count) ”
  &&  “ (statement_count <= 100) ”
  &&  “ (1 <= person_count) ”
  &&  “ (person_count <= 20) ”
  &&  “ (0 <= person) ”
  &&  “ (person < person_count) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= statement_count) ”
  &&  “ (0 <= forced_liars) ”
  &&  “ (forced_liars <= person) ”
  &&  “ (0 <= forced_truthful) ”
  &&  “ (forced_truthful <= person) ”
  &&  “ ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars) ”
  &&  “ ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful) ”
  &&  “ (NoConflict rows guilty day person ) ”
  &&  “ (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) ((i + 1 )) (rows))) (guilty) (day) (person) (1))))) ”
  &&  “ (1 = (Z.b2z ((Said (((@sublist (@list Z)) (0) ((i + 1 )) (rows))) (guilty) (day) (person) (0))))) ”
  &&  “ (0 <= said_true) ”
  &&  “ (said_true <= 1) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 <= 1) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count))) ”
  &&  (IntArray2.full statements statement_count 3 rows )
) \/
(
forall (rows: (@list (@list Z))) (statement_count: Z) (person_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (2) ((Znth i rows inhabitant)) (0)) <> day)) (PreH2 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) = 2)) (PreH3 : (((@Znth Z) (0) ((Znth i rows inhabitant)) (0)) = person)) (PreH4 : (i < statement_count)) (PreH5 : (0 <= statement_count)) (PreH6 : (statement_count <= 100)) (PreH7 : (1 <= person_count)) (PreH8 : (person_count <= 20)) (PreH9 : (0 <= person)) (PreH10 : (person < person_count)) (PreH11 : (0 <= i)) (PreH12 : (i <= statement_count)) (PreH13 : (0 <= forced_liars)) (PreH14 : (forced_liars <= person)) (PreH15 : (0 <= forced_truthful)) (PreH16 : (forced_truthful <= person)) (PreH17 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH18 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH19 : (NoConflict rows guilty day person )) (PreH20 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH21 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH22 : (0 <= said_true)) (PreH23 : (said_true <= 1)) (PreH24 : (0 <= said_false)) (PreH25 : (said_false <= 1)) (PreH26 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  TT && emp 
|--
  “ (1 = (Z.b2z ((Said (((@sublist (@list Z)) (0) ((i + 1 )) (rows))) (guilty) (day) (person) (0))))) ”
  &&  “ (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) ((i + 1 )) (rows))) (guilty) (day) (person) (1))))) ”
  &&  emp
).

Definition p1039_is_possible_entail_wit_3_4_split_goal_1 :=
forall (rows: (@list (@list Z))) (statement_count: Z) (person_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (2) ((Znth i rows inhabitant)) (0)) <> day)) (PreH2 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) = 2)) (PreH3 : (((@Znth Z) (0) ((Znth i rows inhabitant)) (0)) = person)) (PreH4 : (i < statement_count)) (PreH5 : (0 <= statement_count)) (PreH6 : (statement_count <= 100)) (PreH7 : (1 <= person_count)) (PreH8 : (person_count <= 20)) (PreH9 : (0 <= person)) (PreH10 : (person < person_count)) (PreH11 : (0 <= i)) (PreH12 : (i <= statement_count)) (PreH13 : (0 <= forced_liars)) (PreH14 : (forced_liars <= person)) (PreH15 : (0 <= forced_truthful)) (PreH16 : (forced_truthful <= person)) (PreH17 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH18 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH19 : (NoConflict rows guilty day person )) (PreH20 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH21 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH22 : (0 <= said_true)) (PreH23 : (said_true <= 1)) (PreH24 : (0 <= said_false)) (PreH25 : (said_false <= 1)) (PreH26 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  (1 = (Z.b2z ((Said (((@sublist (@list Z)) (0) ((i + 1 )) (rows))) (guilty) (day) (person) (0)))))
.

Definition p1039_is_possible_entail_wit_3_4_split_goal_2 :=
forall (rows: (@list (@list Z))) (statement_count: Z) (person_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (2) ((Znth i rows inhabitant)) (0)) <> day)) (PreH2 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) = 2)) (PreH3 : (((@Znth Z) (0) ((Znth i rows inhabitant)) (0)) = person)) (PreH4 : (i < statement_count)) (PreH5 : (0 <= statement_count)) (PreH6 : (statement_count <= 100)) (PreH7 : (1 <= person_count)) (PreH8 : (person_count <= 20)) (PreH9 : (0 <= person)) (PreH10 : (person < person_count)) (PreH11 : (0 <= i)) (PreH12 : (i <= statement_count)) (PreH13 : (0 <= forced_liars)) (PreH14 : (forced_liars <= person)) (PreH15 : (0 <= forced_truthful)) (PreH16 : (forced_truthful <= person)) (PreH17 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH18 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH19 : (NoConflict rows guilty day person )) (PreH20 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH21 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH22 : (0 <= said_true)) (PreH23 : (said_true <= 1)) (PreH24 : (0 <= said_false)) (PreH25 : (said_false <= 1)) (PreH26 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) ((i + 1 )) (rows))) (guilty) (day) (person) (1)))))
.

Definition p1039_is_possible_entail_wit_3_5 :=
(
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (2) ((Znth i rows inhabitant)) (0)) = guilty)) (PreH2 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) = 1)) (PreH3 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) <> 2)) (PreH4 : (((@Znth Z) (0) ((Znth i rows inhabitant)) (0)) = person)) (PreH5 : (i < statement_count)) (PreH6 : (0 <= statement_count)) (PreH7 : (statement_count <= 100)) (PreH8 : (1 <= person_count)) (PreH9 : (person_count <= 20)) (PreH10 : (0 <= person)) (PreH11 : (person < person_count)) (PreH12 : (0 <= i)) (PreH13 : (i <= statement_count)) (PreH14 : (0 <= forced_liars)) (PreH15 : (forced_liars <= person)) (PreH16 : (0 <= forced_truthful)) (PreH17 : (forced_truthful <= person)) (PreH18 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH19 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH20 : (NoConflict rows guilty day person )) (PreH21 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH22 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH23 : (0 <= said_true)) (PreH24 : (said_true <= 1)) (PreH25 : (0 <= said_false)) (PreH26 : (said_false <= 1)) (PreH27 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  (IntArray2.full statements statement_count 3 rows )
|--
  “ (0 <= statement_count) ”
  &&  “ (statement_count <= 100) ”
  &&  “ (1 <= person_count) ”
  &&  “ (person_count <= 20) ”
  &&  “ (0 <= person) ”
  &&  “ (person < person_count) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= statement_count) ”
  &&  “ (0 <= forced_liars) ”
  &&  “ (forced_liars <= person) ”
  &&  “ (0 <= forced_truthful) ”
  &&  “ (forced_truthful <= person) ”
  &&  “ ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars) ”
  &&  “ ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful) ”
  &&  “ (NoConflict rows guilty day person ) ”
  &&  “ (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) ((i + 1 )) (rows))) (guilty) (day) (person) (1))))) ”
  &&  “ (1 = (Z.b2z ((Said (((@sublist (@list Z)) (0) ((i + 1 )) (rows))) (guilty) (day) (person) (0))))) ”
  &&  “ (0 <= said_true) ”
  &&  “ (said_true <= 1) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 <= 1) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count))) ”
  &&  (IntArray2.full statements statement_count 3 rows )
) \/
(
forall (rows: (@list (@list Z))) (statement_count: Z) (person_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (2) ((Znth i rows inhabitant)) (0)) = guilty)) (PreH2 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) = 1)) (PreH3 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) <> 2)) (PreH4 : (((@Znth Z) (0) ((Znth i rows inhabitant)) (0)) = person)) (PreH5 : (i < statement_count)) (PreH6 : (0 <= statement_count)) (PreH7 : (statement_count <= 100)) (PreH8 : (1 <= person_count)) (PreH9 : (person_count <= 20)) (PreH10 : (0 <= person)) (PreH11 : (person < person_count)) (PreH12 : (0 <= i)) (PreH13 : (i <= statement_count)) (PreH14 : (0 <= forced_liars)) (PreH15 : (forced_liars <= person)) (PreH16 : (0 <= forced_truthful)) (PreH17 : (forced_truthful <= person)) (PreH18 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH19 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH20 : (NoConflict rows guilty day person )) (PreH21 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH22 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH23 : (0 <= said_true)) (PreH24 : (said_true <= 1)) (PreH25 : (0 <= said_false)) (PreH26 : (said_false <= 1)) (PreH27 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  TT && emp 
|--
  “ (1 = (Z.b2z ((Said (((@sublist (@list Z)) (0) ((i + 1 )) (rows))) (guilty) (day) (person) (0))))) ”
  &&  “ (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) ((i + 1 )) (rows))) (guilty) (day) (person) (1))))) ”
  &&  emp
).

Definition p1039_is_possible_entail_wit_3_5_split_goal_1 :=
forall (rows: (@list (@list Z))) (statement_count: Z) (person_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (2) ((Znth i rows inhabitant)) (0)) = guilty)) (PreH2 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) = 1)) (PreH3 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) <> 2)) (PreH4 : (((@Znth Z) (0) ((Znth i rows inhabitant)) (0)) = person)) (PreH5 : (i < statement_count)) (PreH6 : (0 <= statement_count)) (PreH7 : (statement_count <= 100)) (PreH8 : (1 <= person_count)) (PreH9 : (person_count <= 20)) (PreH10 : (0 <= person)) (PreH11 : (person < person_count)) (PreH12 : (0 <= i)) (PreH13 : (i <= statement_count)) (PreH14 : (0 <= forced_liars)) (PreH15 : (forced_liars <= person)) (PreH16 : (0 <= forced_truthful)) (PreH17 : (forced_truthful <= person)) (PreH18 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH19 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH20 : (NoConflict rows guilty day person )) (PreH21 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH22 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH23 : (0 <= said_true)) (PreH24 : (said_true <= 1)) (PreH25 : (0 <= said_false)) (PreH26 : (said_false <= 1)) (PreH27 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  (1 = (Z.b2z ((Said (((@sublist (@list Z)) (0) ((i + 1 )) (rows))) (guilty) (day) (person) (0)))))
.

Definition p1039_is_possible_entail_wit_3_5_split_goal_2 :=
forall (rows: (@list (@list Z))) (statement_count: Z) (person_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (2) ((Znth i rows inhabitant)) (0)) = guilty)) (PreH2 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) = 1)) (PreH3 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) <> 2)) (PreH4 : (((@Znth Z) (0) ((Znth i rows inhabitant)) (0)) = person)) (PreH5 : (i < statement_count)) (PreH6 : (0 <= statement_count)) (PreH7 : (statement_count <= 100)) (PreH8 : (1 <= person_count)) (PreH9 : (person_count <= 20)) (PreH10 : (0 <= person)) (PreH11 : (person < person_count)) (PreH12 : (0 <= i)) (PreH13 : (i <= statement_count)) (PreH14 : (0 <= forced_liars)) (PreH15 : (forced_liars <= person)) (PreH16 : (0 <= forced_truthful)) (PreH17 : (forced_truthful <= person)) (PreH18 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH19 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH20 : (NoConflict rows guilty day person )) (PreH21 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH22 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH23 : (0 <= said_true)) (PreH24 : (said_true <= 1)) (PreH25 : (0 <= said_false)) (PreH26 : (said_false <= 1)) (PreH27 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) ((i + 1 )) (rows))) (guilty) (day) (person) (1)))))
.

Definition p1039_is_possible_entail_wit_3_6 :=
(
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (2) ((Znth i rows inhabitant)) (0)) <> guilty)) (PreH2 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) <> 1)) (PreH3 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) <> 2)) (PreH4 : (((@Znth Z) (0) ((Znth i rows inhabitant)) (0)) = person)) (PreH5 : (i < statement_count)) (PreH6 : (0 <= statement_count)) (PreH7 : (statement_count <= 100)) (PreH8 : (1 <= person_count)) (PreH9 : (person_count <= 20)) (PreH10 : (0 <= person)) (PreH11 : (person < person_count)) (PreH12 : (0 <= i)) (PreH13 : (i <= statement_count)) (PreH14 : (0 <= forced_liars)) (PreH15 : (forced_liars <= person)) (PreH16 : (0 <= forced_truthful)) (PreH17 : (forced_truthful <= person)) (PreH18 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH19 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH20 : (NoConflict rows guilty day person )) (PreH21 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH22 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH23 : (0 <= said_true)) (PreH24 : (said_true <= 1)) (PreH25 : (0 <= said_false)) (PreH26 : (said_false <= 1)) (PreH27 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  (IntArray2.full statements statement_count 3 rows )
|--
  “ (0 <= statement_count) ”
  &&  “ (statement_count <= 100) ”
  &&  “ (1 <= person_count) ”
  &&  “ (person_count <= 20) ”
  &&  “ (0 <= person) ”
  &&  “ (person < person_count) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= statement_count) ”
  &&  “ (0 <= forced_liars) ”
  &&  “ (forced_liars <= person) ”
  &&  “ (0 <= forced_truthful) ”
  &&  “ (forced_truthful <= person) ”
  &&  “ ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars) ”
  &&  “ ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful) ”
  &&  “ (NoConflict rows guilty day person ) ”
  &&  “ (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) ((i + 1 )) (rows))) (guilty) (day) (person) (1))))) ”
  &&  “ (1 = (Z.b2z ((Said (((@sublist (@list Z)) (0) ((i + 1 )) (rows))) (guilty) (day) (person) (0))))) ”
  &&  “ (0 <= said_true) ”
  &&  “ (said_true <= 1) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 <= 1) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count))) ”
  &&  (IntArray2.full statements statement_count 3 rows )
) \/
(
forall (rows: (@list (@list Z))) (statement_count: Z) (person_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (2) ((Znth i rows inhabitant)) (0)) <> guilty)) (PreH2 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) <> 1)) (PreH3 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) <> 2)) (PreH4 : (((@Znth Z) (0) ((Znth i rows inhabitant)) (0)) = person)) (PreH5 : (i < statement_count)) (PreH6 : (0 <= statement_count)) (PreH7 : (statement_count <= 100)) (PreH8 : (1 <= person_count)) (PreH9 : (person_count <= 20)) (PreH10 : (0 <= person)) (PreH11 : (person < person_count)) (PreH12 : (0 <= i)) (PreH13 : (i <= statement_count)) (PreH14 : (0 <= forced_liars)) (PreH15 : (forced_liars <= person)) (PreH16 : (0 <= forced_truthful)) (PreH17 : (forced_truthful <= person)) (PreH18 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH19 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH20 : (NoConflict rows guilty day person )) (PreH21 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH22 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH23 : (0 <= said_true)) (PreH24 : (said_true <= 1)) (PreH25 : (0 <= said_false)) (PreH26 : (said_false <= 1)) (PreH27 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  TT && emp 
|--
  “ (1 = (Z.b2z ((Said (((@sublist (@list Z)) (0) ((i + 1 )) (rows))) (guilty) (day) (person) (0))))) ”
  &&  “ (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) ((i + 1 )) (rows))) (guilty) (day) (person) (1))))) ”
  &&  emp
).

Definition p1039_is_possible_entail_wit_3_6_split_goal_1 :=
forall (rows: (@list (@list Z))) (statement_count: Z) (person_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (2) ((Znth i rows inhabitant)) (0)) <> guilty)) (PreH2 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) <> 1)) (PreH3 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) <> 2)) (PreH4 : (((@Znth Z) (0) ((Znth i rows inhabitant)) (0)) = person)) (PreH5 : (i < statement_count)) (PreH6 : (0 <= statement_count)) (PreH7 : (statement_count <= 100)) (PreH8 : (1 <= person_count)) (PreH9 : (person_count <= 20)) (PreH10 : (0 <= person)) (PreH11 : (person < person_count)) (PreH12 : (0 <= i)) (PreH13 : (i <= statement_count)) (PreH14 : (0 <= forced_liars)) (PreH15 : (forced_liars <= person)) (PreH16 : (0 <= forced_truthful)) (PreH17 : (forced_truthful <= person)) (PreH18 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH19 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH20 : (NoConflict rows guilty day person )) (PreH21 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH22 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH23 : (0 <= said_true)) (PreH24 : (said_true <= 1)) (PreH25 : (0 <= said_false)) (PreH26 : (said_false <= 1)) (PreH27 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  (1 = (Z.b2z ((Said (((@sublist (@list Z)) (0) ((i + 1 )) (rows))) (guilty) (day) (person) (0)))))
.

Definition p1039_is_possible_entail_wit_3_6_split_goal_2 :=
forall (rows: (@list (@list Z))) (statement_count: Z) (person_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (2) ((Znth i rows inhabitant)) (0)) <> guilty)) (PreH2 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) <> 1)) (PreH3 : (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) <> 2)) (PreH4 : (((@Znth Z) (0) ((Znth i rows inhabitant)) (0)) = person)) (PreH5 : (i < statement_count)) (PreH6 : (0 <= statement_count)) (PreH7 : (statement_count <= 100)) (PreH8 : (1 <= person_count)) (PreH9 : (person_count <= 20)) (PreH10 : (0 <= person)) (PreH11 : (person < person_count)) (PreH12 : (0 <= i)) (PreH13 : (i <= statement_count)) (PreH14 : (0 <= forced_liars)) (PreH15 : (forced_liars <= person)) (PreH16 : (0 <= forced_truthful)) (PreH17 : (forced_truthful <= person)) (PreH18 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH19 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH20 : (NoConflict rows guilty day person )) (PreH21 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH22 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH23 : (0 <= said_true)) (PreH24 : (said_true <= 1)) (PreH25 : (0 <= said_false)) (PreH26 : (said_false <= 1)) (PreH27 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) ((i + 1 )) (rows))) (guilty) (day) (person) (1)))))
.

Definition p1039_is_possible_entail_wit_3_7 :=
(
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (0) ((Znth i rows inhabitant)) (0)) <> person)) (PreH2 : (i < statement_count)) (PreH3 : (0 <= statement_count)) (PreH4 : (statement_count <= 100)) (PreH5 : (1 <= person_count)) (PreH6 : (person_count <= 20)) (PreH7 : (0 <= person)) (PreH8 : (person < person_count)) (PreH9 : (0 <= i)) (PreH10 : (i <= statement_count)) (PreH11 : (0 <= forced_liars)) (PreH12 : (forced_liars <= person)) (PreH13 : (0 <= forced_truthful)) (PreH14 : (forced_truthful <= person)) (PreH15 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH16 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH17 : (NoConflict rows guilty day person )) (PreH18 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH19 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH20 : (0 <= said_true)) (PreH21 : (said_true <= 1)) (PreH22 : (0 <= said_false)) (PreH23 : (said_false <= 1)) (PreH24 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  (IntArray2.full statements statement_count 3 rows )
|--
  “ (0 <= statement_count) ”
  &&  “ (statement_count <= 100) ”
  &&  “ (1 <= person_count) ”
  &&  “ (person_count <= 20) ”
  &&  “ (0 <= person) ”
  &&  “ (person < person_count) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= statement_count) ”
  &&  “ (0 <= forced_liars) ”
  &&  “ (forced_liars <= person) ”
  &&  “ (0 <= forced_truthful) ”
  &&  “ (forced_truthful <= person) ”
  &&  “ ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars) ”
  &&  “ ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful) ”
  &&  “ (NoConflict rows guilty day person ) ”
  &&  “ (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) ((i + 1 )) (rows))) (guilty) (day) (person) (1))))) ”
  &&  “ (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) ((i + 1 )) (rows))) (guilty) (day) (person) (0))))) ”
  &&  “ (0 <= said_true) ”
  &&  “ (said_true <= 1) ”
  &&  “ (0 <= said_false) ”
  &&  “ (said_false <= 1) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count))) ”
  &&  (IntArray2.full statements statement_count 3 rows )
) \/
(
forall (rows: (@list (@list Z))) (statement_count: Z) (person_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (0) ((Znth i rows inhabitant)) (0)) <> person)) (PreH2 : (i < statement_count)) (PreH3 : (0 <= statement_count)) (PreH4 : (statement_count <= 100)) (PreH5 : (1 <= person_count)) (PreH6 : (person_count <= 20)) (PreH7 : (0 <= person)) (PreH8 : (person < person_count)) (PreH9 : (0 <= i)) (PreH10 : (i <= statement_count)) (PreH11 : (0 <= forced_liars)) (PreH12 : (forced_liars <= person)) (PreH13 : (0 <= forced_truthful)) (PreH14 : (forced_truthful <= person)) (PreH15 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH16 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH17 : (NoConflict rows guilty day person )) (PreH18 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH19 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH20 : (0 <= said_true)) (PreH21 : (said_true <= 1)) (PreH22 : (0 <= said_false)) (PreH23 : (said_false <= 1)) (PreH24 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  TT && emp 
|--
  “ (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) ((i + 1 )) (rows))) (guilty) (day) (person) (0))))) ”
  &&  “ (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) ((i + 1 )) (rows))) (guilty) (day) (person) (1))))) ”
  &&  emp
).

Definition p1039_is_possible_entail_wit_3_7_split_goal_1 :=
forall (rows: (@list (@list Z))) (statement_count: Z) (person_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (0) ((Znth i rows inhabitant)) (0)) <> person)) (PreH2 : (i < statement_count)) (PreH3 : (0 <= statement_count)) (PreH4 : (statement_count <= 100)) (PreH5 : (1 <= person_count)) (PreH6 : (person_count <= 20)) (PreH7 : (0 <= person)) (PreH8 : (person < person_count)) (PreH9 : (0 <= i)) (PreH10 : (i <= statement_count)) (PreH11 : (0 <= forced_liars)) (PreH12 : (forced_liars <= person)) (PreH13 : (0 <= forced_truthful)) (PreH14 : (forced_truthful <= person)) (PreH15 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH16 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH17 : (NoConflict rows guilty day person )) (PreH18 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH19 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH20 : (0 <= said_true)) (PreH21 : (said_true <= 1)) (PreH22 : (0 <= said_false)) (PreH23 : (said_false <= 1)) (PreH24 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) ((i + 1 )) (rows))) (guilty) (day) (person) (0)))))
.

Definition p1039_is_possible_entail_wit_3_7_split_goal_2 :=
forall (rows: (@list (@list Z))) (statement_count: Z) (person_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (0) ((Znth i rows inhabitant)) (0)) <> person)) (PreH2 : (i < statement_count)) (PreH3 : (0 <= statement_count)) (PreH4 : (statement_count <= 100)) (PreH5 : (1 <= person_count)) (PreH6 : (person_count <= 20)) (PreH7 : (0 <= person)) (PreH8 : (person < person_count)) (PreH9 : (0 <= i)) (PreH10 : (i <= statement_count)) (PreH11 : (0 <= forced_liars)) (PreH12 : (forced_liars <= person)) (PreH13 : (0 <= forced_truthful)) (PreH14 : (forced_truthful <= person)) (PreH15 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH16 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH17 : (NoConflict rows guilty day person )) (PreH18 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH19 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH20 : (0 <= said_true)) (PreH21 : (said_true <= 1)) (PreH22 : (0 <= said_false)) (PreH23 : (said_false <= 1)) (PreH24 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) ((i + 1 )) (rows))) (guilty) (day) (person) (1)))))
.

Definition p1039_is_possible_entail_wit_4_1 :=
(
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (said_true = 0)) (PreH2 : (i >= statement_count)) (PreH3 : (0 <= statement_count)) (PreH4 : (statement_count <= 100)) (PreH5 : (1 <= person_count)) (PreH6 : (person_count <= 20)) (PreH7 : (0 <= person)) (PreH8 : (person < person_count)) (PreH9 : (0 <= i)) (PreH10 : (i <= statement_count)) (PreH11 : (0 <= forced_liars)) (PreH12 : (forced_liars <= person)) (PreH13 : (0 <= forced_truthful)) (PreH14 : (forced_truthful <= person)) (PreH15 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH16 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH17 : (NoConflict rows guilty day person )) (PreH18 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH19 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH20 : (0 <= said_true)) (PreH21 : (said_true <= 1)) (PreH22 : (0 <= said_false)) (PreH23 : (said_false <= 1)) (PreH24 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  (IntArray2.full statements statement_count 3 rows )
|--
  “ (0 <= statement_count) ”
  &&  “ (statement_count <= 100) ”
  &&  “ (1 <= person_count) ”
  &&  “ (person_count <= 20) ”
  &&  “ (0 <= (person + 1 )) ”
  &&  “ ((person + 1 ) <= person_count) ”
  &&  “ (0 <= (forced_liars + said_false )) ”
  &&  “ ((forced_liars + said_false ) <= (person + 1 )) ”
  &&  “ (0 <= (forced_truthful + said_true )) ”
  &&  “ ((forced_truthful + said_true ) <= (person + 1 )) ”
  &&  “ ((ForcedCount (rows) (guilty) (day) ((person + 1 )) (0)) = (forced_liars + said_false )) ”
  &&  “ ((ForcedCount (rows) (guilty) (day) ((person + 1 )) (1)) = (forced_truthful + said_true )) ”
  &&  “ (NoConflict rows guilty day (person + 1 ) ) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < statement_count)) -> ((0 <= (Znth 0 (Znth i_2 rows inhabitant) 0)) /\ ((Znth 0 (Znth i_2 rows inhabitant) 0) < person_count))) ”
  &&  (IntArray2.full statements statement_count 3 rows )
) \/
(
forall (rows: (@list (@list Z))) (statement_count: Z) (person_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (said_true = 0)) (PreH2 : (i >= statement_count)) (PreH3 : (0 <= statement_count)) (PreH4 : (statement_count <= 100)) (PreH5 : (1 <= person_count)) (PreH6 : (person_count <= 20)) (PreH7 : (0 <= person)) (PreH8 : (person < person_count)) (PreH9 : (0 <= i)) (PreH10 : (i <= statement_count)) (PreH11 : (0 <= forced_liars)) (PreH12 : (forced_liars <= person)) (PreH13 : (0 <= forced_truthful)) (PreH14 : (forced_truthful <= person)) (PreH15 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH16 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH17 : (NoConflict rows guilty day person )) (PreH18 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH19 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH20 : (0 <= said_true)) (PreH21 : (said_true <= 1)) (PreH22 : (0 <= said_false)) (PreH23 : (said_false <= 1)) (PreH24 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  TT && emp 
|--
  “ (NoConflict rows guilty day (person + 1 ) ) ”
  &&  “ ((ForcedCount (rows) (guilty) (day) ((person + 1 )) (1)) = (forced_truthful + 0 )) ”
  &&  “ ((ForcedCount (rows) (guilty) (day) ((person + 1 )) (0)) = (forced_liars + said_false )) ”
  &&  emp
).

Definition p1039_is_possible_entail_wit_4_1_split_goal_1 :=
forall (rows: (@list (@list Z))) (statement_count: Z) (person_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (said_true = 0)) (PreH2 : (i >= statement_count)) (PreH3 : (0 <= statement_count)) (PreH4 : (statement_count <= 100)) (PreH5 : (1 <= person_count)) (PreH6 : (person_count <= 20)) (PreH7 : (0 <= person)) (PreH8 : (person < person_count)) (PreH9 : (0 <= i)) (PreH10 : (i <= statement_count)) (PreH11 : (0 <= forced_liars)) (PreH12 : (forced_liars <= person)) (PreH13 : (0 <= forced_truthful)) (PreH14 : (forced_truthful <= person)) (PreH15 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH16 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH17 : (NoConflict rows guilty day person )) (PreH18 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH19 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH20 : (0 <= said_true)) (PreH21 : (said_true <= 1)) (PreH22 : (0 <= said_false)) (PreH23 : (said_false <= 1)) (PreH24 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  (NoConflict rows guilty day (person + 1 ) )
.

Definition p1039_is_possible_entail_wit_4_1_split_goal_2 :=
forall (rows: (@list (@list Z))) (statement_count: Z) (person_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (said_true = 0)) (PreH2 : (i >= statement_count)) (PreH3 : (0 <= statement_count)) (PreH4 : (statement_count <= 100)) (PreH5 : (1 <= person_count)) (PreH6 : (person_count <= 20)) (PreH7 : (0 <= person)) (PreH8 : (person < person_count)) (PreH9 : (0 <= i)) (PreH10 : (i <= statement_count)) (PreH11 : (0 <= forced_liars)) (PreH12 : (forced_liars <= person)) (PreH13 : (0 <= forced_truthful)) (PreH14 : (forced_truthful <= person)) (PreH15 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH16 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH17 : (NoConflict rows guilty day person )) (PreH18 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH19 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH20 : (0 <= said_true)) (PreH21 : (said_true <= 1)) (PreH22 : (0 <= said_false)) (PreH23 : (said_false <= 1)) (PreH24 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  ((ForcedCount (rows) (guilty) (day) ((person + 1 )) (1)) = (forced_truthful + 0 ))
.

Definition p1039_is_possible_entail_wit_4_1_split_goal_3 :=
forall (rows: (@list (@list Z))) (statement_count: Z) (person_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (said_true = 0)) (PreH2 : (i >= statement_count)) (PreH3 : (0 <= statement_count)) (PreH4 : (statement_count <= 100)) (PreH5 : (1 <= person_count)) (PreH6 : (person_count <= 20)) (PreH7 : (0 <= person)) (PreH8 : (person < person_count)) (PreH9 : (0 <= i)) (PreH10 : (i <= statement_count)) (PreH11 : (0 <= forced_liars)) (PreH12 : (forced_liars <= person)) (PreH13 : (0 <= forced_truthful)) (PreH14 : (forced_truthful <= person)) (PreH15 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH16 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH17 : (NoConflict rows guilty day person )) (PreH18 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH19 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH20 : (0 <= said_true)) (PreH21 : (said_true <= 1)) (PreH22 : (0 <= said_false)) (PreH23 : (said_false <= 1)) (PreH24 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  ((ForcedCount (rows) (guilty) (day) ((person + 1 )) (0)) = (forced_liars + said_false ))
.

Definition p1039_is_possible_entail_wit_4_2 :=
(
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (said_false = 0)) (PreH2 : (said_true <> 0)) (PreH3 : (i >= statement_count)) (PreH4 : (0 <= statement_count)) (PreH5 : (statement_count <= 100)) (PreH6 : (1 <= person_count)) (PreH7 : (person_count <= 20)) (PreH8 : (0 <= person)) (PreH9 : (person < person_count)) (PreH10 : (0 <= i)) (PreH11 : (i <= statement_count)) (PreH12 : (0 <= forced_liars)) (PreH13 : (forced_liars <= person)) (PreH14 : (0 <= forced_truthful)) (PreH15 : (forced_truthful <= person)) (PreH16 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH17 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH18 : (NoConflict rows guilty day person )) (PreH19 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH20 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH21 : (0 <= said_true)) (PreH22 : (said_true <= 1)) (PreH23 : (0 <= said_false)) (PreH24 : (said_false <= 1)) (PreH25 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  (IntArray2.full statements statement_count 3 rows )
|--
  “ (0 <= statement_count) ”
  &&  “ (statement_count <= 100) ”
  &&  “ (1 <= person_count) ”
  &&  “ (person_count <= 20) ”
  &&  “ (0 <= (person + 1 )) ”
  &&  “ ((person + 1 ) <= person_count) ”
  &&  “ (0 <= (forced_liars + said_false )) ”
  &&  “ ((forced_liars + said_false ) <= (person + 1 )) ”
  &&  “ (0 <= (forced_truthful + said_true )) ”
  &&  “ ((forced_truthful + said_true ) <= (person + 1 )) ”
  &&  “ ((ForcedCount (rows) (guilty) (day) ((person + 1 )) (0)) = (forced_liars + said_false )) ”
  &&  “ ((ForcedCount (rows) (guilty) (day) ((person + 1 )) (1)) = (forced_truthful + said_true )) ”
  &&  “ (NoConflict rows guilty day (person + 1 ) ) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < statement_count)) -> ((0 <= (Znth 0 (Znth i_2 rows inhabitant) 0)) /\ ((Znth 0 (Znth i_2 rows inhabitant) 0) < person_count))) ”
  &&  (IntArray2.full statements statement_count 3 rows )
) \/
(
forall (rows: (@list (@list Z))) (statement_count: Z) (person_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (said_false = 0)) (PreH2 : (said_true <> 0)) (PreH3 : (i >= statement_count)) (PreH4 : (0 <= statement_count)) (PreH5 : (statement_count <= 100)) (PreH6 : (1 <= person_count)) (PreH7 : (person_count <= 20)) (PreH8 : (0 <= person)) (PreH9 : (person < person_count)) (PreH10 : (0 <= i)) (PreH11 : (i <= statement_count)) (PreH12 : (0 <= forced_liars)) (PreH13 : (forced_liars <= person)) (PreH14 : (0 <= forced_truthful)) (PreH15 : (forced_truthful <= person)) (PreH16 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH17 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH18 : (NoConflict rows guilty day person )) (PreH19 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH20 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH21 : (0 <= said_true)) (PreH22 : (said_true <= 1)) (PreH23 : (0 <= said_false)) (PreH24 : (said_false <= 1)) (PreH25 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  TT && emp 
|--
  “ (NoConflict rows guilty day (person + 1 ) ) ”
  &&  “ ((ForcedCount (rows) (guilty) (day) ((person + 1 )) (1)) = (forced_truthful + said_true )) ”
  &&  “ ((ForcedCount (rows) (guilty) (day) ((person + 1 )) (0)) = (forced_liars + 0 )) ”
  &&  emp
).

Definition p1039_is_possible_entail_wit_4_2_split_goal_1 :=
forall (rows: (@list (@list Z))) (statement_count: Z) (person_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (said_false = 0)) (PreH2 : (said_true <> 0)) (PreH3 : (i >= statement_count)) (PreH4 : (0 <= statement_count)) (PreH5 : (statement_count <= 100)) (PreH6 : (1 <= person_count)) (PreH7 : (person_count <= 20)) (PreH8 : (0 <= person)) (PreH9 : (person < person_count)) (PreH10 : (0 <= i)) (PreH11 : (i <= statement_count)) (PreH12 : (0 <= forced_liars)) (PreH13 : (forced_liars <= person)) (PreH14 : (0 <= forced_truthful)) (PreH15 : (forced_truthful <= person)) (PreH16 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH17 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH18 : (NoConflict rows guilty day person )) (PreH19 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH20 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH21 : (0 <= said_true)) (PreH22 : (said_true <= 1)) (PreH23 : (0 <= said_false)) (PreH24 : (said_false <= 1)) (PreH25 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  (NoConflict rows guilty day (person + 1 ) )
.

Definition p1039_is_possible_entail_wit_4_2_split_goal_2 :=
forall (rows: (@list (@list Z))) (statement_count: Z) (person_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (said_false = 0)) (PreH2 : (said_true <> 0)) (PreH3 : (i >= statement_count)) (PreH4 : (0 <= statement_count)) (PreH5 : (statement_count <= 100)) (PreH6 : (1 <= person_count)) (PreH7 : (person_count <= 20)) (PreH8 : (0 <= person)) (PreH9 : (person < person_count)) (PreH10 : (0 <= i)) (PreH11 : (i <= statement_count)) (PreH12 : (0 <= forced_liars)) (PreH13 : (forced_liars <= person)) (PreH14 : (0 <= forced_truthful)) (PreH15 : (forced_truthful <= person)) (PreH16 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH17 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH18 : (NoConflict rows guilty day person )) (PreH19 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH20 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH21 : (0 <= said_true)) (PreH22 : (said_true <= 1)) (PreH23 : (0 <= said_false)) (PreH24 : (said_false <= 1)) (PreH25 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  ((ForcedCount (rows) (guilty) (day) ((person + 1 )) (1)) = (forced_truthful + said_true ))
.

Definition p1039_is_possible_entail_wit_4_2_split_goal_3 :=
forall (rows: (@list (@list Z))) (statement_count: Z) (person_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (said_false = 0)) (PreH2 : (said_true <> 0)) (PreH3 : (i >= statement_count)) (PreH4 : (0 <= statement_count)) (PreH5 : (statement_count <= 100)) (PreH6 : (1 <= person_count)) (PreH7 : (person_count <= 20)) (PreH8 : (0 <= person)) (PreH9 : (person < person_count)) (PreH10 : (0 <= i)) (PreH11 : (i <= statement_count)) (PreH12 : (0 <= forced_liars)) (PreH13 : (forced_liars <= person)) (PreH14 : (0 <= forced_truthful)) (PreH15 : (forced_truthful <= person)) (PreH16 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH17 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH18 : (NoConflict rows guilty day person )) (PreH19 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH20 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH21 : (0 <= said_true)) (PreH22 : (said_true <= 1)) (PreH23 : (0 <= said_false)) (PreH24 : (said_false <= 1)) (PreH25 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  ((ForcedCount (rows) (guilty) (day) ((person + 1 )) (0)) = (forced_liars + 0 ))
.

Definition p1039_is_possible_return_wit_1 :=
(
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (person: Z) (forced_liars: Z) (forced_truthful: Z)  `(Inhabited (@list Z)) (PreH1 : (forced_liars > liar_count)) (PreH2 : (person >= person_count)) (PreH3 : (0 <= statement_count)) (PreH4 : (statement_count <= 100)) (PreH5 : (1 <= person_count)) (PreH6 : (person_count <= 20)) (PreH7 : (0 <= person)) (PreH8 : (person <= person_count)) (PreH9 : (0 <= forced_liars)) (PreH10 : (forced_liars <= person)) (PreH11 : (0 <= forced_truthful)) (PreH12 : (forced_truthful <= person)) (PreH13 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH14 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH15 : (NoConflict rows guilty day person )) (PreH16 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)))),
  (IntArray2.full statements statement_count 3 rows )
|--
  “ (0 = 0) ”
  &&  “ ~((FeasibleWorld rows person_count liar_count guilty day )) ”
  &&  (IntArray2.full statements statement_count 3 rows )
) \/
(
forall (rows: (@list (@list Z))) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (person: Z) (forced_liars: Z) (forced_truthful: Z)  `(Inhabited (@list Z)) (PreH1 : (forced_liars > liar_count)) (PreH2 : (person >= person_count)) (PreH3 : (0 <= statement_count)) (PreH4 : (statement_count <= 100)) (PreH5 : (1 <= person_count)) (PreH6 : (person_count <= 20)) (PreH7 : (0 <= person)) (PreH8 : (person <= person_count)) (PreH9 : (0 <= forced_liars)) (PreH10 : (forced_liars <= person)) (PreH11 : (0 <= forced_truthful)) (PreH12 : (forced_truthful <= person)) (PreH13 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH14 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH15 : (NoConflict rows guilty day person )) (PreH16 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)))),
  TT && emp 
|--
  “ ~((FeasibleWorld rows person_count liar_count guilty day )) ”
  &&  emp
).

Definition p1039_is_possible_return_wit_1_split_goal_1 :=
forall (rows: (@list (@list Z))) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (person: Z) (forced_liars: Z) (forced_truthful: Z)  `(Inhabited (@list Z)) (PreH1 : (forced_liars > liar_count)) (PreH2 : (person >= person_count)) (PreH3 : (0 <= statement_count)) (PreH4 : (statement_count <= 100)) (PreH5 : (1 <= person_count)) (PreH6 : (person_count <= 20)) (PreH7 : (0 <= person)) (PreH8 : (person <= person_count)) (PreH9 : (0 <= forced_liars)) (PreH10 : (forced_liars <= person)) (PreH11 : (0 <= forced_truthful)) (PreH12 : (forced_truthful <= person)) (PreH13 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH14 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH15 : (NoConflict rows guilty day person )) (PreH16 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)))),
  ~((FeasibleWorld rows person_count liar_count guilty day ))
.

Definition p1039_is_possible_return_wit_2 :=
(
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (person: Z) (forced_liars: Z) (forced_truthful: Z)  `(Inhabited (@list Z)) (PreH1 : (liar_count <= (person_count - forced_truthful ))) (PreH2 : (forced_liars <= liar_count)) (PreH3 : (person >= person_count)) (PreH4 : (0 <= statement_count)) (PreH5 : (statement_count <= 100)) (PreH6 : (1 <= person_count)) (PreH7 : (person_count <= 20)) (PreH8 : (0 <= person)) (PreH9 : (person <= person_count)) (PreH10 : (0 <= forced_liars)) (PreH11 : (forced_liars <= person)) (PreH12 : (0 <= forced_truthful)) (PreH13 : (forced_truthful <= person)) (PreH14 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH15 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH16 : (NoConflict rows guilty day person )) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)))),
  (IntArray2.full statements statement_count 3 rows )
|--
  “ (1 = 1) ”
  &&  “ (FeasibleWorld rows person_count liar_count guilty day ) ”
  &&  (IntArray2.full statements statement_count 3 rows )
) \/
(
forall (rows: (@list (@list Z))) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (person: Z) (forced_liars: Z) (forced_truthful: Z)  `(Inhabited (@list Z)) (PreH1 : (liar_count <= (person_count - forced_truthful ))) (PreH2 : (forced_liars <= liar_count)) (PreH3 : (person >= person_count)) (PreH4 : (0 <= statement_count)) (PreH5 : (statement_count <= 100)) (PreH6 : (1 <= person_count)) (PreH7 : (person_count <= 20)) (PreH8 : (0 <= person)) (PreH9 : (person <= person_count)) (PreH10 : (0 <= forced_liars)) (PreH11 : (forced_liars <= person)) (PreH12 : (0 <= forced_truthful)) (PreH13 : (forced_truthful <= person)) (PreH14 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH15 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH16 : (NoConflict rows guilty day person )) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)))),
  TT && emp 
|--
  “ (FeasibleWorld rows person_count liar_count guilty day ) ”
  &&  emp
).

Definition p1039_is_possible_return_wit_2_split_goal_1 :=
forall (rows: (@list (@list Z))) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (person: Z) (forced_liars: Z) (forced_truthful: Z)  `(Inhabited (@list Z)) (PreH1 : (liar_count <= (person_count - forced_truthful ))) (PreH2 : (forced_liars <= liar_count)) (PreH3 : (person >= person_count)) (PreH4 : (0 <= statement_count)) (PreH5 : (statement_count <= 100)) (PreH6 : (1 <= person_count)) (PreH7 : (person_count <= 20)) (PreH8 : (0 <= person)) (PreH9 : (person <= person_count)) (PreH10 : (0 <= forced_liars)) (PreH11 : (forced_liars <= person)) (PreH12 : (0 <= forced_truthful)) (PreH13 : (forced_truthful <= person)) (PreH14 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH15 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH16 : (NoConflict rows guilty day person )) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)))),
  (FeasibleWorld rows person_count liar_count guilty day )
.

Definition p1039_is_possible_return_wit_3 :=
(
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (person: Z) (forced_liars: Z) (forced_truthful: Z)  `(Inhabited (@list Z)) (PreH1 : (liar_count > (person_count - forced_truthful ))) (PreH2 : (forced_liars <= liar_count)) (PreH3 : (person >= person_count)) (PreH4 : (0 <= statement_count)) (PreH5 : (statement_count <= 100)) (PreH6 : (1 <= person_count)) (PreH7 : (person_count <= 20)) (PreH8 : (0 <= person)) (PreH9 : (person <= person_count)) (PreH10 : (0 <= forced_liars)) (PreH11 : (forced_liars <= person)) (PreH12 : (0 <= forced_truthful)) (PreH13 : (forced_truthful <= person)) (PreH14 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH15 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH16 : (NoConflict rows guilty day person )) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)))),
  (IntArray2.full statements statement_count 3 rows )
|--
  “ (0 = 0) ”
  &&  “ ~((FeasibleWorld rows person_count liar_count guilty day )) ”
  &&  (IntArray2.full statements statement_count 3 rows )
) \/
(
forall (rows: (@list (@list Z))) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (person: Z) (forced_liars: Z) (forced_truthful: Z)  `(Inhabited (@list Z)) (PreH1 : (liar_count > (person_count - forced_truthful ))) (PreH2 : (forced_liars <= liar_count)) (PreH3 : (person >= person_count)) (PreH4 : (0 <= statement_count)) (PreH5 : (statement_count <= 100)) (PreH6 : (1 <= person_count)) (PreH7 : (person_count <= 20)) (PreH8 : (0 <= person)) (PreH9 : (person <= person_count)) (PreH10 : (0 <= forced_liars)) (PreH11 : (forced_liars <= person)) (PreH12 : (0 <= forced_truthful)) (PreH13 : (forced_truthful <= person)) (PreH14 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH15 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH16 : (NoConflict rows guilty day person )) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)))),
  TT && emp 
|--
  “ ~((FeasibleWorld rows person_count liar_count guilty day )) ”
  &&  emp
).

Definition p1039_is_possible_return_wit_3_split_goal_1 :=
forall (rows: (@list (@list Z))) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (person: Z) (forced_liars: Z) (forced_truthful: Z)  `(Inhabited (@list Z)) (PreH1 : (liar_count > (person_count - forced_truthful ))) (PreH2 : (forced_liars <= liar_count)) (PreH3 : (person >= person_count)) (PreH4 : (0 <= statement_count)) (PreH5 : (statement_count <= 100)) (PreH6 : (1 <= person_count)) (PreH7 : (person_count <= 20)) (PreH8 : (0 <= person)) (PreH9 : (person <= person_count)) (PreH10 : (0 <= forced_liars)) (PreH11 : (forced_liars <= person)) (PreH12 : (0 <= forced_truthful)) (PreH13 : (forced_truthful <= person)) (PreH14 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH15 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH16 : (NoConflict rows guilty day person )) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)))),
  ~((FeasibleWorld rows person_count liar_count guilty day ))
.

Definition p1039_is_possible_return_wit_4 :=
(
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (said_false <> 0)) (PreH2 : (said_true <> 0)) (PreH3 : (i >= statement_count)) (PreH4 : (0 <= statement_count)) (PreH5 : (statement_count <= 100)) (PreH6 : (1 <= person_count)) (PreH7 : (person_count <= 20)) (PreH8 : (0 <= person)) (PreH9 : (person < person_count)) (PreH10 : (0 <= i)) (PreH11 : (i <= statement_count)) (PreH12 : (0 <= forced_liars)) (PreH13 : (forced_liars <= person)) (PreH14 : (0 <= forced_truthful)) (PreH15 : (forced_truthful <= person)) (PreH16 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH17 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH18 : (NoConflict rows guilty day person )) (PreH19 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH20 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH21 : (0 <= said_true)) (PreH22 : (said_true <= 1)) (PreH23 : (0 <= said_false)) (PreH24 : (said_false <= 1)) (PreH25 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  (IntArray2.full statements statement_count 3 rows )
|--
  “ (0 = 0) ”
  &&  “ ~((FeasibleWorld rows person_count liar_count guilty day )) ”
  &&  (IntArray2.full statements statement_count 3 rows )
) \/
(
forall (rows: (@list (@list Z))) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (said_false <> 0)) (PreH2 : (said_true <> 0)) (PreH3 : (i >= statement_count)) (PreH4 : (0 <= statement_count)) (PreH5 : (statement_count <= 100)) (PreH6 : (1 <= person_count)) (PreH7 : (person_count <= 20)) (PreH8 : (0 <= person)) (PreH9 : (person < person_count)) (PreH10 : (0 <= i)) (PreH11 : (i <= statement_count)) (PreH12 : (0 <= forced_liars)) (PreH13 : (forced_liars <= person)) (PreH14 : (0 <= forced_truthful)) (PreH15 : (forced_truthful <= person)) (PreH16 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH17 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH18 : (NoConflict rows guilty day person )) (PreH19 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH20 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH21 : (0 <= said_true)) (PreH22 : (said_true <= 1)) (PreH23 : (0 <= said_false)) (PreH24 : (said_false <= 1)) (PreH25 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  TT && emp 
|--
  “ ~((FeasibleWorld rows person_count liar_count guilty day )) ”
  &&  emp
).

Definition p1039_is_possible_return_wit_4_split_goal_1 :=
forall (rows: (@list (@list Z))) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (said_false <> 0)) (PreH2 : (said_true <> 0)) (PreH3 : (i >= statement_count)) (PreH4 : (0 <= statement_count)) (PreH5 : (statement_count <= 100)) (PreH6 : (1 <= person_count)) (PreH7 : (person_count <= 20)) (PreH8 : (0 <= person)) (PreH9 : (person < person_count)) (PreH10 : (0 <= i)) (PreH11 : (i <= statement_count)) (PreH12 : (0 <= forced_liars)) (PreH13 : (forced_liars <= person)) (PreH14 : (0 <= forced_truthful)) (PreH15 : (forced_truthful <= person)) (PreH16 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH17 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH18 : (NoConflict rows guilty day person )) (PreH19 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH20 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH21 : (0 <= said_true)) (PreH22 : (said_true <= 1)) (PreH23 : (0 <= said_false)) (PreH24 : (said_false <= 1)) (PreH25 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  ~((FeasibleWorld rows person_count liar_count guilty day ))
.

Definition p1039_is_possible_partial_solve_wit_1 :=
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (i < statement_count)) (PreH2 : (0 <= statement_count)) (PreH3 : (statement_count <= 100)) (PreH4 : (1 <= person_count)) (PreH5 : (person_count <= 20)) (PreH6 : (0 <= person)) (PreH7 : (person < person_count)) (PreH8 : (0 <= i)) (PreH9 : (i <= statement_count)) (PreH10 : (0 <= forced_liars)) (PreH11 : (forced_liars <= person)) (PreH12 : (0 <= forced_truthful)) (PreH13 : (forced_truthful <= person)) (PreH14 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH15 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH16 : (NoConflict rows guilty day person )) (PreH17 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH18 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH19 : (0 <= said_true)) (PreH20 : (said_true <= 1)) (PreH21 : (0 <= said_false)) (PreH22 : (said_false <= 1)) (PreH23 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  (IntArray2.full statements statement_count 3 rows )
|--
  “ (i < statement_count) ”
  &&  “ (0 <= statement_count) ”
  &&  “ (statement_count <= 100) ”
  &&  “ (1 <= person_count) ”
  &&  “ (person_count <= 20) ”
  &&  “ (0 <= person) ”
  &&  “ (person < person_count) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= statement_count) ”
  &&  “ (0 <= forced_liars) ”
  &&  “ (forced_liars <= person) ”
  &&  “ (0 <= forced_truthful) ”
  &&  “ (forced_truthful <= person) ”
  &&  “ ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars) ”
  &&  “ ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful) ”
  &&  “ (NoConflict rows guilty day person ) ”
  &&  “ (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1))))) ”
  &&  “ (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0))))) ”
  &&  “ (0 <= said_true) ”
  &&  “ (said_true <= 1) ”
  &&  “ (0 <= said_false) ”
  &&  “ (said_false <= 1) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count))) ”
  &&  ((((statements + (i * (3 * sizeof(INT)))) + (0 * sizeof(INT)))) # Int  |-> ((@Znth Z) (0) ((Znth i rows inhabitant)) (0)))
  **  (IntArray.missing_i (statements + (i * (3 * sizeof(INT)))) 0 0 3 (Znth i rows inhabitant) )
  **  (IntArray2.missing_i statements i 0 statement_count 3 rows )
.

Definition p1039_is_possible_partial_solve_wit_2 :=
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (0) ((Znth i rows inhabitant)) (0)) = person)) (PreH2 : (i < statement_count)) (PreH3 : (0 <= statement_count)) (PreH4 : (statement_count <= 100)) (PreH5 : (1 <= person_count)) (PreH6 : (person_count <= 20)) (PreH7 : (0 <= person)) (PreH8 : (person < person_count)) (PreH9 : (0 <= i)) (PreH10 : (i <= statement_count)) (PreH11 : (0 <= forced_liars)) (PreH12 : (forced_liars <= person)) (PreH13 : (0 <= forced_truthful)) (PreH14 : (forced_truthful <= person)) (PreH15 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH16 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH17 : (NoConflict rows guilty day person )) (PreH18 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH19 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH20 : (0 <= said_true)) (PreH21 : (said_true <= 1)) (PreH22 : (0 <= said_false)) (PreH23 : (said_false <= 1)) (PreH24 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  (IntArray2.full statements statement_count 3 rows )
|--
  “ (((@Znth Z) (0) ((Znth i rows inhabitant)) (0)) = person) ”
  &&  “ (i < statement_count) ”
  &&  “ (0 <= statement_count) ”
  &&  “ (statement_count <= 100) ”
  &&  “ (1 <= person_count) ”
  &&  “ (person_count <= 20) ”
  &&  “ (0 <= person) ”
  &&  “ (person < person_count) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= statement_count) ”
  &&  “ (0 <= forced_liars) ”
  &&  “ (forced_liars <= person) ”
  &&  “ (0 <= forced_truthful) ”
  &&  “ (forced_truthful <= person) ”
  &&  “ ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars) ”
  &&  “ ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful) ”
  &&  “ (NoConflict rows guilty day person ) ”
  &&  “ (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1))))) ”
  &&  “ (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0))))) ”
  &&  “ (0 <= said_true) ”
  &&  “ (said_true <= 1) ”
  &&  “ (0 <= said_false) ”
  &&  “ (said_false <= 1) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count))) ”
  &&  ((((statements + (i * (3 * sizeof(INT)))) + (1 * sizeof(INT)))) # Int  |-> ((@Znth Z) (1) ((Znth i rows inhabitant)) (0)))
  **  (IntArray.missing_i (statements + (i * (3 * sizeof(INT)))) 1 0 3 (Znth i rows inhabitant) )
  **  (IntArray2.missing_i statements i 0 statement_count 3 rows )
.

Definition p1039_is_possible_partial_solve_wit_3 :=
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (guilty: Z) (day: Z) (person: Z) (i: Z) (forced_liars: Z) (forced_truthful: Z) (said_true: Z) (said_false: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (0) ((Znth i rows inhabitant)) (0)) = person)) (PreH2 : (i < statement_count)) (PreH3 : (0 <= statement_count)) (PreH4 : (statement_count <= 100)) (PreH5 : (1 <= person_count)) (PreH6 : (person_count <= 20)) (PreH7 : (0 <= person)) (PreH8 : (person < person_count)) (PreH9 : (0 <= i)) (PreH10 : (i <= statement_count)) (PreH11 : (0 <= forced_liars)) (PreH12 : (forced_liars <= person)) (PreH13 : (0 <= forced_truthful)) (PreH14 : (forced_truthful <= person)) (PreH15 : ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars)) (PreH16 : ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful)) (PreH17 : (NoConflict rows guilty day person )) (PreH18 : (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1)))))) (PreH19 : (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0)))))) (PreH20 : (0 <= said_true)) (PreH21 : (said_true <= 1)) (PreH22 : (0 <= said_false)) (PreH23 : (said_false <= 1)) (PreH24 : forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count)))),
  (IntArray2.full statements statement_count 3 rows )
|--
  “ (((@Znth Z) (0) ((Znth i rows inhabitant)) (0)) = person) ”
  &&  “ (i < statement_count) ”
  &&  “ (0 <= statement_count) ”
  &&  “ (statement_count <= 100) ”
  &&  “ (1 <= person_count) ”
  &&  “ (person_count <= 20) ”
  &&  “ (0 <= person) ”
  &&  “ (person < person_count) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= statement_count) ”
  &&  “ (0 <= forced_liars) ”
  &&  “ (forced_liars <= person) ”
  &&  “ (0 <= forced_truthful) ”
  &&  “ (forced_truthful <= person) ”
  &&  “ ((ForcedCount (rows) (guilty) (day) (person) (0)) = forced_liars) ”
  &&  “ ((ForcedCount (rows) (guilty) (day) (person) (1)) = forced_truthful) ”
  &&  “ (NoConflict rows guilty day person ) ”
  &&  “ (said_true = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (1))))) ”
  &&  “ (said_false = (Z.b2z ((Said (((@sublist (@list Z)) (0) (i) (rows))) (guilty) (day) (person) (0))))) ”
  &&  “ (0 <= said_true) ”
  &&  “ (said_true <= 1) ”
  &&  “ (0 <= said_false) ”
  &&  “ (said_false <= 1) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < statement_count)) -> ((0 <= (Znth 0 (Znth j rows inhabitant) 0)) /\ ((Znth 0 (Znth j rows inhabitant) 0) < person_count))) ”
  &&  ((((statements + (i * (3 * sizeof(INT)))) + (2 * sizeof(INT)))) # Int  |-> ((@Znth Z) (2) ((Znth i rows inhabitant)) (0)))
  **  (IntArray.missing_i (statements + (i * (3 * sizeof(INT)))) 2 0 3 (Znth i rows inhabitant) )
  **  (IntArray2.missing_i statements i 0 statement_count 3 rows )
.

(*----- Function P1039 -----*)

Definition P1039_safety_wit_1 :=
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= statement_count)) (PreH2 : (statement_count <= 100)) (PreH3 : (1 <= person_count)) (PreH4 : (person_count <= 20)) (PreH5 : (0 <= liar_count)) (PreH6 : (liar_count <= person_count)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((((((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)) /\ (0 <= (Znth 1 (Znth i rows inhabitant) 0))) /\ ((Znth 1 (Znth i rows inhabitant) 0) <= 2)) /\ (0 <= (Znth 2 (Znth i rows inhabitant) 0))) /\ ((((Znth 1 (Znth i rows inhabitant) 0) = 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < 7)) \/ (((Znth 1 (Znth i rows inhabitant) 0) <> 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < person_count)))))),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "statements" ) )) # Ptr  |-> statements)
  **  ((( &( "statement_count" ) )) # Int  |-> statement_count)
  **  ((( &( "person_count" ) )) # Int  |-> person_count)
  **  ((( &( "liar_count" ) )) # Int  |-> liar_count)
  **  (IntArray2.full statements statement_count 3 rows )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition P1039_safety_wit_2 :=
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= statement_count)) (PreH2 : (statement_count <= 100)) (PreH3 : (1 <= person_count)) (PreH4 : (person_count <= 20)) (PreH5 : (0 <= liar_count)) (PreH6 : (liar_count <= person_count)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((((((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)) /\ (0 <= (Znth 1 (Znth i rows inhabitant) 0))) /\ ((Znth 1 (Znth i rows inhabitant) 0) <= 2)) /\ (0 <= (Znth 2 (Znth i rows inhabitant) 0))) /\ ((((Znth 1 (Znth i rows inhabitant) 0) = 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < 7)) \/ (((Znth 1 (Znth i rows inhabitant) 0) <> 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < person_count)))))),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "statements" ) )) # Ptr  |-> statements)
  **  ((( &( "statement_count" ) )) # Int  |-> statement_count)
  **  ((( &( "person_count" ) )) # Int  |-> person_count)
  **  ((( &( "liar_count" ) )) # Int  |-> liar_count)
  **  (IntArray2.full statements statement_count 3 rows )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1039_safety_wit_3 :=
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= statement_count)) (PreH2 : (statement_count <= 100)) (PreH3 : (1 <= person_count)) (PreH4 : (person_count <= 20)) (PreH5 : (0 <= liar_count)) (PreH6 : (liar_count <= person_count)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((((((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)) /\ (0 <= (Znth 1 (Znth i rows inhabitant) 0))) /\ ((Znth 1 (Znth i rows inhabitant) 0) <= 2)) /\ (0 <= (Znth 2 (Znth i rows inhabitant) 0))) /\ ((((Znth 1 (Znth i rows inhabitant) 0) = 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < 7)) \/ (((Znth 1 (Znth i rows inhabitant) 0) <> 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < person_count)))))),
  ((( &( "guilty" ) )) # Int  |->_)
  **  ((( &( "result" ) )) # Int  |-> (-1))
  **  ((( &( "statements" ) )) # Ptr  |-> statements)
  **  ((( &( "statement_count" ) )) # Int  |-> statement_count)
  **  ((( &( "person_count" ) )) # Int  |-> person_count)
  **  ((( &( "liar_count" ) )) # Int  |-> liar_count)
  **  (IntArray2.full statements statement_count 3 rows )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition P1039_safety_wit_4 :=
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (result: Z)  `(Inhabited (@list Z)) (PreH1 : (guilty < person_count)) (PreH2 : (0 <= statement_count)) (PreH3 : (statement_count <= 100)) (PreH4 : (1 <= person_count)) (PreH5 : (person_count <= 20)) (PreH6 : (0 <= liar_count)) (PreH7 : (liar_count <= person_count)) (PreH8 : (0 <= guilty)) (PreH9 : (guilty <= person_count)) (PreH10 : (result <> (-2))) (PreH11 : (DetectiveResult rows person_count liar_count guilty result )) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((((((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)) /\ (0 <= (Znth 1 (Znth i rows inhabitant) 0))) /\ ((Znth 1 (Znth i rows inhabitant) 0) <= 2)) /\ (0 <= (Znth 2 (Znth i rows inhabitant) 0))) /\ ((((Znth 1 (Znth i rows inhabitant) 0) = 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < 7)) \/ (((Znth 1 (Znth i rows inhabitant) 0) <> 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < person_count)))))),
  ((( &( "day" ) )) # Int  |->_)
  **  ((( &( "statements" ) )) # Ptr  |-> statements)
  **  ((( &( "statement_count" ) )) # Int  |-> statement_count)
  **  ((( &( "person_count" ) )) # Int  |-> person_count)
  **  ((( &( "liar_count" ) )) # Int  |-> liar_count)
  **  ((( &( "guilty" ) )) # Int  |-> guilty)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  (IntArray2.full statements statement_count 3 rows )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition P1039_safety_wit_5 :=
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (result: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= statement_count)) (PreH2 : (statement_count <= 100)) (PreH3 : (1 <= person_count)) (PreH4 : (person_count <= 20)) (PreH5 : (0 <= liar_count)) (PreH6 : (liar_count <= person_count)) (PreH7 : (0 <= guilty)) (PreH8 : (guilty < person_count)) (PreH9 : (0 <= day)) (PreH10 : (day <= 7)) (PreH11 : (result <> (-2))) (PreH12 : (DetectiveResult rows person_count liar_count guilty result )) (PreH13 : (DaysExcluded rows person_count liar_count guilty day )) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((((((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)) /\ (0 <= (Znth 1 (Znth i rows inhabitant) 0))) /\ ((Znth 1 (Znth i rows inhabitant) 0) <= 2)) /\ (0 <= (Znth 2 (Znth i rows inhabitant) 0))) /\ ((((Znth 1 (Znth i rows inhabitant) 0) = 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < 7)) \/ (((Znth 1 (Znth i rows inhabitant) 0) <> 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < person_count)))))),
  ((( &( "statements" ) )) # Ptr  |-> statements)
  **  ((( &( "statement_count" ) )) # Int  |-> statement_count)
  **  ((( &( "person_count" ) )) # Int  |-> person_count)
  **  ((( &( "liar_count" ) )) # Int  |-> liar_count)
  **  ((( &( "guilty" ) )) # Int  |-> guilty)
  **  ((( &( "day" ) )) # Int  |-> day)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  (IntArray2.full statements statement_count 3 rows )
|--
  “ (7 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 7) ”
.

Definition P1039_safety_wit_6 :=
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (result: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = 0)) (PreH2 : (retval = 1)) (PreH3 : (FeasibleWorld rows person_count liar_count guilty day )) (PreH4 : (day < 7)) (PreH5 : (0 <= statement_count)) (PreH6 : (statement_count <= 100)) (PreH7 : (1 <= person_count)) (PreH8 : (person_count <= 20)) (PreH9 : (0 <= liar_count)) (PreH10 : (liar_count <= person_count)) (PreH11 : (0 <= guilty)) (PreH12 : (guilty < person_count)) (PreH13 : (0 <= day)) (PreH14 : (day <= 7)) (PreH15 : (result <> (-2))) (PreH16 : (DetectiveResult rows person_count liar_count guilty result )) (PreH17 : (DaysExcluded rows person_count liar_count guilty day )) (PreH18 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((((((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)) /\ (0 <= (Znth 1 (Znth i rows inhabitant) 0))) /\ ((Znth 1 (Znth i rows inhabitant) 0) <= 2)) /\ (0 <= (Znth 2 (Znth i rows inhabitant) 0))) /\ ((((Znth 1 (Znth i rows inhabitant) 0) = 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < 7)) \/ (((Znth 1 (Znth i rows inhabitant) 0) <> 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < person_count)))))),
  (IntArray2.full statements statement_count 3 rows )
  **  ((( &( "statements" ) )) # Ptr  |-> statements)
  **  ((( &( "statement_count" ) )) # Int  |-> statement_count)
  **  ((( &( "person_count" ) )) # Int  |-> person_count)
  **  ((( &( "liar_count" ) )) # Int  |-> liar_count)
  **  ((( &( "guilty" ) )) # Int  |-> guilty)
  **  ((( &( "day" ) )) # Int  |-> day)
  **  ((( &( "result" ) )) # Int  |-> result)
|--
  “ False ”
.

Definition P1039_safety_wit_7 :=
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (result: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval <> 0)) (PreH2 : (retval = 0)) (PreH3 : ~((FeasibleWorld rows person_count liar_count guilty day ))) (PreH4 : (day < 7)) (PreH5 : (0 <= statement_count)) (PreH6 : (statement_count <= 100)) (PreH7 : (1 <= person_count)) (PreH8 : (person_count <= 20)) (PreH9 : (0 <= liar_count)) (PreH10 : (liar_count <= person_count)) (PreH11 : (0 <= guilty)) (PreH12 : (guilty < person_count)) (PreH13 : (0 <= day)) (PreH14 : (day <= 7)) (PreH15 : (result <> (-2))) (PreH16 : (DetectiveResult rows person_count liar_count guilty result )) (PreH17 : (DaysExcluded rows person_count liar_count guilty day )) (PreH18 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((((((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)) /\ (0 <= (Znth 1 (Znth i rows inhabitant) 0))) /\ ((Znth 1 (Znth i rows inhabitant) 0) <= 2)) /\ (0 <= (Znth 2 (Znth i rows inhabitant) 0))) /\ ((((Znth 1 (Znth i rows inhabitant) 0) = 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < 7)) \/ (((Znth 1 (Znth i rows inhabitant) 0) <> 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < person_count)))))),
  (IntArray2.full statements statement_count 3 rows )
  **  ((( &( "statements" ) )) # Ptr  |-> statements)
  **  ((( &( "statement_count" ) )) # Int  |-> statement_count)
  **  ((( &( "person_count" ) )) # Int  |-> person_count)
  **  ((( &( "liar_count" ) )) # Int  |-> liar_count)
  **  ((( &( "guilty" ) )) # Int  |-> guilty)
  **  ((( &( "day" ) )) # Int  |-> day)
  **  ((( &( "result" ) )) # Int  |-> result)
|--
  “ False ”
.

Definition P1039_safety_wit_8 :=
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (result: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = 0)) (PreH2 : (retval = 0)) (PreH3 : ~((FeasibleWorld rows person_count liar_count guilty day ))) (PreH4 : (day < 7)) (PreH5 : (0 <= statement_count)) (PreH6 : (statement_count <= 100)) (PreH7 : (1 <= person_count)) (PreH8 : (person_count <= 20)) (PreH9 : (0 <= liar_count)) (PreH10 : (liar_count <= person_count)) (PreH11 : (0 <= guilty)) (PreH12 : (guilty < person_count)) (PreH13 : (0 <= day)) (PreH14 : (day <= 7)) (PreH15 : (result <> (-2))) (PreH16 : (DetectiveResult rows person_count liar_count guilty result )) (PreH17 : (DaysExcluded rows person_count liar_count guilty day )) (PreH18 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((((((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)) /\ (0 <= (Znth 1 (Znth i rows inhabitant) 0))) /\ ((Znth 1 (Znth i rows inhabitant) 0) <= 2)) /\ (0 <= (Znth 2 (Znth i rows inhabitant) 0))) /\ ((((Znth 1 (Znth i rows inhabitant) 0) = 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < 7)) \/ (((Znth 1 (Znth i rows inhabitant) 0) <> 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < person_count)))))),
  (IntArray2.full statements statement_count 3 rows )
  **  ((( &( "statements" ) )) # Ptr  |-> statements)
  **  ((( &( "statement_count" ) )) # Int  |-> statement_count)
  **  ((( &( "person_count" ) )) # Int  |-> person_count)
  **  ((( &( "liar_count" ) )) # Int  |-> liar_count)
  **  ((( &( "guilty" ) )) # Int  |-> guilty)
  **  ((( &( "day" ) )) # Int  |-> day)
  **  ((( &( "result" ) )) # Int  |-> result)
|--
  “ ((day + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (day + 1 )) ”
.

Definition P1039_safety_wit_9 :=
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (result: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = 0)) (PreH2 : (retval = 0)) (PreH3 : ~((FeasibleWorld rows person_count liar_count guilty day ))) (PreH4 : (day < 7)) (PreH5 : (0 <= statement_count)) (PreH6 : (statement_count <= 100)) (PreH7 : (1 <= person_count)) (PreH8 : (person_count <= 20)) (PreH9 : (0 <= liar_count)) (PreH10 : (liar_count <= person_count)) (PreH11 : (0 <= guilty)) (PreH12 : (guilty < person_count)) (PreH13 : (0 <= day)) (PreH14 : (day <= 7)) (PreH15 : (result <> (-2))) (PreH16 : (DetectiveResult rows person_count liar_count guilty result )) (PreH17 : (DaysExcluded rows person_count liar_count guilty day )) (PreH18 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((((((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)) /\ (0 <= (Znth 1 (Znth i rows inhabitant) 0))) /\ ((Znth 1 (Znth i rows inhabitant) 0) <= 2)) /\ (0 <= (Znth 2 (Znth i rows inhabitant) 0))) /\ ((((Znth 1 (Znth i rows inhabitant) 0) = 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < 7)) \/ (((Znth 1 (Znth i rows inhabitant) 0) <> 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < person_count)))))),
  (IntArray2.full statements statement_count 3 rows )
  **  ((( &( "statements" ) )) # Ptr  |-> statements)
  **  ((( &( "statement_count" ) )) # Int  |-> statement_count)
  **  ((( &( "person_count" ) )) # Int  |-> person_count)
  **  ((( &( "liar_count" ) )) # Int  |-> liar_count)
  **  ((( &( "guilty" ) )) # Int  |-> guilty)
  **  ((( &( "day" ) )) # Int  |-> day)
  **  ((( &( "result" ) )) # Int  |-> result)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1039_safety_wit_10 :=
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (result: Z)  `(Inhabited (@list Z)) (PreH1 : (day >= 7)) (PreH2 : (0 <= statement_count)) (PreH3 : (statement_count <= 100)) (PreH4 : (1 <= person_count)) (PreH5 : (person_count <= 20)) (PreH6 : (0 <= liar_count)) (PreH7 : (liar_count <= person_count)) (PreH8 : (0 <= guilty)) (PreH9 : (guilty < person_count)) (PreH10 : (0 <= day)) (PreH11 : (day <= 7)) (PreH12 : (result <> (-2))) (PreH13 : (DetectiveResult rows person_count liar_count guilty result )) (PreH14 : (DaysExcluded rows person_count liar_count guilty day )) (PreH15 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((((((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)) /\ (0 <= (Znth 1 (Znth i rows inhabitant) 0))) /\ ((Znth 1 (Znth i rows inhabitant) 0) <= 2)) /\ (0 <= (Znth 2 (Znth i rows inhabitant) 0))) /\ ((((Znth 1 (Znth i rows inhabitant) 0) = 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < 7)) \/ (((Znth 1 (Znth i rows inhabitant) 0) <> 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < person_count)))))),
  ((( &( "statements" ) )) # Ptr  |-> statements)
  **  ((( &( "statement_count" ) )) # Int  |-> statement_count)
  **  ((( &( "person_count" ) )) # Int  |-> person_count)
  **  ((( &( "liar_count" ) )) # Int  |-> liar_count)
  **  ((( &( "guilty" ) )) # Int  |-> guilty)
  **  ((( &( "day" ) )) # Int  |-> day)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  (IntArray2.full statements statement_count 3 rows )
|--
  “ (7 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 7) ”
.

Definition P1039_safety_wit_11 :=
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (result: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval <> 0)) (PreH2 : (retval = 1)) (PreH3 : (FeasibleWorld rows person_count liar_count guilty day )) (PreH4 : (day < 7)) (PreH5 : (0 <= statement_count)) (PreH6 : (statement_count <= 100)) (PreH7 : (1 <= person_count)) (PreH8 : (person_count <= 20)) (PreH9 : (0 <= liar_count)) (PreH10 : (liar_count <= person_count)) (PreH11 : (0 <= guilty)) (PreH12 : (guilty < person_count)) (PreH13 : (0 <= day)) (PreH14 : (day <= 7)) (PreH15 : (result <> (-2))) (PreH16 : (DetectiveResult rows person_count liar_count guilty result )) (PreH17 : (DaysExcluded rows person_count liar_count guilty day )) (PreH18 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((((((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)) /\ (0 <= (Znth 1 (Znth i rows inhabitant) 0))) /\ ((Znth 1 (Znth i rows inhabitant) 0) <= 2)) /\ (0 <= (Znth 2 (Znth i rows inhabitant) 0))) /\ ((((Znth 1 (Znth i rows inhabitant) 0) = 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < 7)) \/ (((Znth 1 (Znth i rows inhabitant) 0) <> 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < person_count)))))),
  (IntArray2.full statements statement_count 3 rows )
  **  ((( &( "statements" ) )) # Ptr  |-> statements)
  **  ((( &( "statement_count" ) )) # Int  |-> statement_count)
  **  ((( &( "person_count" ) )) # Int  |-> person_count)
  **  ((( &( "liar_count" ) )) # Int  |-> liar_count)
  **  ((( &( "guilty" ) )) # Int  |-> guilty)
  **  ((( &( "day" ) )) # Int  |-> day)
  **  ((( &( "result" ) )) # Int  |-> result)
|--
  “ (7 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 7) ”
.

Definition P1039_safety_wit_12 :=
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (result: Z)  `(Inhabited (@list Z)) (PreH1 : (day < 7)) (PreH2 : (day >= 7)) (PreH3 : (0 <= statement_count)) (PreH4 : (statement_count <= 100)) (PreH5 : (1 <= person_count)) (PreH6 : (person_count <= 20)) (PreH7 : (0 <= liar_count)) (PreH8 : (liar_count <= person_count)) (PreH9 : (0 <= guilty)) (PreH10 : (guilty < person_count)) (PreH11 : (0 <= day)) (PreH12 : (day <= 7)) (PreH13 : (result <> (-2))) (PreH14 : (DetectiveResult rows person_count liar_count guilty result )) (PreH15 : (DaysExcluded rows person_count liar_count guilty day )) (PreH16 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((((((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)) /\ (0 <= (Znth 1 (Znth i rows inhabitant) 0))) /\ ((Znth 1 (Znth i rows inhabitant) 0) <= 2)) /\ (0 <= (Znth 2 (Znth i rows inhabitant) 0))) /\ ((((Znth 1 (Znth i rows inhabitant) 0) = 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < 7)) \/ (((Znth 1 (Znth i rows inhabitant) 0) <> 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < person_count)))))),
  ((( &( "statements" ) )) # Ptr  |-> statements)
  **  ((( &( "statement_count" ) )) # Int  |-> statement_count)
  **  ((( &( "person_count" ) )) # Int  |-> person_count)
  **  ((( &( "liar_count" ) )) # Int  |-> liar_count)
  **  ((( &( "guilty" ) )) # Int  |-> guilty)
  **  ((( &( "day" ) )) # Int  |-> day)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  (IntArray2.full statements statement_count 3 rows )
|--
  “ False ”
.

Definition P1039_safety_wit_13 :=
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (result: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (day >= 7)) (PreH2 : (retval <> 0)) (PreH3 : (retval = 1)) (PreH4 : (FeasibleWorld rows person_count liar_count guilty day )) (PreH5 : (day < 7)) (PreH6 : (0 <= statement_count)) (PreH7 : (statement_count <= 100)) (PreH8 : (1 <= person_count)) (PreH9 : (person_count <= 20)) (PreH10 : (0 <= liar_count)) (PreH11 : (liar_count <= person_count)) (PreH12 : (0 <= guilty)) (PreH13 : (guilty < person_count)) (PreH14 : (0 <= day)) (PreH15 : (day <= 7)) (PreH16 : (result <> (-2))) (PreH17 : (DetectiveResult rows person_count liar_count guilty result )) (PreH18 : (DaysExcluded rows person_count liar_count guilty day )) (PreH19 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((((((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)) /\ (0 <= (Znth 1 (Znth i rows inhabitant) 0))) /\ ((Znth 1 (Znth i rows inhabitant) 0) <= 2)) /\ (0 <= (Znth 2 (Znth i rows inhabitant) 0))) /\ ((((Znth 1 (Znth i rows inhabitant) 0) = 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < 7)) \/ (((Znth 1 (Znth i rows inhabitant) 0) <> 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < person_count)))))),
  (IntArray2.full statements statement_count 3 rows )
  **  ((( &( "statements" ) )) # Ptr  |-> statements)
  **  ((( &( "statement_count" ) )) # Int  |-> statement_count)
  **  ((( &( "person_count" ) )) # Int  |-> person_count)
  **  ((( &( "liar_count" ) )) # Int  |-> liar_count)
  **  ((( &( "guilty" ) )) # Int  |-> guilty)
  **  ((( &( "day" ) )) # Int  |-> day)
  **  ((( &( "result" ) )) # Int  |-> result)
|--
  “ False ”
.

Definition P1039_safety_wit_14 :=
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (result: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (day < 7)) (PreH2 : (retval <> 0)) (PreH3 : (retval = 1)) (PreH4 : (FeasibleWorld rows person_count liar_count guilty day )) (PreH5 : (day < 7)) (PreH6 : (0 <= statement_count)) (PreH7 : (statement_count <= 100)) (PreH8 : (1 <= person_count)) (PreH9 : (person_count <= 20)) (PreH10 : (0 <= liar_count)) (PreH11 : (liar_count <= person_count)) (PreH12 : (0 <= guilty)) (PreH13 : (guilty < person_count)) (PreH14 : (0 <= day)) (PreH15 : (day <= 7)) (PreH16 : (result <> (-2))) (PreH17 : (DetectiveResult rows person_count liar_count guilty result )) (PreH18 : (DaysExcluded rows person_count liar_count guilty day )) (PreH19 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((((((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)) /\ (0 <= (Znth 1 (Znth i rows inhabitant) 0))) /\ ((Znth 1 (Znth i rows inhabitant) 0) <= 2)) /\ (0 <= (Znth 2 (Znth i rows inhabitant) 0))) /\ ((((Znth 1 (Znth i rows inhabitant) 0) = 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < 7)) \/ (((Znth 1 (Znth i rows inhabitant) 0) <> 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < person_count)))))),
  (IntArray2.full statements statement_count 3 rows )
  **  ((( &( "statements" ) )) # Ptr  |-> statements)
  **  ((( &( "statement_count" ) )) # Int  |-> statement_count)
  **  ((( &( "person_count" ) )) # Int  |-> person_count)
  **  ((( &( "liar_count" ) )) # Int  |-> liar_count)
  **  ((( &( "guilty" ) )) # Int  |-> guilty)
  **  ((( &( "day" ) )) # Int  |-> day)
  **  ((( &( "result" ) )) # Int  |-> result)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition P1039_safety_wit_15 :=
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (result: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (day < 7)) (PreH2 : (retval <> 0)) (PreH3 : (retval = 1)) (PreH4 : (FeasibleWorld rows person_count liar_count guilty day )) (PreH5 : (day < 7)) (PreH6 : (0 <= statement_count)) (PreH7 : (statement_count <= 100)) (PreH8 : (1 <= person_count)) (PreH9 : (person_count <= 20)) (PreH10 : (0 <= liar_count)) (PreH11 : (liar_count <= person_count)) (PreH12 : (0 <= guilty)) (PreH13 : (guilty < person_count)) (PreH14 : (0 <= day)) (PreH15 : (day <= 7)) (PreH16 : (result <> (-2))) (PreH17 : (DetectiveResult rows person_count liar_count guilty result )) (PreH18 : (DaysExcluded rows person_count liar_count guilty day )) (PreH19 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((((((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)) /\ (0 <= (Znth 1 (Znth i rows inhabitant) 0))) /\ ((Znth 1 (Znth i rows inhabitant) 0) <= 2)) /\ (0 <= (Znth 2 (Znth i rows inhabitant) 0))) /\ ((((Znth 1 (Znth i rows inhabitant) 0) = 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < 7)) \/ (((Znth 1 (Znth i rows inhabitant) 0) <> 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < person_count)))))),
  (IntArray2.full statements statement_count 3 rows )
  **  ((( &( "statements" ) )) # Ptr  |-> statements)
  **  ((( &( "statement_count" ) )) # Int  |-> statement_count)
  **  ((( &( "person_count" ) )) # Int  |-> person_count)
  **  ((( &( "liar_count" ) )) # Int  |-> liar_count)
  **  ((( &( "guilty" ) )) # Int  |-> guilty)
  **  ((( &( "day" ) )) # Int  |-> day)
  **  ((( &( "result" ) )) # Int  |-> result)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1039_safety_wit_16 :=
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (result: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (result <> (-1))) (PreH2 : (day < 7)) (PreH3 : (retval <> 0)) (PreH4 : (retval = 1)) (PreH5 : (FeasibleWorld rows person_count liar_count guilty day )) (PreH6 : (day < 7)) (PreH7 : (0 <= statement_count)) (PreH8 : (statement_count <= 100)) (PreH9 : (1 <= person_count)) (PreH10 : (person_count <= 20)) (PreH11 : (0 <= liar_count)) (PreH12 : (liar_count <= person_count)) (PreH13 : (0 <= guilty)) (PreH14 : (guilty < person_count)) (PreH15 : (0 <= day)) (PreH16 : (day <= 7)) (PreH17 : (result <> (-2))) (PreH18 : (DetectiveResult rows person_count liar_count guilty result )) (PreH19 : (DaysExcluded rows person_count liar_count guilty day )) (PreH20 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((((((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)) /\ (0 <= (Znth 1 (Znth i rows inhabitant) 0))) /\ ((Znth 1 (Znth i rows inhabitant) 0) <= 2)) /\ (0 <= (Znth 2 (Znth i rows inhabitant) 0))) /\ ((((Znth 1 (Znth i rows inhabitant) 0) = 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < 7)) \/ (((Znth 1 (Znth i rows inhabitant) 0) <> 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < person_count)))))),
  (IntArray2.full statements statement_count 3 rows )
  **  ((( &( "statements" ) )) # Ptr  |-> statements)
  **  ((( &( "statement_count" ) )) # Int  |-> statement_count)
  **  ((( &( "person_count" ) )) # Int  |-> person_count)
  **  ((( &( "liar_count" ) )) # Int  |-> liar_count)
  **  ((( &( "guilty" ) )) # Int  |-> guilty)
  **  ((( &( "day" ) )) # Int  |-> day)
  **  ((( &( "result" ) )) # Int  |-> result)
|--
  “ (2 <> (INT_MIN)) ”
.

Definition P1039_safety_wit_17 :=
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (result: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (result <> (-1))) (PreH2 : (day < 7)) (PreH3 : (retval <> 0)) (PreH4 : (retval = 1)) (PreH5 : (FeasibleWorld rows person_count liar_count guilty day )) (PreH6 : (day < 7)) (PreH7 : (0 <= statement_count)) (PreH8 : (statement_count <= 100)) (PreH9 : (1 <= person_count)) (PreH10 : (person_count <= 20)) (PreH11 : (0 <= liar_count)) (PreH12 : (liar_count <= person_count)) (PreH13 : (0 <= guilty)) (PreH14 : (guilty < person_count)) (PreH15 : (0 <= day)) (PreH16 : (day <= 7)) (PreH17 : (result <> (-2))) (PreH18 : (DetectiveResult rows person_count liar_count guilty result )) (PreH19 : (DaysExcluded rows person_count liar_count guilty day )) (PreH20 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((((((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)) /\ (0 <= (Znth 1 (Znth i rows inhabitant) 0))) /\ ((Znth 1 (Znth i rows inhabitant) 0) <= 2)) /\ (0 <= (Znth 2 (Znth i rows inhabitant) 0))) /\ ((((Znth 1 (Znth i rows inhabitant) 0) = 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < 7)) \/ (((Znth 1 (Znth i rows inhabitant) 0) <> 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < person_count)))))),
  (IntArray2.full statements statement_count 3 rows )
  **  ((( &( "statements" ) )) # Ptr  |-> statements)
  **  ((( &( "statement_count" ) )) # Int  |-> statement_count)
  **  ((( &( "person_count" ) )) # Int  |-> person_count)
  **  ((( &( "liar_count" ) )) # Int  |-> liar_count)
  **  ((( &( "guilty" ) )) # Int  |-> guilty)
  **  ((( &( "day" ) )) # Int  |-> day)
  **  ((( &( "result" ) )) # Int  |-> result)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition P1039_safety_wit_18 :=
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (result: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (result = (-1))) (PreH2 : (day < 7)) (PreH3 : (retval <> 0)) (PreH4 : (retval = 1)) (PreH5 : (FeasibleWorld rows person_count liar_count guilty day )) (PreH6 : (day < 7)) (PreH7 : (0 <= statement_count)) (PreH8 : (statement_count <= 100)) (PreH9 : (1 <= person_count)) (PreH10 : (person_count <= 20)) (PreH11 : (0 <= liar_count)) (PreH12 : (liar_count <= person_count)) (PreH13 : (0 <= guilty)) (PreH14 : (guilty < person_count)) (PreH15 : (0 <= day)) (PreH16 : (day <= 7)) (PreH17 : (result <> (-2))) (PreH18 : (DetectiveResult rows person_count liar_count guilty result )) (PreH19 : (DaysExcluded rows person_count liar_count guilty day )) (PreH20 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((((((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)) /\ (0 <= (Znth 1 (Znth i rows inhabitant) 0))) /\ ((Znth 1 (Znth i rows inhabitant) 0) <= 2)) /\ (0 <= (Znth 2 (Znth i rows inhabitant) 0))) /\ ((((Znth 1 (Znth i rows inhabitant) 0) = 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < 7)) \/ (((Znth 1 (Znth i rows inhabitant) 0) <> 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < person_count)))))),
  (IntArray2.full statements statement_count 3 rows )
  **  ((( &( "statements" ) )) # Ptr  |-> statements)
  **  ((( &( "statement_count" ) )) # Int  |-> statement_count)
  **  ((( &( "person_count" ) )) # Int  |-> person_count)
  **  ((( &( "liar_count" ) )) # Int  |-> liar_count)
  **  ((( &( "guilty" ) )) # Int  |-> guilty)
  **  ((( &( "result" ) )) # Int  |-> guilty)
|--
  “ ((guilty + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (guilty + 1 )) ”
.

Definition P1039_safety_wit_19 :=
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (result: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (result = (-1))) (PreH2 : (day < 7)) (PreH3 : (retval <> 0)) (PreH4 : (retval = 1)) (PreH5 : (FeasibleWorld rows person_count liar_count guilty day )) (PreH6 : (day < 7)) (PreH7 : (0 <= statement_count)) (PreH8 : (statement_count <= 100)) (PreH9 : (1 <= person_count)) (PreH10 : (person_count <= 20)) (PreH11 : (0 <= liar_count)) (PreH12 : (liar_count <= person_count)) (PreH13 : (0 <= guilty)) (PreH14 : (guilty < person_count)) (PreH15 : (0 <= day)) (PreH16 : (day <= 7)) (PreH17 : (result <> (-2))) (PreH18 : (DetectiveResult rows person_count liar_count guilty result )) (PreH19 : (DaysExcluded rows person_count liar_count guilty day )) (PreH20 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((((((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)) /\ (0 <= (Znth 1 (Znth i rows inhabitant) 0))) /\ ((Znth 1 (Znth i rows inhabitant) 0) <= 2)) /\ (0 <= (Znth 2 (Znth i rows inhabitant) 0))) /\ ((((Znth 1 (Znth i rows inhabitant) 0) = 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < 7)) \/ (((Znth 1 (Znth i rows inhabitant) 0) <> 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < person_count)))))),
  (IntArray2.full statements statement_count 3 rows )
  **  ((( &( "statements" ) )) # Ptr  |-> statements)
  **  ((( &( "statement_count" ) )) # Int  |-> statement_count)
  **  ((( &( "person_count" ) )) # Int  |-> person_count)
  **  ((( &( "liar_count" ) )) # Int  |-> liar_count)
  **  ((( &( "guilty" ) )) # Int  |-> guilty)
  **  ((( &( "result" ) )) # Int  |-> guilty)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1039_safety_wit_20 :=
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (result: Z)  `(Inhabited (@list Z)) (PreH1 : (day >= 7)) (PreH2 : (day >= 7)) (PreH3 : (0 <= statement_count)) (PreH4 : (statement_count <= 100)) (PreH5 : (1 <= person_count)) (PreH6 : (person_count <= 20)) (PreH7 : (0 <= liar_count)) (PreH8 : (liar_count <= person_count)) (PreH9 : (0 <= guilty)) (PreH10 : (guilty < person_count)) (PreH11 : (0 <= day)) (PreH12 : (day <= 7)) (PreH13 : (result <> (-2))) (PreH14 : (DetectiveResult rows person_count liar_count guilty result )) (PreH15 : (DaysExcluded rows person_count liar_count guilty day )) (PreH16 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((((((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)) /\ (0 <= (Znth 1 (Znth i rows inhabitant) 0))) /\ ((Znth 1 (Znth i rows inhabitant) 0) <= 2)) /\ (0 <= (Znth 2 (Znth i rows inhabitant) 0))) /\ ((((Znth 1 (Znth i rows inhabitant) 0) = 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < 7)) \/ (((Znth 1 (Znth i rows inhabitant) 0) <> 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < person_count)))))),
  ((( &( "statements" ) )) # Ptr  |-> statements)
  **  ((( &( "statement_count" ) )) # Int  |-> statement_count)
  **  ((( &( "person_count" ) )) # Int  |-> person_count)
  **  ((( &( "liar_count" ) )) # Int  |-> liar_count)
  **  ((( &( "guilty" ) )) # Int  |-> guilty)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  (IntArray2.full statements statement_count 3 rows )
|--
  “ ((guilty + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (guilty + 1 )) ”
.

Definition P1039_safety_wit_21 :=
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (result: Z)  `(Inhabited (@list Z)) (PreH1 : (day >= 7)) (PreH2 : (day >= 7)) (PreH3 : (0 <= statement_count)) (PreH4 : (statement_count <= 100)) (PreH5 : (1 <= person_count)) (PreH6 : (person_count <= 20)) (PreH7 : (0 <= liar_count)) (PreH8 : (liar_count <= person_count)) (PreH9 : (0 <= guilty)) (PreH10 : (guilty < person_count)) (PreH11 : (0 <= day)) (PreH12 : (day <= 7)) (PreH13 : (result <> (-2))) (PreH14 : (DetectiveResult rows person_count liar_count guilty result )) (PreH15 : (DaysExcluded rows person_count liar_count guilty day )) (PreH16 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((((((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)) /\ (0 <= (Znth 1 (Znth i rows inhabitant) 0))) /\ ((Znth 1 (Znth i rows inhabitant) 0) <= 2)) /\ (0 <= (Znth 2 (Znth i rows inhabitant) 0))) /\ ((((Znth 1 (Znth i rows inhabitant) 0) = 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < 7)) \/ (((Znth 1 (Znth i rows inhabitant) 0) <> 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < person_count)))))),
  ((( &( "statements" ) )) # Ptr  |-> statements)
  **  ((( &( "statement_count" ) )) # Int  |-> statement_count)
  **  ((( &( "person_count" ) )) # Int  |-> person_count)
  **  ((( &( "liar_count" ) )) # Int  |-> liar_count)
  **  ((( &( "guilty" ) )) # Int  |-> guilty)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  (IntArray2.full statements statement_count 3 rows )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1039_entail_wit_1 :=
(
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= statement_count)) (PreH2 : (statement_count <= 100)) (PreH3 : (1 <= person_count)) (PreH4 : (person_count <= 20)) (PreH5 : (0 <= liar_count)) (PreH6 : (liar_count <= person_count)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((((((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)) /\ (0 <= (Znth 1 (Znth i rows inhabitant) 0))) /\ ((Znth 1 (Znth i rows inhabitant) 0) <= 2)) /\ (0 <= (Znth 2 (Znth i rows inhabitant) 0))) /\ ((((Znth 1 (Znth i rows inhabitant) 0) = 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < 7)) \/ (((Znth 1 (Znth i rows inhabitant) 0) <> 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < person_count)))))),
  (IntArray2.full statements statement_count 3 rows )
|--
  “ (0 <= statement_count) ”
  &&  “ (statement_count <= 100) ”
  &&  “ (1 <= person_count) ”
  &&  “ (person_count <= 20) ”
  &&  “ (0 <= liar_count) ”
  &&  “ (liar_count <= person_count) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= person_count) ”
  &&  “ ((-1) <> (-2)) ”
  &&  “ (DetectiveResult rows person_count liar_count 0 (-1) ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((((((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)) /\ (0 <= (Znth 1 (Znth i rows inhabitant) 0))) /\ ((Znth 1 (Znth i rows inhabitant) 0) <= 2)) /\ (0 <= (Znth 2 (Znth i rows inhabitant) 0))) /\ ((((Znth 1 (Znth i rows inhabitant) 0) = 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < 7)) \/ (((Znth 1 (Znth i rows inhabitant) 0) <> 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < person_count))))) ”
  &&  (IntArray2.full statements statement_count 3 rows )
) \/
(
forall (rows: (@list (@list Z))) (statement_count: Z) (person_count: Z) (liar_count: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= statement_count)) (PreH2 : (statement_count <= 100)) (PreH3 : (1 <= person_count)) (PreH4 : (person_count <= 20)) (PreH5 : (0 <= liar_count)) (PreH6 : (liar_count <= person_count)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((((((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)) /\ (0 <= (Znth 1 (Znth i rows inhabitant) 0))) /\ ((Znth 1 (Znth i rows inhabitant) 0) <= 2)) /\ (0 <= (Znth 2 (Znth i rows inhabitant) 0))) /\ ((((Znth 1 (Znth i rows inhabitant) 0) = 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < 7)) \/ (((Znth 1 (Znth i rows inhabitant) 0) <> 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < person_count)))))),
  TT && emp 
|--
  “ (DetectiveResult rows person_count liar_count 0 (-1) ) ”
  &&  emp
).

Definition P1039_entail_wit_1_split_goal_1 :=
forall (rows: (@list (@list Z))) (statement_count: Z) (person_count: Z) (liar_count: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= statement_count)) (PreH2 : (statement_count <= 100)) (PreH3 : (1 <= person_count)) (PreH4 : (person_count <= 20)) (PreH5 : (0 <= liar_count)) (PreH6 : (liar_count <= person_count)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((((((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)) /\ (0 <= (Znth 1 (Znth i rows inhabitant) 0))) /\ ((Znth 1 (Znth i rows inhabitant) 0) <= 2)) /\ (0 <= (Znth 2 (Znth i rows inhabitant) 0))) /\ ((((Znth 1 (Znth i rows inhabitant) 0) = 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < 7)) \/ (((Znth 1 (Znth i rows inhabitant) 0) <> 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < person_count)))))),
  (DetectiveResult rows person_count liar_count 0 (-1) )
.

Definition P1039_entail_wit_2 :=
(
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (result: Z)  `(Inhabited (@list Z)) (PreH1 : (guilty < person_count)) (PreH2 : (0 <= statement_count)) (PreH3 : (statement_count <= 100)) (PreH4 : (1 <= person_count)) (PreH5 : (person_count <= 20)) (PreH6 : (0 <= liar_count)) (PreH7 : (liar_count <= person_count)) (PreH8 : (0 <= guilty)) (PreH9 : (guilty <= person_count)) (PreH10 : (result <> (-2))) (PreH11 : (DetectiveResult rows person_count liar_count guilty result )) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((((((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)) /\ (0 <= (Znth 1 (Znth i rows inhabitant) 0))) /\ ((Znth 1 (Znth i rows inhabitant) 0) <= 2)) /\ (0 <= (Znth 2 (Znth i rows inhabitant) 0))) /\ ((((Znth 1 (Znth i rows inhabitant) 0) = 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < 7)) \/ (((Znth 1 (Znth i rows inhabitant) 0) <> 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < person_count)))))),
  (IntArray2.full statements statement_count 3 rows )
|--
  “ (0 <= statement_count) ”
  &&  “ (statement_count <= 100) ”
  &&  “ (1 <= person_count) ”
  &&  “ (person_count <= 20) ”
  &&  “ (0 <= liar_count) ”
  &&  “ (liar_count <= person_count) ”
  &&  “ (0 <= guilty) ”
  &&  “ (guilty < person_count) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 7) ”
  &&  “ (result <> (-2)) ”
  &&  “ (DetectiveResult rows person_count liar_count guilty result ) ”
  &&  “ (DaysExcluded rows person_count liar_count guilty 0 ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((((((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)) /\ (0 <= (Znth 1 (Znth i rows inhabitant) 0))) /\ ((Znth 1 (Znth i rows inhabitant) 0) <= 2)) /\ (0 <= (Znth 2 (Znth i rows inhabitant) 0))) /\ ((((Znth 1 (Znth i rows inhabitant) 0) = 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < 7)) \/ (((Znth 1 (Znth i rows inhabitant) 0) <> 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < person_count))))) ”
  &&  (IntArray2.full statements statement_count 3 rows )
) \/
(
forall (rows: (@list (@list Z))) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (result: Z)  `(Inhabited (@list Z)) (PreH1 : (guilty < person_count)) (PreH2 : (0 <= statement_count)) (PreH3 : (statement_count <= 100)) (PreH4 : (1 <= person_count)) (PreH5 : (person_count <= 20)) (PreH6 : (0 <= liar_count)) (PreH7 : (liar_count <= person_count)) (PreH8 : (0 <= guilty)) (PreH9 : (guilty <= person_count)) (PreH10 : (result <> (-2))) (PreH11 : (DetectiveResult rows person_count liar_count guilty result )) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((((((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)) /\ (0 <= (Znth 1 (Znth i rows inhabitant) 0))) /\ ((Znth 1 (Znth i rows inhabitant) 0) <= 2)) /\ (0 <= (Znth 2 (Znth i rows inhabitant) 0))) /\ ((((Znth 1 (Znth i rows inhabitant) 0) = 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < 7)) \/ (((Znth 1 (Znth i rows inhabitant) 0) <> 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < person_count)))))),
  TT && emp 
|--
  “ (DaysExcluded rows person_count liar_count guilty 0 ) ”
  &&  emp
).

Definition P1039_entail_wit_2_split_goal_1 :=
forall (rows: (@list (@list Z))) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (result: Z)  `(Inhabited (@list Z)) (PreH1 : (guilty < person_count)) (PreH2 : (0 <= statement_count)) (PreH3 : (statement_count <= 100)) (PreH4 : (1 <= person_count)) (PreH5 : (person_count <= 20)) (PreH6 : (0 <= liar_count)) (PreH7 : (liar_count <= person_count)) (PreH8 : (0 <= guilty)) (PreH9 : (guilty <= person_count)) (PreH10 : (result <> (-2))) (PreH11 : (DetectiveResult rows person_count liar_count guilty result )) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((((((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)) /\ (0 <= (Znth 1 (Znth i rows inhabitant) 0))) /\ ((Znth 1 (Znth i rows inhabitant) 0) <= 2)) /\ (0 <= (Znth 2 (Znth i rows inhabitant) 0))) /\ ((((Znth 1 (Znth i rows inhabitant) 0) = 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < 7)) \/ (((Znth 1 (Znth i rows inhabitant) 0) <> 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < person_count)))))),
  (DaysExcluded rows person_count liar_count guilty 0 )
.

Definition P1039_entail_wit_3 :=
(
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (result: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = 0)) (PreH2 : (retval = 0)) (PreH3 : ~((FeasibleWorld rows person_count liar_count guilty day ))) (PreH4 : (day < 7)) (PreH5 : (0 <= statement_count)) (PreH6 : (statement_count <= 100)) (PreH7 : (1 <= person_count)) (PreH8 : (person_count <= 20)) (PreH9 : (0 <= liar_count)) (PreH10 : (liar_count <= person_count)) (PreH11 : (0 <= guilty)) (PreH12 : (guilty < person_count)) (PreH13 : (0 <= day)) (PreH14 : (day <= 7)) (PreH15 : (result <> (-2))) (PreH16 : (DetectiveResult rows person_count liar_count guilty result )) (PreH17 : (DaysExcluded rows person_count liar_count guilty day )) (PreH18 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((((((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)) /\ (0 <= (Znth 1 (Znth i rows inhabitant) 0))) /\ ((Znth 1 (Znth i rows inhabitant) 0) <= 2)) /\ (0 <= (Znth 2 (Znth i rows inhabitant) 0))) /\ ((((Znth 1 (Znth i rows inhabitant) 0) = 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < 7)) \/ (((Znth 1 (Znth i rows inhabitant) 0) <> 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < person_count)))))),
  (IntArray2.full statements statement_count 3 rows )
|--
  “ (0 <= statement_count) ”
  &&  “ (statement_count <= 100) ”
  &&  “ (1 <= person_count) ”
  &&  “ (person_count <= 20) ”
  &&  “ (0 <= liar_count) ”
  &&  “ (liar_count <= person_count) ”
  &&  “ (0 <= guilty) ”
  &&  “ (guilty < person_count) ”
  &&  “ (0 <= (day + 1 )) ”
  &&  “ ((day + 1 ) <= 7) ”
  &&  “ (result <> (-2)) ”
  &&  “ (DetectiveResult rows person_count liar_count guilty result ) ”
  &&  “ (DaysExcluded rows person_count liar_count guilty (day + 1 ) ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((((((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)) /\ (0 <= (Znth 1 (Znth i rows inhabitant) 0))) /\ ((Znth 1 (Znth i rows inhabitant) 0) <= 2)) /\ (0 <= (Znth 2 (Znth i rows inhabitant) 0))) /\ ((((Znth 1 (Znth i rows inhabitant) 0) = 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < 7)) \/ (((Znth 1 (Znth i rows inhabitant) 0) <> 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < person_count))))) ”
  &&  (IntArray2.full statements statement_count 3 rows )
) \/
(
forall (rows: (@list (@list Z))) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (result: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = 0)) (PreH2 : (retval = 0)) (PreH3 : ~((FeasibleWorld rows person_count liar_count guilty day ))) (PreH4 : (day < 7)) (PreH5 : (0 <= statement_count)) (PreH6 : (statement_count <= 100)) (PreH7 : (1 <= person_count)) (PreH8 : (person_count <= 20)) (PreH9 : (0 <= liar_count)) (PreH10 : (liar_count <= person_count)) (PreH11 : (0 <= guilty)) (PreH12 : (guilty < person_count)) (PreH13 : (0 <= day)) (PreH14 : (day <= 7)) (PreH15 : (result <> (-2))) (PreH16 : (DetectiveResult rows person_count liar_count guilty result )) (PreH17 : (DaysExcluded rows person_count liar_count guilty day )) (PreH18 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((((((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)) /\ (0 <= (Znth 1 (Znth i rows inhabitant) 0))) /\ ((Znth 1 (Znth i rows inhabitant) 0) <= 2)) /\ (0 <= (Znth 2 (Znth i rows inhabitant) 0))) /\ ((((Znth 1 (Znth i rows inhabitant) 0) = 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < 7)) \/ (((Znth 1 (Znth i rows inhabitant) 0) <> 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < person_count)))))),
  TT && emp 
|--
  “ (DaysExcluded rows person_count liar_count guilty (day + 1 ) ) ”
  &&  emp
).

Definition P1039_entail_wit_3_split_goal_1 :=
forall (rows: (@list (@list Z))) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (result: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = 0)) (PreH2 : (retval = 0)) (PreH3 : ~((FeasibleWorld rows person_count liar_count guilty day ))) (PreH4 : (day < 7)) (PreH5 : (0 <= statement_count)) (PreH6 : (statement_count <= 100)) (PreH7 : (1 <= person_count)) (PreH8 : (person_count <= 20)) (PreH9 : (0 <= liar_count)) (PreH10 : (liar_count <= person_count)) (PreH11 : (0 <= guilty)) (PreH12 : (guilty < person_count)) (PreH13 : (0 <= day)) (PreH14 : (day <= 7)) (PreH15 : (result <> (-2))) (PreH16 : (DetectiveResult rows person_count liar_count guilty result )) (PreH17 : (DaysExcluded rows person_count liar_count guilty day )) (PreH18 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((((((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)) /\ (0 <= (Znth 1 (Znth i rows inhabitant) 0))) /\ ((Znth 1 (Znth i rows inhabitant) 0) <= 2)) /\ (0 <= (Znth 2 (Znth i rows inhabitant) 0))) /\ ((((Znth 1 (Znth i rows inhabitant) 0) = 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < 7)) \/ (((Znth 1 (Znth i rows inhabitant) 0) <> 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < person_count)))))),
  (DaysExcluded rows person_count liar_count guilty (day + 1 ) )
.

Definition P1039_entail_wit_4_1 :=
(
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (result: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (result = (-1))) (PreH2 : (day < 7)) (PreH3 : (retval <> 0)) (PreH4 : (retval = 1)) (PreH5 : (FeasibleWorld rows person_count liar_count guilty day )) (PreH6 : (day < 7)) (PreH7 : (0 <= statement_count)) (PreH8 : (statement_count <= 100)) (PreH9 : (1 <= person_count)) (PreH10 : (person_count <= 20)) (PreH11 : (0 <= liar_count)) (PreH12 : (liar_count <= person_count)) (PreH13 : (0 <= guilty)) (PreH14 : (guilty < person_count)) (PreH15 : (0 <= day)) (PreH16 : (day <= 7)) (PreH17 : (result <> (-2))) (PreH18 : (DetectiveResult rows person_count liar_count guilty result )) (PreH19 : (DaysExcluded rows person_count liar_count guilty day )) (PreH20 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((((((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)) /\ (0 <= (Znth 1 (Znth i rows inhabitant) 0))) /\ ((Znth 1 (Znth i rows inhabitant) 0) <= 2)) /\ (0 <= (Znth 2 (Znth i rows inhabitant) 0))) /\ ((((Znth 1 (Znth i rows inhabitant) 0) = 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < 7)) \/ (((Znth 1 (Znth i rows inhabitant) 0) <> 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < person_count)))))),
  (IntArray2.full statements statement_count 3 rows )
|--
  “ (0 <= statement_count) ”
  &&  “ (statement_count <= 100) ”
  &&  “ (1 <= person_count) ”
  &&  “ (person_count <= 20) ”
  &&  “ (0 <= liar_count) ”
  &&  “ (liar_count <= person_count) ”
  &&  “ (0 <= (guilty + 1 )) ”
  &&  “ ((guilty + 1 ) <= person_count) ”
  &&  “ (guilty <> (-2)) ”
  &&  “ (DetectiveResult rows person_count liar_count (guilty + 1 ) guilty ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((((((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)) /\ (0 <= (Znth 1 (Znth i rows inhabitant) 0))) /\ ((Znth 1 (Znth i rows inhabitant) 0) <= 2)) /\ (0 <= (Znth 2 (Znth i rows inhabitant) 0))) /\ ((((Znth 1 (Znth i rows inhabitant) 0) = 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < 7)) \/ (((Znth 1 (Znth i rows inhabitant) 0) <> 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < person_count))))) ”
  &&  (IntArray2.full statements statement_count 3 rows )
) \/
(
forall (rows: (@list (@list Z))) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (result: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (result = (-1))) (PreH2 : (day < 7)) (PreH3 : (retval <> 0)) (PreH4 : (retval = 1)) (PreH5 : (FeasibleWorld rows person_count liar_count guilty day )) (PreH6 : (day < 7)) (PreH7 : (0 <= statement_count)) (PreH8 : (statement_count <= 100)) (PreH9 : (1 <= person_count)) (PreH10 : (person_count <= 20)) (PreH11 : (0 <= liar_count)) (PreH12 : (liar_count <= person_count)) (PreH13 : (0 <= guilty)) (PreH14 : (guilty < person_count)) (PreH15 : (0 <= day)) (PreH16 : (day <= 7)) (PreH17 : (result <> (-2))) (PreH18 : (DetectiveResult rows person_count liar_count guilty result )) (PreH19 : (DaysExcluded rows person_count liar_count guilty day )) (PreH20 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((((((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)) /\ (0 <= (Znth 1 (Znth i rows inhabitant) 0))) /\ ((Znth 1 (Znth i rows inhabitant) 0) <= 2)) /\ (0 <= (Znth 2 (Znth i rows inhabitant) 0))) /\ ((((Znth 1 (Znth i rows inhabitant) 0) = 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < 7)) \/ (((Znth 1 (Znth i rows inhabitant) 0) <> 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < person_count)))))),
  TT && emp 
|--
  “ (DetectiveResult rows person_count liar_count (guilty + 1 ) guilty ) ”
  &&  emp
).

Definition P1039_entail_wit_4_1_split_goal_1 :=
forall (rows: (@list (@list Z))) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (result: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (result = (-1))) (PreH2 : (day < 7)) (PreH3 : (retval <> 0)) (PreH4 : (retval = 1)) (PreH5 : (FeasibleWorld rows person_count liar_count guilty day )) (PreH6 : (day < 7)) (PreH7 : (0 <= statement_count)) (PreH8 : (statement_count <= 100)) (PreH9 : (1 <= person_count)) (PreH10 : (person_count <= 20)) (PreH11 : (0 <= liar_count)) (PreH12 : (liar_count <= person_count)) (PreH13 : (0 <= guilty)) (PreH14 : (guilty < person_count)) (PreH15 : (0 <= day)) (PreH16 : (day <= 7)) (PreH17 : (result <> (-2))) (PreH18 : (DetectiveResult rows person_count liar_count guilty result )) (PreH19 : (DaysExcluded rows person_count liar_count guilty day )) (PreH20 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((((((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)) /\ (0 <= (Znth 1 (Znth i rows inhabitant) 0))) /\ ((Znth 1 (Znth i rows inhabitant) 0) <= 2)) /\ (0 <= (Znth 2 (Znth i rows inhabitant) 0))) /\ ((((Znth 1 (Znth i rows inhabitant) 0) = 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < 7)) \/ (((Znth 1 (Znth i rows inhabitant) 0) <> 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < person_count)))))),
  (DetectiveResult rows person_count liar_count (guilty + 1 ) guilty )
.

Definition P1039_entail_wit_4_2 :=
(
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (result: Z)  `(Inhabited (@list Z)) (PreH1 : (day >= 7)) (PreH2 : (day >= 7)) (PreH3 : (0 <= statement_count)) (PreH4 : (statement_count <= 100)) (PreH5 : (1 <= person_count)) (PreH6 : (person_count <= 20)) (PreH7 : (0 <= liar_count)) (PreH8 : (liar_count <= person_count)) (PreH9 : (0 <= guilty)) (PreH10 : (guilty < person_count)) (PreH11 : (0 <= day)) (PreH12 : (day <= 7)) (PreH13 : (result <> (-2))) (PreH14 : (DetectiveResult rows person_count liar_count guilty result )) (PreH15 : (DaysExcluded rows person_count liar_count guilty day )) (PreH16 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((((((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)) /\ (0 <= (Znth 1 (Znth i rows inhabitant) 0))) /\ ((Znth 1 (Znth i rows inhabitant) 0) <= 2)) /\ (0 <= (Znth 2 (Znth i rows inhabitant) 0))) /\ ((((Znth 1 (Znth i rows inhabitant) 0) = 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < 7)) \/ (((Znth 1 (Znth i rows inhabitant) 0) <> 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < person_count)))))),
  (IntArray2.full statements statement_count 3 rows )
|--
  “ (0 <= statement_count) ”
  &&  “ (statement_count <= 100) ”
  &&  “ (1 <= person_count) ”
  &&  “ (person_count <= 20) ”
  &&  “ (0 <= liar_count) ”
  &&  “ (liar_count <= person_count) ”
  &&  “ (0 <= (guilty + 1 )) ”
  &&  “ ((guilty + 1 ) <= person_count) ”
  &&  “ (result <> (-2)) ”
  &&  “ (DetectiveResult rows person_count liar_count (guilty + 1 ) result ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((((((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)) /\ (0 <= (Znth 1 (Znth i rows inhabitant) 0))) /\ ((Znth 1 (Znth i rows inhabitant) 0) <= 2)) /\ (0 <= (Znth 2 (Znth i rows inhabitant) 0))) /\ ((((Znth 1 (Znth i rows inhabitant) 0) = 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < 7)) \/ (((Znth 1 (Znth i rows inhabitant) 0) <> 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < person_count))))) ”
  &&  (IntArray2.full statements statement_count 3 rows )
) \/
(
forall (rows: (@list (@list Z))) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (result: Z)  `(Inhabited (@list Z)) (PreH1 : (day >= 7)) (PreH2 : (day >= 7)) (PreH3 : (0 <= statement_count)) (PreH4 : (statement_count <= 100)) (PreH5 : (1 <= person_count)) (PreH6 : (person_count <= 20)) (PreH7 : (0 <= liar_count)) (PreH8 : (liar_count <= person_count)) (PreH9 : (0 <= guilty)) (PreH10 : (guilty < person_count)) (PreH11 : (0 <= day)) (PreH12 : (day <= 7)) (PreH13 : (result <> (-2))) (PreH14 : (DetectiveResult rows person_count liar_count guilty result )) (PreH15 : (DaysExcluded rows person_count liar_count guilty day )) (PreH16 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((((((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)) /\ (0 <= (Znth 1 (Znth i rows inhabitant) 0))) /\ ((Znth 1 (Znth i rows inhabitant) 0) <= 2)) /\ (0 <= (Znth 2 (Znth i rows inhabitant) 0))) /\ ((((Znth 1 (Znth i rows inhabitant) 0) = 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < 7)) \/ (((Znth 1 (Znth i rows inhabitant) 0) <> 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < person_count)))))),
  TT && emp 
|--
  “ (DetectiveResult rows person_count liar_count (guilty + 1 ) result ) ”
  &&  emp
).

Definition P1039_entail_wit_4_2_split_goal_1 :=
forall (rows: (@list (@list Z))) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (result: Z)  `(Inhabited (@list Z)) (PreH1 : (day >= 7)) (PreH2 : (day >= 7)) (PreH3 : (0 <= statement_count)) (PreH4 : (statement_count <= 100)) (PreH5 : (1 <= person_count)) (PreH6 : (person_count <= 20)) (PreH7 : (0 <= liar_count)) (PreH8 : (liar_count <= person_count)) (PreH9 : (0 <= guilty)) (PreH10 : (guilty < person_count)) (PreH11 : (0 <= day)) (PreH12 : (day <= 7)) (PreH13 : (result <> (-2))) (PreH14 : (DetectiveResult rows person_count liar_count guilty result )) (PreH15 : (DaysExcluded rows person_count liar_count guilty day )) (PreH16 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((((((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)) /\ (0 <= (Znth 1 (Znth i rows inhabitant) 0))) /\ ((Znth 1 (Znth i rows inhabitant) 0) <= 2)) /\ (0 <= (Znth 2 (Znth i rows inhabitant) 0))) /\ ((((Znth 1 (Znth i rows inhabitant) 0) = 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < 7)) \/ (((Znth 1 (Znth i rows inhabitant) 0) <> 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < person_count)))))),
  (DetectiveResult rows person_count liar_count (guilty + 1 ) result )
.

Definition P1039_return_wit_1 :=
(
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (result: Z)  `(Inhabited (@list Z)) (PreH1 : (guilty >= person_count)) (PreH2 : (0 <= statement_count)) (PreH3 : (statement_count <= 100)) (PreH4 : (1 <= person_count)) (PreH5 : (person_count <= 20)) (PreH6 : (0 <= liar_count)) (PreH7 : (liar_count <= person_count)) (PreH8 : (0 <= guilty)) (PreH9 : (guilty <= person_count)) (PreH10 : (result <> (-2))) (PreH11 : (DetectiveResult rows person_count liar_count guilty result )) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((((((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)) /\ (0 <= (Znth 1 (Znth i rows inhabitant) 0))) /\ ((Znth 1 (Znth i rows inhabitant) 0) <= 2)) /\ (0 <= (Znth 2 (Znth i rows inhabitant) 0))) /\ ((((Znth 1 (Znth i rows inhabitant) 0) = 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < 7)) \/ (((Znth 1 (Znth i rows inhabitant) 0) <> 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < person_count)))))),
  (IntArray2.full statements statement_count 3 rows )
|--
  “ (DetectiveResult rows person_count liar_count person_count result ) ”
  &&  (IntArray2.full statements statement_count 3 rows )
) \/
(
forall (rows: (@list (@list Z))) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (result: Z)  `(Inhabited (@list Z)) (PreH1 : (guilty >= person_count)) (PreH2 : (0 <= statement_count)) (PreH3 : (statement_count <= 100)) (PreH4 : (1 <= person_count)) (PreH5 : (person_count <= 20)) (PreH6 : (0 <= liar_count)) (PreH7 : (liar_count <= person_count)) (PreH8 : (0 <= guilty)) (PreH9 : (guilty <= person_count)) (PreH10 : (result <> (-2))) (PreH11 : (DetectiveResult rows person_count liar_count guilty result )) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((((((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)) /\ (0 <= (Znth 1 (Znth i rows inhabitant) 0))) /\ ((Znth 1 (Znth i rows inhabitant) 0) <= 2)) /\ (0 <= (Znth 2 (Znth i rows inhabitant) 0))) /\ ((((Znth 1 (Znth i rows inhabitant) 0) = 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < 7)) \/ (((Znth 1 (Znth i rows inhabitant) 0) <> 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < person_count)))))),
  TT && emp 
|--
  “ (DetectiveResult rows person_count liar_count person_count result ) ”
  &&  emp
).

Definition P1039_return_wit_1_split_goal_1 :=
forall (rows: (@list (@list Z))) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (result: Z)  `(Inhabited (@list Z)) (PreH1 : (guilty >= person_count)) (PreH2 : (0 <= statement_count)) (PreH3 : (statement_count <= 100)) (PreH4 : (1 <= person_count)) (PreH5 : (person_count <= 20)) (PreH6 : (0 <= liar_count)) (PreH7 : (liar_count <= person_count)) (PreH8 : (0 <= guilty)) (PreH9 : (guilty <= person_count)) (PreH10 : (result <> (-2))) (PreH11 : (DetectiveResult rows person_count liar_count guilty result )) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((((((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)) /\ (0 <= (Znth 1 (Znth i rows inhabitant) 0))) /\ ((Znth 1 (Znth i rows inhabitant) 0) <= 2)) /\ (0 <= (Znth 2 (Znth i rows inhabitant) 0))) /\ ((((Znth 1 (Znth i rows inhabitant) 0) = 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < 7)) \/ (((Znth 1 (Znth i rows inhabitant) 0) <> 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < person_count)))))),
  (DetectiveResult rows person_count liar_count person_count result )
.

Definition P1039_return_wit_2 :=
(
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (result: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (result <> (-1))) (PreH2 : (day < 7)) (PreH3 : (retval <> 0)) (PreH4 : (retval = 1)) (PreH5 : (FeasibleWorld rows person_count liar_count guilty day )) (PreH6 : (day < 7)) (PreH7 : (0 <= statement_count)) (PreH8 : (statement_count <= 100)) (PreH9 : (1 <= person_count)) (PreH10 : (person_count <= 20)) (PreH11 : (0 <= liar_count)) (PreH12 : (liar_count <= person_count)) (PreH13 : (0 <= guilty)) (PreH14 : (guilty < person_count)) (PreH15 : (0 <= day)) (PreH16 : (day <= 7)) (PreH17 : (result <> (-2))) (PreH18 : (DetectiveResult rows person_count liar_count guilty result )) (PreH19 : (DaysExcluded rows person_count liar_count guilty day )) (PreH20 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((((((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)) /\ (0 <= (Znth 1 (Znth i rows inhabitant) 0))) /\ ((Znth 1 (Znth i rows inhabitant) 0) <= 2)) /\ (0 <= (Znth 2 (Znth i rows inhabitant) 0))) /\ ((((Znth 1 (Znth i rows inhabitant) 0) = 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < 7)) \/ (((Znth 1 (Znth i rows inhabitant) 0) <> 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < person_count)))))),
  (IntArray2.full statements statement_count 3 rows )
|--
  “ (DetectiveResult rows person_count liar_count person_count (-2) ) ”
  &&  (IntArray2.full statements statement_count 3 rows )
) \/
(
forall (rows: (@list (@list Z))) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (result: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (result <> (-1))) (PreH2 : (day < 7)) (PreH3 : (retval <> 0)) (PreH4 : (retval = 1)) (PreH5 : (FeasibleWorld rows person_count liar_count guilty day )) (PreH6 : (day < 7)) (PreH7 : (0 <= statement_count)) (PreH8 : (statement_count <= 100)) (PreH9 : (1 <= person_count)) (PreH10 : (person_count <= 20)) (PreH11 : (0 <= liar_count)) (PreH12 : (liar_count <= person_count)) (PreH13 : (0 <= guilty)) (PreH14 : (guilty < person_count)) (PreH15 : (0 <= day)) (PreH16 : (day <= 7)) (PreH17 : (result <> (-2))) (PreH18 : (DetectiveResult rows person_count liar_count guilty result )) (PreH19 : (DaysExcluded rows person_count liar_count guilty day )) (PreH20 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((((((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)) /\ (0 <= (Znth 1 (Znth i rows inhabitant) 0))) /\ ((Znth 1 (Znth i rows inhabitant) 0) <= 2)) /\ (0 <= (Znth 2 (Znth i rows inhabitant) 0))) /\ ((((Znth 1 (Znth i rows inhabitant) 0) = 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < 7)) \/ (((Znth 1 (Znth i rows inhabitant) 0) <> 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < person_count)))))),
  TT && emp 
|--
  “ (DetectiveResult rows person_count liar_count person_count (-2) ) ”
  &&  emp
).

Definition P1039_return_wit_2_split_goal_1 :=
forall (rows: (@list (@list Z))) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (result: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (result <> (-1))) (PreH2 : (day < 7)) (PreH3 : (retval <> 0)) (PreH4 : (retval = 1)) (PreH5 : (FeasibleWorld rows person_count liar_count guilty day )) (PreH6 : (day < 7)) (PreH7 : (0 <= statement_count)) (PreH8 : (statement_count <= 100)) (PreH9 : (1 <= person_count)) (PreH10 : (person_count <= 20)) (PreH11 : (0 <= liar_count)) (PreH12 : (liar_count <= person_count)) (PreH13 : (0 <= guilty)) (PreH14 : (guilty < person_count)) (PreH15 : (0 <= day)) (PreH16 : (day <= 7)) (PreH17 : (result <> (-2))) (PreH18 : (DetectiveResult rows person_count liar_count guilty result )) (PreH19 : (DaysExcluded rows person_count liar_count guilty day )) (PreH20 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((((((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)) /\ (0 <= (Znth 1 (Znth i rows inhabitant) 0))) /\ ((Znth 1 (Znth i rows inhabitant) 0) <= 2)) /\ (0 <= (Znth 2 (Znth i rows inhabitant) 0))) /\ ((((Znth 1 (Znth i rows inhabitant) 0) = 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < 7)) \/ (((Znth 1 (Znth i rows inhabitant) 0) <> 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < person_count)))))),
  (DetectiveResult rows person_count liar_count person_count (-2) )
.

Definition P1039_partial_solve_wit_1 :=
forall (rows: (@list (@list Z))) (statements: Z) (statement_count: Z) (person_count: Z) (liar_count: Z) (guilty: Z) (day: Z) (result: Z)  `(Inhabited (@list Z)) (PreH1 : (day < 7)) (PreH2 : (0 <= statement_count)) (PreH3 : (statement_count <= 100)) (PreH4 : (1 <= person_count)) (PreH5 : (person_count <= 20)) (PreH6 : (0 <= liar_count)) (PreH7 : (liar_count <= person_count)) (PreH8 : (0 <= guilty)) (PreH9 : (guilty < person_count)) (PreH10 : (0 <= day)) (PreH11 : (day <= 7)) (PreH12 : (result <> (-2))) (PreH13 : (DetectiveResult rows person_count liar_count guilty result )) (PreH14 : (DaysExcluded rows person_count liar_count guilty day )) (PreH15 : forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((((((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)) /\ (0 <= (Znth 1 (Znth i rows inhabitant) 0))) /\ ((Znth 1 (Znth i rows inhabitant) 0) <= 2)) /\ (0 <= (Znth 2 (Znth i rows inhabitant) 0))) /\ ((((Znth 1 (Znth i rows inhabitant) 0) = 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < 7)) \/ (((Znth 1 (Znth i rows inhabitant) 0) <> 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < person_count)))))),
  (IntArray2.full statements statement_count 3 rows )
|--
  “ (0 <= statement_count) ”
  &&  “ (statement_count <= 100) ”
  &&  “ (1 <= person_count) ”
  &&  “ (person_count <= 20) ”
  &&  “ (0 <= liar_count) ”
  &&  “ (liar_count <= person_count) ”
  &&  “ (0 <= guilty) ”
  &&  “ (guilty < person_count) ”
  &&  “ (0 <= day) ”
  &&  “ (day < 7) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((((((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)) /\ (0 <= (Znth 1 (Znth i rows inhabitant) 0))) /\ ((Znth 1 (Znth i rows inhabitant) 0) <= 2)) /\ (0 <= (Znth 2 (Znth i rows inhabitant) 0))) /\ ((((Znth 1 (Znth i rows inhabitant) 0) = 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < 7)) \/ (((Znth 1 (Znth i rows inhabitant) 0) <> 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < person_count))))) ”
  &&  “ (day < 7) ”
  &&  “ (0 <= statement_count) ”
  &&  “ (statement_count <= 100) ”
  &&  “ (1 <= person_count) ”
  &&  “ (person_count <= 20) ”
  &&  “ (0 <= liar_count) ”
  &&  “ (liar_count <= person_count) ”
  &&  “ (0 <= guilty) ”
  &&  “ (guilty < person_count) ”
  &&  “ (0 <= day) ”
  &&  “ (day <= 7) ”
  &&  “ (result <> (-2)) ”
  &&  “ (DetectiveResult rows person_count liar_count guilty result ) ”
  &&  “ (DaysExcluded rows person_count liar_count guilty day ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((((((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)) /\ (0 <= (Znth 1 (Znth i rows inhabitant) 0))) /\ ((Znth 1 (Znth i rows inhabitant) 0) <= 2)) /\ (0 <= (Znth 2 (Znth i rows inhabitant) 0))) /\ ((((Znth 1 (Znth i rows inhabitant) 0) = 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < 7)) \/ (((Znth 1 (Znth i rows inhabitant) 0) <> 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < person_count))))) ”
  &&  (IntArray2.full statements statement_count 3 rows )
.

Module Type VC_Correct.

Include array2_Strategy_Correct.

Axiom proof_of_p1039_is_possible_safety_wit_1 : p1039_is_possible_safety_wit_1.
Axiom proof_of_p1039_is_possible_safety_wit_2 : p1039_is_possible_safety_wit_2.
Axiom proof_of_p1039_is_possible_safety_wit_3 : p1039_is_possible_safety_wit_3.
Axiom proof_of_p1039_is_possible_safety_wit_4 : p1039_is_possible_safety_wit_4.
Axiom proof_of_p1039_is_possible_safety_wit_5 : p1039_is_possible_safety_wit_5.
Axiom proof_of_p1039_is_possible_safety_wit_6 : p1039_is_possible_safety_wit_6.
Axiom proof_of_p1039_is_possible_safety_wit_7 : p1039_is_possible_safety_wit_7.
Axiom proof_of_p1039_is_possible_safety_wit_8 : p1039_is_possible_safety_wit_8.
Axiom proof_of_p1039_is_possible_safety_wit_9 : p1039_is_possible_safety_wit_9.
Axiom proof_of_p1039_is_possible_safety_wit_10 : p1039_is_possible_safety_wit_10.
Axiom proof_of_p1039_is_possible_safety_wit_11 : p1039_is_possible_safety_wit_11.
Axiom proof_of_p1039_is_possible_safety_wit_12 : p1039_is_possible_safety_wit_12.
Axiom proof_of_p1039_is_possible_safety_wit_13 : p1039_is_possible_safety_wit_13.
Axiom proof_of_p1039_is_possible_safety_wit_14 : p1039_is_possible_safety_wit_14.
Axiom proof_of_p1039_is_possible_safety_wit_15 : p1039_is_possible_safety_wit_15.
Axiom proof_of_p1039_is_possible_safety_wit_16 : p1039_is_possible_safety_wit_16.
Axiom proof_of_p1039_is_possible_safety_wit_17 : p1039_is_possible_safety_wit_17.
Axiom proof_of_p1039_is_possible_safety_wit_18 : p1039_is_possible_safety_wit_18.
Axiom proof_of_p1039_is_possible_safety_wit_19 : p1039_is_possible_safety_wit_19.
Axiom proof_of_p1039_is_possible_safety_wit_20 : p1039_is_possible_safety_wit_20.
Axiom proof_of_p1039_is_possible_safety_wit_21 : p1039_is_possible_safety_wit_21.
Axiom proof_of_p1039_is_possible_safety_wit_22 : p1039_is_possible_safety_wit_22.
Axiom proof_of_p1039_is_possible_safety_wit_23 : p1039_is_possible_safety_wit_23.
Axiom proof_of_p1039_is_possible_safety_wit_24 : p1039_is_possible_safety_wit_24.
Axiom proof_of_p1039_is_possible_safety_wit_25 : p1039_is_possible_safety_wit_25.
Axiom proof_of_p1039_is_possible_safety_wit_26 : p1039_is_possible_safety_wit_26.
Axiom proof_of_p1039_is_possible_safety_wit_27 : p1039_is_possible_safety_wit_27.
Axiom proof_of_p1039_is_possible_safety_wit_28 : p1039_is_possible_safety_wit_28.
Axiom proof_of_p1039_is_possible_safety_wit_29 : p1039_is_possible_safety_wit_29.
Axiom proof_of_p1039_is_possible_safety_wit_30 : p1039_is_possible_safety_wit_30.
Axiom proof_of_p1039_is_possible_safety_wit_31 : p1039_is_possible_safety_wit_31.
Axiom proof_of_p1039_is_possible_safety_wit_32 : p1039_is_possible_safety_wit_32.
Axiom proof_of_p1039_is_possible_safety_wit_33 : p1039_is_possible_safety_wit_33.
Axiom proof_of_p1039_is_possible_safety_wit_34 : p1039_is_possible_safety_wit_34.
Axiom proof_of_p1039_is_possible_safety_wit_35 : p1039_is_possible_safety_wit_35.
Axiom proof_of_p1039_is_possible_safety_wit_36 : p1039_is_possible_safety_wit_36.
Axiom proof_of_p1039_is_possible_safety_wit_37 : p1039_is_possible_safety_wit_37.
Axiom proof_of_p1039_is_possible_safety_wit_38 : p1039_is_possible_safety_wit_38.
Axiom proof_of_p1039_is_possible_safety_wit_39 : p1039_is_possible_safety_wit_39.
Axiom proof_of_p1039_is_possible_safety_wit_40 : p1039_is_possible_safety_wit_40.
Axiom proof_of_p1039_is_possible_safety_wit_41 : p1039_is_possible_safety_wit_41.
Axiom proof_of_p1039_is_possible_entail_wit_1 : p1039_is_possible_entail_wit_1.
Axiom proof_of_p1039_is_possible_entail_wit_2 : p1039_is_possible_entail_wit_2.
Axiom proof_of_p1039_is_possible_entail_wit_3_1 : p1039_is_possible_entail_wit_3_1.
Axiom proof_of_p1039_is_possible_entail_wit_3_2 : p1039_is_possible_entail_wit_3_2.
Axiom proof_of_p1039_is_possible_entail_wit_3_3 : p1039_is_possible_entail_wit_3_3.
Axiom proof_of_p1039_is_possible_entail_wit_3_4 : p1039_is_possible_entail_wit_3_4.
Axiom proof_of_p1039_is_possible_entail_wit_3_5 : p1039_is_possible_entail_wit_3_5.
Axiom proof_of_p1039_is_possible_entail_wit_3_6 : p1039_is_possible_entail_wit_3_6.
Axiom proof_of_p1039_is_possible_entail_wit_3_7 : p1039_is_possible_entail_wit_3_7.
Axiom proof_of_p1039_is_possible_entail_wit_4_1 : p1039_is_possible_entail_wit_4_1.
Axiom proof_of_p1039_is_possible_entail_wit_4_2 : p1039_is_possible_entail_wit_4_2.
Axiom proof_of_p1039_is_possible_return_wit_1 : p1039_is_possible_return_wit_1.
Axiom proof_of_p1039_is_possible_return_wit_2 : p1039_is_possible_return_wit_2.
Axiom proof_of_p1039_is_possible_return_wit_3 : p1039_is_possible_return_wit_3.
Axiom proof_of_p1039_is_possible_return_wit_4 : p1039_is_possible_return_wit_4.
Axiom proof_of_p1039_is_possible_partial_solve_wit_1 : p1039_is_possible_partial_solve_wit_1.
Axiom proof_of_p1039_is_possible_partial_solve_wit_2 : p1039_is_possible_partial_solve_wit_2.
Axiom proof_of_p1039_is_possible_partial_solve_wit_3 : p1039_is_possible_partial_solve_wit_3.
Axiom proof_of_P1039_safety_wit_1 : P1039_safety_wit_1.
Axiom proof_of_P1039_safety_wit_2 : P1039_safety_wit_2.
Axiom proof_of_P1039_safety_wit_3 : P1039_safety_wit_3.
Axiom proof_of_P1039_safety_wit_4 : P1039_safety_wit_4.
Axiom proof_of_P1039_safety_wit_5 : P1039_safety_wit_5.
Axiom proof_of_P1039_safety_wit_6 : P1039_safety_wit_6.
Axiom proof_of_P1039_safety_wit_7 : P1039_safety_wit_7.
Axiom proof_of_P1039_safety_wit_8 : P1039_safety_wit_8.
Axiom proof_of_P1039_safety_wit_9 : P1039_safety_wit_9.
Axiom proof_of_P1039_safety_wit_10 : P1039_safety_wit_10.
Axiom proof_of_P1039_safety_wit_11 : P1039_safety_wit_11.
Axiom proof_of_P1039_safety_wit_12 : P1039_safety_wit_12.
Axiom proof_of_P1039_safety_wit_13 : P1039_safety_wit_13.
Axiom proof_of_P1039_safety_wit_14 : P1039_safety_wit_14.
Axiom proof_of_P1039_safety_wit_15 : P1039_safety_wit_15.
Axiom proof_of_P1039_safety_wit_16 : P1039_safety_wit_16.
Axiom proof_of_P1039_safety_wit_17 : P1039_safety_wit_17.
Axiom proof_of_P1039_safety_wit_18 : P1039_safety_wit_18.
Axiom proof_of_P1039_safety_wit_19 : P1039_safety_wit_19.
Axiom proof_of_P1039_safety_wit_20 : P1039_safety_wit_20.
Axiom proof_of_P1039_safety_wit_21 : P1039_safety_wit_21.
Axiom proof_of_P1039_entail_wit_1 : P1039_entail_wit_1.
Axiom proof_of_P1039_entail_wit_2 : P1039_entail_wit_2.
Axiom proof_of_P1039_entail_wit_3 : P1039_entail_wit_3.
Axiom proof_of_P1039_entail_wit_4_1 : P1039_entail_wit_4_1.
Axiom proof_of_P1039_entail_wit_4_2 : P1039_entail_wit_4_2.
Axiom proof_of_P1039_return_wit_1 : P1039_return_wit_1.
Axiom proof_of_P1039_return_wit_2 : P1039_return_wit_2.
Axiom proof_of_P1039_partial_solve_wit_1 : P1039_partial_solve_wit_1.

End VC_Correct.
