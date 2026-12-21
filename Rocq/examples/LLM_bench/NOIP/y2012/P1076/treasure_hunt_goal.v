From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2012.P1076 Require Import treasure_hunt_c_program.
From SimpleC.Verification Require Import array2_strategy_goal.
From SimpleC.Verification Require Import array2_strategy_proof.
From SimpleC.EE.LLM_bench.NOIP.y2012.P1076 Require Import treasure_hunt_c_program_spec.
Import treasure_hunt_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2012.P1076.treasure_hunt_lib.
Local Open Scope sac_scope.

(*----- Function treasure_hunt -----*)

Definition treasure_hunt_safety_wit_1 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z)  (PreH1 : (0 <= start)) (PreH2 : (start < m)) (PreH3 : (TreasureBuilding n m ss xs )),
  ((( &( "floor" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  (IntArray2.full stairs n m ss )
  **  (IntArray2.full signs n m xs )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition treasure_hunt_safety_wit_2 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z)  (PreH1 : (0 <= start)) (PreH2 : (start < m)) (PreH3 : (TreasureBuilding n m ss xs )),
  ((( &( "answer" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  (IntArray2.full stairs n m ss )
  **  (IntArray2.full signs n m xs )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition treasure_hunt_safety_wit_3 :=
(
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (floor: Z) (pos: Z) (answer: Z)  (PreH1 : (floor < n)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor <= n)) (PreH6 : (0 <= pos)) (PreH7 : (pos < m)) (PreH8 : (0 <= answer)) (PreH9 : (answer < 20123)) (PreH10 : (TreasureJourney ss xs m start floor pos answer )) (PreH11 : (TreasureBuilding n m ss xs )),
  ((( &( "base" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray2.full stairs n m ss )
  **  (IntArray2.full signs n m xs )
|--
  “ ((floor * m ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (floor * m )) ”
) \/
(
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (floor: Z) (pos: Z) (answer: Z)  (PreH1 : (floor < n)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor <= n)) (PreH6 : (0 <= pos)) (PreH7 : (pos < m)) (PreH8 : (0 <= answer)) (PreH9 : (answer < 20123)) (PreH10 : (TreasureJourney ss xs m start floor pos answer )) (PreH11 : (TreasureBuilding n m ss xs )),
  ((( &( "base" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray2.full stairs n m ss )
  **  (IntArray2.full signs n m xs )
|--
  “ ((floor * m ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (floor * m )) ”
).

Definition treasure_hunt_safety_wit_3_split_goal_1 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (floor: Z) (pos: Z) (answer: Z)  (PreH1 : (floor < n)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor <= n)) (PreH6 : (0 <= pos)) (PreH7 : (pos < m)) (PreH8 : (0 <= answer)) (PreH9 : (answer < 20123)) (PreH10 : (TreasureJourney ss xs m start floor pos answer )) (PreH11 : (TreasureBuilding n m ss xs )),
  ((( &( "base" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray2.full stairs n m ss )
  **  (IntArray2.full signs n m xs )
|--
  “ ((floor * m ) <= INT_MAX) ”
.

Definition treasure_hunt_safety_wit_3_split_goal_2 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (floor: Z) (pos: Z) (answer: Z)  (PreH1 : (floor < n)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor <= n)) (PreH6 : (0 <= pos)) (PreH7 : (pos < m)) (PreH8 : (0 <= answer)) (PreH9 : (answer < 20123)) (PreH10 : (TreasureJourney ss xs m start floor pos answer )) (PreH11 : (TreasureBuilding n m ss xs )),
  ((( &( "base" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray2.full stairs n m ss )
  **  (IntArray2.full signs n m xs )
|--
  “ ((INT_MIN) <= (floor * m )) ”
.

Definition treasure_hunt_safety_wit_4 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (floor: Z) (pos: Z) (answer: Z)  (PreH1 : (floor < n)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor <= n)) (PreH6 : (0 <= pos)) (PreH7 : (pos < m)) (PreH8 : (0 <= answer)) (PreH9 : (answer < 20123)) (PreH10 : (TreasureJourney ss xs m start floor pos answer )) (PreH11 : (TreasureBuilding n m ss xs )),
  ((( &( "count" ) )) # Int  |->_)
  **  ((( &( "base" ) )) # Int  |-> (floor * m ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray2.full stairs n m ss )
  **  (IntArray2.full signs n m xs )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition treasure_hunt_safety_wit_5 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (floor: Z) (pos: Z) (answer: Z)  (PreH1 : (floor < n)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor <= n)) (PreH6 : (0 <= pos)) (PreH7 : (pos < m)) (PreH8 : (0 <= answer)) (PreH9 : (answer < 20123)) (PreH10 : (TreasureJourney ss xs m start floor pos answer )) (PreH11 : (TreasureBuilding n m ss xs )),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "count" ) )) # Int  |-> 0)
  **  ((( &( "base" ) )) # Int  |-> (floor * m ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray2.full stairs n m ss )
  **  (IntArray2.full signs n m xs )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition treasure_hunt_safety_wit_6 :=
(
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (floor: Z) (base: Z) (pos: Z) (answer: Z) (j: Z) (count: Z)  (PreH1 : (j < m)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer < 20123)) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (0 <= count)) (PreH14 : (count <= j)) (PreH15 : (count = (sum (((@sublist Z) (0) (j) (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))))) (PreH16 : (TreasureJourney ss xs m start floor pos answer )) (PreH17 : (TreasureBuilding n m ss xs )),
  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
|--
  “ ((count + (Znth ((base + j ) - base ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (count + (Znth ((base + j ) - base ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) 0) )) ”
) \/
(
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (floor: Z) (base: Z) (pos: Z) (answer: Z) (j: Z) (count: Z)  (PreH1 : (j < m)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer < 20123)) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (0 <= count)) (PreH14 : (count <= j)) (PreH15 : (count = (sum (((@sublist Z) (0) (j) (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))))) (PreH16 : (TreasureJourney ss xs m start floor pos answer )) (PreH17 : (TreasureBuilding n m ss xs )),
  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
|--
  “ ((count + (Znth ((base + j ) - base ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (count + (Znth ((base + j ) - base ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) 0) )) ”
).

Definition treasure_hunt_safety_wit_6_split_goal_1 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (floor: Z) (base: Z) (pos: Z) (answer: Z) (j: Z) (count: Z)  (PreH1 : (j < m)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer < 20123)) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (0 <= count)) (PreH14 : (count <= j)) (PreH15 : (count = (sum (((@sublist Z) (0) (j) (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))))) (PreH16 : (TreasureJourney ss xs m start floor pos answer )) (PreH17 : (TreasureBuilding n m ss xs )),
  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
|--
  “ ((count + (Znth ((base + j ) - base ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) 0) ) <= INT_MAX) ”
.

Definition treasure_hunt_safety_wit_6_split_goal_2 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (floor: Z) (base: Z) (pos: Z) (answer: Z) (j: Z) (count: Z)  (PreH1 : (j < m)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer < 20123)) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (0 <= count)) (PreH14 : (count <= j)) (PreH15 : (count = (sum (((@sublist Z) (0) (j) (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))))) (PreH16 : (TreasureJourney ss xs m start floor pos answer )) (PreH17 : (TreasureBuilding n m ss xs )),
  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
|--
  “ ((INT_MIN) <= (count + (Znth ((base + j ) - base ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) 0) )) ”
.

Definition treasure_hunt_safety_wit_7 :=
(
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (floor: Z) (base: Z) (pos: Z) (answer: Z) (j: Z) (count: Z)  (PreH1 : (j < m)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer < 20123)) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (0 <= count)) (PreH14 : (count <= j)) (PreH15 : (count = (sum (((@sublist Z) (0) (j) (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))))) (PreH16 : (TreasureJourney ss xs m start floor pos answer )) (PreH17 : (TreasureBuilding n m ss xs )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
|--
  “ ((base + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (base + j )) ”
) \/
(
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (floor: Z) (base: Z) (pos: Z) (answer: Z) (j: Z) (count: Z)  (PreH1 : (j < m)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer < 20123)) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (0 <= count)) (PreH14 : (count <= j)) (PreH15 : (count = (sum (((@sublist Z) (0) (j) (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))))) (PreH16 : (TreasureJourney ss xs m start floor pos answer )) (PreH17 : (TreasureBuilding n m ss xs )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
|--
  “ ((base + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (base + j )) ”
).

Definition treasure_hunt_safety_wit_7_split_goal_1 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (floor: Z) (base: Z) (pos: Z) (answer: Z) (j: Z) (count: Z)  (PreH1 : (j < m)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer < 20123)) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (0 <= count)) (PreH14 : (count <= j)) (PreH15 : (count = (sum (((@sublist Z) (0) (j) (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))))) (PreH16 : (TreasureJourney ss xs m start floor pos answer )) (PreH17 : (TreasureBuilding n m ss xs )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
|--
  “ ((base + j ) <= INT_MAX) ”
.

Definition treasure_hunt_safety_wit_7_split_goal_2 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (floor: Z) (base: Z) (pos: Z) (answer: Z) (j: Z) (count: Z)  (PreH1 : (j < m)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer < 20123)) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (0 <= count)) (PreH14 : (count <= j)) (PreH15 : (count = (sum (((@sublist Z) (0) (j) (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))))) (PreH16 : (TreasureJourney ss xs m start floor pos answer )) (PreH17 : (TreasureBuilding n m ss xs )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
|--
  “ ((INT_MIN) <= (base + j )) ”
.

Definition treasure_hunt_safety_wit_8 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (floor: Z) (base: Z) (pos: Z) (answer: Z) (j: Z) (count: Z)  (PreH1 : (j < m)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer < 20123)) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (0 <= count)) (PreH14 : (count <= j)) (PreH15 : (count = (sum (((@sublist Z) (0) (j) (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))))) (PreH16 : (TreasureJourney ss xs m start floor pos answer )) (PreH17 : (TreasureBuilding n m ss xs )),
  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> (count + (Znth ((base + j ) - base ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) 0) ))
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition treasure_hunt_safety_wit_9 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (floor: Z) (base: Z) (pos: Z) (answer: Z) (j: Z) (count: Z)  (PreH1 : (j < m)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer < 20123)) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (0 <= count)) (PreH14 : (count <= j)) (PreH15 : (count = (sum (((@sublist Z) (0) (j) (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))))) (PreH16 : (TreasureJourney ss xs m start floor pos answer )) (PreH17 : (TreasureBuilding n m ss xs )),
  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> (count + (Znth ((base + j ) - base ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) 0) ))
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition treasure_hunt_safety_wit_10 :=
(
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (floor: Z) (base: Z) (pos: Z) (answer: Z) (j: Z) (count: Z)  (PreH1 : (j >= m)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer < 20123)) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (0 <= count)) (PreH14 : (count <= j)) (PreH15 : (count = (sum (((@sublist Z) (0) (j) (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))))) (PreH16 : (TreasureJourney ss xs m start floor pos answer )) (PreH17 : (TreasureBuilding n m ss xs )),
  ((( &( "x" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
|--
  “ ((base + pos ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (base + pos )) ”
) \/
(
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (floor: Z) (base: Z) (pos: Z) (answer: Z) (j: Z) (count: Z)  (PreH1 : (j >= m)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer < 20123)) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (0 <= count)) (PreH14 : (count <= j)) (PreH15 : (count = (sum (((@sublist Z) (0) (j) (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))))) (PreH16 : (TreasureJourney ss xs m start floor pos answer )) (PreH17 : (TreasureBuilding n m ss xs )),
  ((( &( "x" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
|--
  “ ((base + pos ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (base + pos )) ”
).

Definition treasure_hunt_safety_wit_10_split_goal_1 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (floor: Z) (base: Z) (pos: Z) (answer: Z) (j: Z) (count: Z)  (PreH1 : (j >= m)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer < 20123)) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (0 <= count)) (PreH14 : (count <= j)) (PreH15 : (count = (sum (((@sublist Z) (0) (j) (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))))) (PreH16 : (TreasureJourney ss xs m start floor pos answer )) (PreH17 : (TreasureBuilding n m ss xs )),
  ((( &( "x" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
|--
  “ ((base + pos ) <= INT_MAX) ”
.

Definition treasure_hunt_safety_wit_10_split_goal_2 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (floor: Z) (base: Z) (pos: Z) (answer: Z) (j: Z) (count: Z)  (PreH1 : (j >= m)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer < 20123)) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (0 <= count)) (PreH14 : (count <= j)) (PreH15 : (count = (sum (((@sublist Z) (0) (j) (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))))) (PreH16 : (TreasureJourney ss xs m start floor pos answer )) (PreH17 : (TreasureBuilding n m ss xs )),
  ((( &( "x" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
|--
  “ ((INT_MIN) <= (base + pos )) ”
.

Definition treasure_hunt_safety_wit_11 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (floor: Z) (base: Z) (pos: Z) (answer: Z) (j: Z) (count: Z)  (PreH1 : (j >= m)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer < 20123)) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (0 <= count)) (PreH14 : (count <= j)) (PreH15 : (count = (sum (((@sublist Z) (0) (j) (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))))) (PreH16 : (TreasureJourney ss xs m start floor pos answer )) (PreH17 : (TreasureBuilding n m ss xs )),
  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
  **  ((( &( "x" ) )) # Int  |-> (Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
|--
  “ (((answer + (Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) ) <> (INT_MIN)) \/ (20123 <> (-1))) ”
  &&  “ (20123 <> 0) ”
.

Definition treasure_hunt_safety_wit_12 :=
(
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (floor: Z) (base: Z) (pos: Z) (answer: Z) (j: Z) (count: Z)  (PreH1 : (j >= m)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer < 20123)) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (0 <= count)) (PreH14 : (count <= j)) (PreH15 : (count = (sum (((@sublist Z) (0) (j) (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))))) (PreH16 : (TreasureJourney ss xs m start floor pos answer )) (PreH17 : (TreasureBuilding n m ss xs )),
  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
  **  ((( &( "x" ) )) # Int  |-> (Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
|--
  “ ((answer + (Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (answer + (Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) )) ”
) \/
(
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (floor: Z) (base: Z) (pos: Z) (answer: Z) (j: Z) (count: Z)  (PreH1 : (j >= m)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer < 20123)) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (0 <= count)) (PreH14 : (count <= j)) (PreH15 : (count = (sum (((@sublist Z) (0) (j) (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))))) (PreH16 : (TreasureJourney ss xs m start floor pos answer )) (PreH17 : (TreasureBuilding n m ss xs )),
  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
  **  ((( &( "x" ) )) # Int  |-> (Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
|--
  “ ((answer + (Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (answer + (Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) )) ”
).

Definition treasure_hunt_safety_wit_12_split_goal_1 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (floor: Z) (base: Z) (pos: Z) (answer: Z) (j: Z) (count: Z)  (PreH1 : (j >= m)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer < 20123)) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (0 <= count)) (PreH14 : (count <= j)) (PreH15 : (count = (sum (((@sublist Z) (0) (j) (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))))) (PreH16 : (TreasureJourney ss xs m start floor pos answer )) (PreH17 : (TreasureBuilding n m ss xs )),
  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
  **  ((( &( "x" ) )) # Int  |-> (Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
|--
  “ ((answer + (Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) ) <= INT_MAX) ”
.

Definition treasure_hunt_safety_wit_12_split_goal_2 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (floor: Z) (base: Z) (pos: Z) (answer: Z) (j: Z) (count: Z)  (PreH1 : (j >= m)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer < 20123)) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (0 <= count)) (PreH14 : (count <= j)) (PreH15 : (count = (sum (((@sublist Z) (0) (j) (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))))) (PreH16 : (TreasureJourney ss xs m start floor pos answer )) (PreH17 : (TreasureBuilding n m ss xs )),
  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
  **  ((( &( "x" ) )) # Int  |-> (Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
|--
  “ ((INT_MIN) <= (answer + (Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) )) ”
.

Definition treasure_hunt_safety_wit_13 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (floor: Z) (base: Z) (pos: Z) (answer: Z) (j: Z) (count: Z)  (PreH1 : (j >= m)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer < 20123)) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (0 <= count)) (PreH14 : (count <= j)) (PreH15 : (count = (sum (((@sublist Z) (0) (j) (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))))) (PreH16 : (TreasureJourney ss xs m start floor pos answer )) (PreH17 : (TreasureBuilding n m ss xs )),
  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
  **  ((( &( "x" ) )) # Int  |-> (Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
|--
  “ (20123 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 20123) ”
.

Definition treasure_hunt_safety_wit_14 :=
(
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (floor: Z) (base: Z) (pos: Z) (answer: Z) (j: Z) (count: Z)  (PreH1 : (j >= m)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer < 20123)) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (0 <= count)) (PreH14 : (count <= j)) (PreH15 : (count = (sum (((@sublist Z) (0) (j) (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))))) (PreH16 : (TreasureJourney ss xs m start floor pos answer )) (PreH17 : (TreasureBuilding n m ss xs )),
  ((( &( "need" ) )) # Int  |->_)
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
  **  ((( &( "x" ) )) # Int  |-> (Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "answer" ) )) # Int  |-> ((answer + (Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) ) % ( 20123 ) ))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
|--
  “ (((((Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) - 1 ) % ( count ) ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) - 1 ) % ( count ) ) + 1 )) ”
) \/
(
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (floor: Z) (base: Z) (pos: Z) (answer: Z) (j: Z) (count: Z)  (PreH1 : (j >= m)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer < 20123)) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (0 <= count)) (PreH14 : (count <= j)) (PreH15 : (count = (sum (((@sublist Z) (0) (j) (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))))) (PreH16 : (TreasureJourney ss xs m start floor pos answer )) (PreH17 : (TreasureBuilding n m ss xs )),
  ((( &( "need" ) )) # Int  |->_)
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
  **  ((( &( "x" ) )) # Int  |-> (Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "answer" ) )) # Int  |-> ((answer + (Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) ) % ( 20123 ) ))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
|--
  “ (((((Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) - 1 ) % ( count ) ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) - 1 ) % ( count ) ) + 1 )) ”
).

Definition treasure_hunt_safety_wit_14_split_goal_1 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (floor: Z) (base: Z) (pos: Z) (answer: Z) (j: Z) (count: Z)  (PreH1 : (j >= m)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer < 20123)) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (0 <= count)) (PreH14 : (count <= j)) (PreH15 : (count = (sum (((@sublist Z) (0) (j) (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))))) (PreH16 : (TreasureJourney ss xs m start floor pos answer )) (PreH17 : (TreasureBuilding n m ss xs )),
  ((( &( "need" ) )) # Int  |->_)
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
  **  ((( &( "x" ) )) # Int  |-> (Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "answer" ) )) # Int  |-> ((answer + (Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) ) % ( 20123 ) ))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
|--
  “ (((((Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) - 1 ) % ( count ) ) + 1 ) <= INT_MAX) ”
.

Definition treasure_hunt_safety_wit_14_split_goal_2 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (floor: Z) (base: Z) (pos: Z) (answer: Z) (j: Z) (count: Z)  (PreH1 : (j >= m)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer < 20123)) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (0 <= count)) (PreH14 : (count <= j)) (PreH15 : (count = (sum (((@sublist Z) (0) (j) (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))))) (PreH16 : (TreasureJourney ss xs m start floor pos answer )) (PreH17 : (TreasureBuilding n m ss xs )),
  ((( &( "need" ) )) # Int  |->_)
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
  **  ((( &( "x" ) )) # Int  |-> (Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "answer" ) )) # Int  |-> ((answer + (Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) ) % ( 20123 ) ))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
|--
  “ ((INT_MIN) <= ((((Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) - 1 ) % ( count ) ) + 1 )) ”
.

Definition treasure_hunt_safety_wit_15 :=
(
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (floor: Z) (base: Z) (pos: Z) (answer: Z) (j: Z) (count: Z)  (PreH1 : (j >= m)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer < 20123)) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (0 <= count)) (PreH14 : (count <= j)) (PreH15 : (count = (sum (((@sublist Z) (0) (j) (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))))) (PreH16 : (TreasureJourney ss xs m start floor pos answer )) (PreH17 : (TreasureBuilding n m ss xs )),
  ((( &( "need" ) )) # Int  |->_)
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
  **  ((( &( "x" ) )) # Int  |-> (Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "answer" ) )) # Int  |-> ((answer + (Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) ) % ( 20123 ) ))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
|--
  “ ((((Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) - 1 ) <> (INT_MIN)) \/ (count <> (-1))) ”
  &&  “ (count <> 0) ”
) \/
(
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (floor: Z) (base: Z) (pos: Z) (answer: Z) (j: Z) (count: Z)  (PreH1 : (j >= m)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer < 20123)) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (0 <= count)) (PreH14 : (count <= j)) (PreH15 : (count = (sum (((@sublist Z) (0) (j) (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))))) (PreH16 : (TreasureJourney ss xs m start floor pos answer )) (PreH17 : (TreasureBuilding n m ss xs )),
  ((( &( "need" ) )) # Int  |->_)
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
  **  ((( &( "x" ) )) # Int  |-> (Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "answer" ) )) # Int  |-> ((answer + (Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) ) % ( 20123 ) ))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
|--
  “ ((((Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) - 1 ) <> (INT_MIN)) \/ (count <> (-1))) ”
  &&  “ (count <> 0) ”
).

Definition treasure_hunt_safety_wit_15_split_goal_1 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (floor: Z) (base: Z) (pos: Z) (answer: Z) (j: Z) (count: Z)  (PreH1 : (j >= m)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer < 20123)) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (0 <= count)) (PreH14 : (count <= j)) (PreH15 : (count = (sum (((@sublist Z) (0) (j) (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))))) (PreH16 : (TreasureJourney ss xs m start floor pos answer )) (PreH17 : (TreasureBuilding n m ss xs )),
  ((( &( "need" ) )) # Int  |->_)
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
  **  ((( &( "x" ) )) # Int  |-> (Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "answer" ) )) # Int  |-> ((answer + (Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) ) % ( 20123 ) ))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
|--
  “ ((((Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) - 1 ) <> (INT_MIN)) \/ (count <> (-1))) ”
.

Definition treasure_hunt_safety_wit_15_split_goal_2 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (floor: Z) (base: Z) (pos: Z) (answer: Z) (j: Z) (count: Z)  (PreH1 : (j >= m)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer < 20123)) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (0 <= count)) (PreH14 : (count <= j)) (PreH15 : (count = (sum (((@sublist Z) (0) (j) (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))))) (PreH16 : (TreasureJourney ss xs m start floor pos answer )) (PreH17 : (TreasureBuilding n m ss xs )),
  ((( &( "need" ) )) # Int  |->_)
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
  **  ((( &( "x" ) )) # Int  |-> (Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "answer" ) )) # Int  |-> ((answer + (Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) ) % ( 20123 ) ))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
|--
  “ (count <> 0) ”
.

Definition treasure_hunt_safety_wit_16 :=
(
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (floor: Z) (base: Z) (pos: Z) (answer: Z) (j: Z) (count: Z)  (PreH1 : (j >= m)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer < 20123)) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (0 <= count)) (PreH14 : (count <= j)) (PreH15 : (count = (sum (((@sublist Z) (0) (j) (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))))) (PreH16 : (TreasureJourney ss xs m start floor pos answer )) (PreH17 : (TreasureBuilding n m ss xs )),
  ((( &( "need" ) )) # Int  |->_)
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
  **  ((( &( "x" ) )) # Int  |-> (Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "answer" ) )) # Int  |-> ((answer + (Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) ) % ( 20123 ) ))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
|--
  “ (((Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) - 1 )) ”
) \/
(
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (floor: Z) (base: Z) (pos: Z) (answer: Z) (j: Z) (count: Z)  (PreH1 : (j >= m)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer < 20123)) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (0 <= count)) (PreH14 : (count <= j)) (PreH15 : (count = (sum (((@sublist Z) (0) (j) (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))))) (PreH16 : (TreasureJourney ss xs m start floor pos answer )) (PreH17 : (TreasureBuilding n m ss xs )),
  ((( &( "need" ) )) # Int  |->_)
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
  **  ((( &( "x" ) )) # Int  |-> (Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "answer" ) )) # Int  |-> ((answer + (Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) ) % ( 20123 ) ))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
|--
  “ (((Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) - 1 )) ”
).

Definition treasure_hunt_safety_wit_16_split_goal_1 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (floor: Z) (base: Z) (pos: Z) (answer: Z) (j: Z) (count: Z)  (PreH1 : (j >= m)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer < 20123)) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (0 <= count)) (PreH14 : (count <= j)) (PreH15 : (count = (sum (((@sublist Z) (0) (j) (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))))) (PreH16 : (TreasureJourney ss xs m start floor pos answer )) (PreH17 : (TreasureBuilding n m ss xs )),
  ((( &( "need" ) )) # Int  |->_)
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
  **  ((( &( "x" ) )) # Int  |-> (Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "answer" ) )) # Int  |-> ((answer + (Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) ) % ( 20123 ) ))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
|--
  “ (((Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) - 1 ) <= INT_MAX) ”
.

Definition treasure_hunt_safety_wit_16_split_goal_2 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (floor: Z) (base: Z) (pos: Z) (answer: Z) (j: Z) (count: Z)  (PreH1 : (j >= m)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer < 20123)) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (0 <= count)) (PreH14 : (count <= j)) (PreH15 : (count = (sum (((@sublist Z) (0) (j) (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))))) (PreH16 : (TreasureJourney ss xs m start floor pos answer )) (PreH17 : (TreasureBuilding n m ss xs )),
  ((( &( "need" ) )) # Int  |->_)
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
  **  ((( &( "x" ) )) # Int  |-> (Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "answer" ) )) # Int  |-> ((answer + (Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) ) % ( 20123 ) ))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
|--
  “ ((INT_MIN) <= ((Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) - 1 )) ”
.

Definition treasure_hunt_safety_wit_17 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (floor: Z) (base: Z) (pos: Z) (answer: Z) (j: Z) (count: Z)  (PreH1 : (j >= m)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer < 20123)) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (0 <= count)) (PreH14 : (count <= j)) (PreH15 : (count = (sum (((@sublist Z) (0) (j) (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))))) (PreH16 : (TreasureJourney ss xs m start floor pos answer )) (PreH17 : (TreasureBuilding n m ss xs )),
  ((( &( "need" ) )) # Int  |->_)
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
  **  ((( &( "x" ) )) # Int  |-> (Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "answer" ) )) # Int  |-> ((answer + (Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) ) % ( 20123 ) ))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition treasure_hunt_safety_wit_18 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (floor: Z) (base: Z) (pos: Z) (answer: Z) (j: Z) (count: Z)  (PreH1 : (j >= m)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer < 20123)) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (0 <= count)) (PreH14 : (count <= j)) (PreH15 : (count = (sum (((@sublist Z) (0) (j) (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))))) (PreH16 : (TreasureJourney ss xs m start floor pos answer )) (PreH17 : (TreasureBuilding n m ss xs )),
  ((( &( "need" ) )) # Int  |->_)
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
  **  ((( &( "x" ) )) # Int  |-> (Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "answer" ) )) # Int  |-> ((answer + (Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) ) % ( 20123 ) ))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition treasure_hunt_safety_wit_19 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (floor: Z) (base: Z) (pos: Z) (answer: Z) (j: Z) (count: Z)  (PreH1 : (j >= m)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer < 20123)) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (0 <= count)) (PreH14 : (count <= j)) (PreH15 : (count = (sum (((@sublist Z) (0) (j) (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))))) (PreH16 : (TreasureJourney ss xs m start floor pos answer )) (PreH17 : (TreasureBuilding n m ss xs )),
  ((( &( "offset" ) )) # Int  |->_)
  **  ((( &( "need" ) )) # Int  |-> ((((Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) - 1 ) % ( count ) ) + 1 ))
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
  **  ((( &( "x" ) )) # Int  |-> (Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "answer" ) )) # Int  |-> ((answer + (Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) ) % ( 20123 ) ))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition treasure_hunt_safety_wit_20 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (oldkey: Z) (floor: Z) (base: Z) (pos: Z) (x: Z) (answer: Z) (j: Z) (count: Z) (offset: Z) (need: Z)  (PreH1 : (0 <= start)) (PreH2 : (start < m)) (PreH3 : (0 <= floor)) (PreH4 : (floor < n)) (PreH5 : (base = (floor * m ))) (PreH6 : (0 <= pos)) (PreH7 : (pos < m)) (PreH8 : (0 <= oldkey)) (PreH9 : (oldkey < 20123)) (PreH10 : (TreasureJourney ss xs m start floor pos oldkey )) (PreH11 : (1 <= x)) (PreH12 : (x <= 1000000)) (PreH13 : (x = ((@Znth Z) (pos) (((@Znth (@list Z)) (floor) (xs) ((@nil Z)))) (0)))) (PreH14 : (answer = ((oldkey + x ) % ( 20123 ) ))) (PreH15 : (0 <= answer)) (PreH16 : (answer < 20123)) (PreH17 : (j = m)) (PreH18 : (count = (sum (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))) (PreH19 : (1 <= count)) (PreH20 : (count <= m)) (PreH21 : (0 <= offset)) (PreH22 : (offset <= m)) (PreH23 : (0 <= need)) (PreH24 : (need <= count)) (PreH25 : (0 <= ((pos + offset ) % ( m ) ))) (PreH26 : (((pos + offset ) % ( m ) ) < m)) (PreH27 : (need = ((((x - 1 ) % ( count ) ) + 1 ) - (CircularStairCount (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (m) (pos) (offset)) ))) (PreH28 : ((need = 0) -> ((1 <= offset) /\ (((@Znth Z) ((((pos + offset ) - 1 ) % ( m ) )) (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (0)) = 1)))) (PreH29 : (TreasureBuilding n m ss xs )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "offset" ) )) # Int  |-> offset)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition treasure_hunt_safety_wit_21 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (oldkey: Z) (floor: Z) (base: Z) (pos: Z) (x: Z) (answer: Z) (j: Z) (count: Z) (offset: Z) (need: Z)  (PreH1 : (need > 0)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= oldkey)) (PreH10 : (oldkey < 20123)) (PreH11 : (TreasureJourney ss xs m start floor pos oldkey )) (PreH12 : (1 <= x)) (PreH13 : (x <= 1000000)) (PreH14 : (x = ((@Znth Z) (pos) (((@Znth (@list Z)) (floor) (xs) ((@nil Z)))) (0)))) (PreH15 : (answer = ((oldkey + x ) % ( 20123 ) ))) (PreH16 : (0 <= answer)) (PreH17 : (answer < 20123)) (PreH18 : (j = m)) (PreH19 : (count = (sum (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))) (PreH20 : (1 <= count)) (PreH21 : (count <= m)) (PreH22 : (0 <= offset)) (PreH23 : (offset <= m)) (PreH24 : (0 <= need)) (PreH25 : (need <= count)) (PreH26 : (0 <= ((pos + offset ) % ( m ) ))) (PreH27 : (((pos + offset ) % ( m ) ) < m)) (PreH28 : (need = ((((x - 1 ) % ( count ) ) + 1 ) - (CircularStairCount (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (m) (pos) (offset)) ))) (PreH29 : ((need = 0) -> ((1 <= offset) /\ (((@Znth Z) ((((pos + offset ) - 1 ) % ( m ) )) (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (0)) = 1)))) (PreH30 : (TreasureBuilding n m ss xs )),
  ((( &( "room" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "offset" ) )) # Int  |-> offset)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
|--
  “ (((pos + offset ) <> (INT_MIN)) \/ (m <> (-1))) ”
  &&  “ (m <> 0) ”
.

Definition treasure_hunt_safety_wit_22 :=
(
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (oldkey: Z) (floor: Z) (base: Z) (pos: Z) (x: Z) (answer: Z) (j: Z) (count: Z) (offset: Z) (need: Z)  (PreH1 : (need > 0)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= oldkey)) (PreH10 : (oldkey < 20123)) (PreH11 : (TreasureJourney ss xs m start floor pos oldkey )) (PreH12 : (1 <= x)) (PreH13 : (x <= 1000000)) (PreH14 : (x = ((@Znth Z) (pos) (((@Znth (@list Z)) (floor) (xs) ((@nil Z)))) (0)))) (PreH15 : (answer = ((oldkey + x ) % ( 20123 ) ))) (PreH16 : (0 <= answer)) (PreH17 : (answer < 20123)) (PreH18 : (j = m)) (PreH19 : (count = (sum (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))) (PreH20 : (1 <= count)) (PreH21 : (count <= m)) (PreH22 : (0 <= offset)) (PreH23 : (offset <= m)) (PreH24 : (0 <= need)) (PreH25 : (need <= count)) (PreH26 : (0 <= ((pos + offset ) % ( m ) ))) (PreH27 : (((pos + offset ) % ( m ) ) < m)) (PreH28 : (need = ((((x - 1 ) % ( count ) ) + 1 ) - (CircularStairCount (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (m) (pos) (offset)) ))) (PreH29 : ((need = 0) -> ((1 <= offset) /\ (((@Znth Z) ((((pos + offset ) - 1 ) % ( m ) )) (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (0)) = 1)))) (PreH30 : (TreasureBuilding n m ss xs )),
  ((( &( "room" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "offset" ) )) # Int  |-> offset)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
|--
  “ ((pos + offset ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (pos + offset )) ”
) \/
(
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (oldkey: Z) (floor: Z) (base: Z) (pos: Z) (x: Z) (answer: Z) (j: Z) (count: Z) (offset: Z) (need: Z)  (PreH1 : (need > 0)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= oldkey)) (PreH10 : (oldkey < 20123)) (PreH11 : (TreasureJourney ss xs m start floor pos oldkey )) (PreH12 : (1 <= x)) (PreH13 : (x <= 1000000)) (PreH14 : (x = ((@Znth Z) (pos) (((@Znth (@list Z)) (floor) (xs) ((@nil Z)))) (0)))) (PreH15 : (answer = ((oldkey + x ) % ( 20123 ) ))) (PreH16 : (0 <= answer)) (PreH17 : (answer < 20123)) (PreH18 : (j = m)) (PreH19 : (count = (sum (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))) (PreH20 : (1 <= count)) (PreH21 : (count <= m)) (PreH22 : (0 <= offset)) (PreH23 : (offset <= m)) (PreH24 : (0 <= need)) (PreH25 : (need <= count)) (PreH26 : (0 <= ((pos + offset ) % ( m ) ))) (PreH27 : (((pos + offset ) % ( m ) ) < m)) (PreH28 : (need = ((((x - 1 ) % ( count ) ) + 1 ) - (CircularStairCount (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (m) (pos) (offset)) ))) (PreH29 : ((need = 0) -> ((1 <= offset) /\ (((@Znth Z) ((((pos + offset ) - 1 ) % ( m ) )) (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (0)) = 1)))) (PreH30 : (TreasureBuilding n m ss xs )),
  ((( &( "room" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "offset" ) )) # Int  |-> offset)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
|--
  “ ((pos + offset ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (pos + offset )) ”
).

Definition treasure_hunt_safety_wit_22_split_goal_1 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (oldkey: Z) (floor: Z) (base: Z) (pos: Z) (x: Z) (answer: Z) (j: Z) (count: Z) (offset: Z) (need: Z)  (PreH1 : (need > 0)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= oldkey)) (PreH10 : (oldkey < 20123)) (PreH11 : (TreasureJourney ss xs m start floor pos oldkey )) (PreH12 : (1 <= x)) (PreH13 : (x <= 1000000)) (PreH14 : (x = ((@Znth Z) (pos) (((@Znth (@list Z)) (floor) (xs) ((@nil Z)))) (0)))) (PreH15 : (answer = ((oldkey + x ) % ( 20123 ) ))) (PreH16 : (0 <= answer)) (PreH17 : (answer < 20123)) (PreH18 : (j = m)) (PreH19 : (count = (sum (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))) (PreH20 : (1 <= count)) (PreH21 : (count <= m)) (PreH22 : (0 <= offset)) (PreH23 : (offset <= m)) (PreH24 : (0 <= need)) (PreH25 : (need <= count)) (PreH26 : (0 <= ((pos + offset ) % ( m ) ))) (PreH27 : (((pos + offset ) % ( m ) ) < m)) (PreH28 : (need = ((((x - 1 ) % ( count ) ) + 1 ) - (CircularStairCount (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (m) (pos) (offset)) ))) (PreH29 : ((need = 0) -> ((1 <= offset) /\ (((@Znth Z) ((((pos + offset ) - 1 ) % ( m ) )) (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (0)) = 1)))) (PreH30 : (TreasureBuilding n m ss xs )),
  ((( &( "room" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "offset" ) )) # Int  |-> offset)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
|--
  “ ((pos + offset ) <= INT_MAX) ”
.

Definition treasure_hunt_safety_wit_22_split_goal_2 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (oldkey: Z) (floor: Z) (base: Z) (pos: Z) (x: Z) (answer: Z) (j: Z) (count: Z) (offset: Z) (need: Z)  (PreH1 : (need > 0)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= oldkey)) (PreH10 : (oldkey < 20123)) (PreH11 : (TreasureJourney ss xs m start floor pos oldkey )) (PreH12 : (1 <= x)) (PreH13 : (x <= 1000000)) (PreH14 : (x = ((@Znth Z) (pos) (((@Znth (@list Z)) (floor) (xs) ((@nil Z)))) (0)))) (PreH15 : (answer = ((oldkey + x ) % ( 20123 ) ))) (PreH16 : (0 <= answer)) (PreH17 : (answer < 20123)) (PreH18 : (j = m)) (PreH19 : (count = (sum (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))) (PreH20 : (1 <= count)) (PreH21 : (count <= m)) (PreH22 : (0 <= offset)) (PreH23 : (offset <= m)) (PreH24 : (0 <= need)) (PreH25 : (need <= count)) (PreH26 : (0 <= ((pos + offset ) % ( m ) ))) (PreH27 : (((pos + offset ) % ( m ) ) < m)) (PreH28 : (need = ((((x - 1 ) % ( count ) ) + 1 ) - (CircularStairCount (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (m) (pos) (offset)) ))) (PreH29 : ((need = 0) -> ((1 <= offset) /\ (((@Znth Z) ((((pos + offset ) - 1 ) % ( m ) )) (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (0)) = 1)))) (PreH30 : (TreasureBuilding n m ss xs )),
  ((( &( "room" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "offset" ) )) # Int  |-> offset)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
|--
  “ ((INT_MIN) <= (pos + offset )) ”
.

Definition treasure_hunt_safety_wit_23 :=
(
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (oldkey: Z) (floor: Z) (base: Z) (pos: Z) (x: Z) (answer: Z) (j: Z) (count: Z) (offset: Z) (need: Z)  (PreH1 : (need > 0)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= oldkey)) (PreH10 : (oldkey < 20123)) (PreH11 : (TreasureJourney ss xs m start floor pos oldkey )) (PreH12 : (1 <= x)) (PreH13 : (x <= 1000000)) (PreH14 : (x = ((@Znth Z) (pos) (((@Znth (@list Z)) (floor) (xs) ((@nil Z)))) (0)))) (PreH15 : (answer = ((oldkey + x ) % ( 20123 ) ))) (PreH16 : (0 <= answer)) (PreH17 : (answer < 20123)) (PreH18 : (j = m)) (PreH19 : (count = (sum (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))) (PreH20 : (1 <= count)) (PreH21 : (count <= m)) (PreH22 : (0 <= offset)) (PreH23 : (offset <= m)) (PreH24 : (0 <= need)) (PreH25 : (need <= count)) (PreH26 : (0 <= ((pos + offset ) % ( m ) ))) (PreH27 : (((pos + offset ) % ( m ) ) < m)) (PreH28 : (need = ((((x - 1 ) % ( count ) ) + 1 ) - (CircularStairCount (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (m) (pos) (offset)) ))) (PreH29 : ((need = 0) -> ((1 <= offset) /\ (((@Znth Z) ((((pos + offset ) - 1 ) % ( m ) )) (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (0)) = 1)))) (PreH30 : (TreasureBuilding n m ss xs )),
  ((( &( "room" ) )) # Int  |-> ((pos + offset ) % ( m ) ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "offset" ) )) # Int  |-> offset)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
|--
  “ ((base + ((pos + offset ) % ( m ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (base + ((pos + offset ) % ( m ) ) )) ”
) \/
(
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (oldkey: Z) (floor: Z) (base: Z) (pos: Z) (x: Z) (answer: Z) (j: Z) (count: Z) (offset: Z) (need: Z)  (PreH1 : (need > 0)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= oldkey)) (PreH10 : (oldkey < 20123)) (PreH11 : (TreasureJourney ss xs m start floor pos oldkey )) (PreH12 : (1 <= x)) (PreH13 : (x <= 1000000)) (PreH14 : (x = ((@Znth Z) (pos) (((@Znth (@list Z)) (floor) (xs) ((@nil Z)))) (0)))) (PreH15 : (answer = ((oldkey + x ) % ( 20123 ) ))) (PreH16 : (0 <= answer)) (PreH17 : (answer < 20123)) (PreH18 : (j = m)) (PreH19 : (count = (sum (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))) (PreH20 : (1 <= count)) (PreH21 : (count <= m)) (PreH22 : (0 <= offset)) (PreH23 : (offset <= m)) (PreH24 : (0 <= need)) (PreH25 : (need <= count)) (PreH26 : (0 <= ((pos + offset ) % ( m ) ))) (PreH27 : (((pos + offset ) % ( m ) ) < m)) (PreH28 : (need = ((((x - 1 ) % ( count ) ) + 1 ) - (CircularStairCount (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (m) (pos) (offset)) ))) (PreH29 : ((need = 0) -> ((1 <= offset) /\ (((@Znth Z) ((((pos + offset ) - 1 ) % ( m ) )) (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (0)) = 1)))) (PreH30 : (TreasureBuilding n m ss xs )),
  ((( &( "room" ) )) # Int  |-> ((pos + offset ) % ( m ) ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "offset" ) )) # Int  |-> offset)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
|--
  “ ((base + ((pos + offset ) % ( m ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (base + ((pos + offset ) % ( m ) ) )) ”
).

Definition treasure_hunt_safety_wit_23_split_goal_1 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (oldkey: Z) (floor: Z) (base: Z) (pos: Z) (x: Z) (answer: Z) (j: Z) (count: Z) (offset: Z) (need: Z)  (PreH1 : (need > 0)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= oldkey)) (PreH10 : (oldkey < 20123)) (PreH11 : (TreasureJourney ss xs m start floor pos oldkey )) (PreH12 : (1 <= x)) (PreH13 : (x <= 1000000)) (PreH14 : (x = ((@Znth Z) (pos) (((@Znth (@list Z)) (floor) (xs) ((@nil Z)))) (0)))) (PreH15 : (answer = ((oldkey + x ) % ( 20123 ) ))) (PreH16 : (0 <= answer)) (PreH17 : (answer < 20123)) (PreH18 : (j = m)) (PreH19 : (count = (sum (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))) (PreH20 : (1 <= count)) (PreH21 : (count <= m)) (PreH22 : (0 <= offset)) (PreH23 : (offset <= m)) (PreH24 : (0 <= need)) (PreH25 : (need <= count)) (PreH26 : (0 <= ((pos + offset ) % ( m ) ))) (PreH27 : (((pos + offset ) % ( m ) ) < m)) (PreH28 : (need = ((((x - 1 ) % ( count ) ) + 1 ) - (CircularStairCount (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (m) (pos) (offset)) ))) (PreH29 : ((need = 0) -> ((1 <= offset) /\ (((@Znth Z) ((((pos + offset ) - 1 ) % ( m ) )) (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (0)) = 1)))) (PreH30 : (TreasureBuilding n m ss xs )),
  ((( &( "room" ) )) # Int  |-> ((pos + offset ) % ( m ) ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "offset" ) )) # Int  |-> offset)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
|--
  “ ((base + ((pos + offset ) % ( m ) ) ) <= INT_MAX) ”
.

Definition treasure_hunt_safety_wit_23_split_goal_2 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (oldkey: Z) (floor: Z) (base: Z) (pos: Z) (x: Z) (answer: Z) (j: Z) (count: Z) (offset: Z) (need: Z)  (PreH1 : (need > 0)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= oldkey)) (PreH10 : (oldkey < 20123)) (PreH11 : (TreasureJourney ss xs m start floor pos oldkey )) (PreH12 : (1 <= x)) (PreH13 : (x <= 1000000)) (PreH14 : (x = ((@Znth Z) (pos) (((@Znth (@list Z)) (floor) (xs) ((@nil Z)))) (0)))) (PreH15 : (answer = ((oldkey + x ) % ( 20123 ) ))) (PreH16 : (0 <= answer)) (PreH17 : (answer < 20123)) (PreH18 : (j = m)) (PreH19 : (count = (sum (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))) (PreH20 : (1 <= count)) (PreH21 : (count <= m)) (PreH22 : (0 <= offset)) (PreH23 : (offset <= m)) (PreH24 : (0 <= need)) (PreH25 : (need <= count)) (PreH26 : (0 <= ((pos + offset ) % ( m ) ))) (PreH27 : (((pos + offset ) % ( m ) ) < m)) (PreH28 : (need = ((((x - 1 ) % ( count ) ) + 1 ) - (CircularStairCount (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (m) (pos) (offset)) ))) (PreH29 : ((need = 0) -> ((1 <= offset) /\ (((@Znth Z) ((((pos + offset ) - 1 ) % ( m ) )) (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (0)) = 1)))) (PreH30 : (TreasureBuilding n m ss xs )),
  ((( &( "room" ) )) # Int  |-> ((pos + offset ) % ( m ) ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "offset" ) )) # Int  |-> offset)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
|--
  “ ((INT_MIN) <= (base + ((pos + offset ) % ( m ) ) )) ”
.

Definition treasure_hunt_safety_wit_24 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (oldkey: Z) (floor: Z) (base: Z) (pos: Z) (x: Z) (answer: Z) (j: Z) (count: Z) (offset: Z) (need: Z)  (PreH1 : (need > 0)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= oldkey)) (PreH10 : (oldkey < 20123)) (PreH11 : (TreasureJourney ss xs m start floor pos oldkey )) (PreH12 : (1 <= x)) (PreH13 : (x <= 1000000)) (PreH14 : (x = ((@Znth Z) (pos) (((@Znth (@list Z)) (floor) (xs) ((@nil Z)))) (0)))) (PreH15 : (answer = ((oldkey + x ) % ( 20123 ) ))) (PreH16 : (0 <= answer)) (PreH17 : (answer < 20123)) (PreH18 : (j = m)) (PreH19 : (count = (sum (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))) (PreH20 : (1 <= count)) (PreH21 : (count <= m)) (PreH22 : (0 <= offset)) (PreH23 : (offset <= m)) (PreH24 : (0 <= need)) (PreH25 : (need <= count)) (PreH26 : (0 <= ((pos + offset ) % ( m ) ))) (PreH27 : (((pos + offset ) % ( m ) ) < m)) (PreH28 : (need = ((((x - 1 ) % ( count ) ) + 1 ) - (CircularStairCount (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (m) (pos) (offset)) ))) (PreH29 : ((need = 0) -> ((1 <= offset) /\ (((@Znth Z) ((((pos + offset ) - 1 ) % ( m ) )) (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (0)) = 1)))) (PreH30 : (TreasureBuilding n m ss xs )),
  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  ((( &( "room" ) )) # Int  |-> ((pos + offset ) % ( m ) ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "offset" ) )) # Int  |-> offset)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition treasure_hunt_safety_wit_25 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (oldkey: Z) (floor: Z) (base: Z) (pos: Z) (x: Z) (answer: Z) (j: Z) (count: Z) (offset: Z) (need: Z)  (PreH1 : ((Znth ((base + ((pos + offset ) % ( m ) ) ) - base ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) 0) = 1)) (PreH2 : (need > 0)) (PreH3 : (0 <= start)) (PreH4 : (start < m)) (PreH5 : (0 <= floor)) (PreH6 : (floor < n)) (PreH7 : (base = (floor * m ))) (PreH8 : (0 <= pos)) (PreH9 : (pos < m)) (PreH10 : (0 <= oldkey)) (PreH11 : (oldkey < 20123)) (PreH12 : (TreasureJourney ss xs m start floor pos oldkey )) (PreH13 : (1 <= x)) (PreH14 : (x <= 1000000)) (PreH15 : (x = ((@Znth Z) (pos) (((@Znth (@list Z)) (floor) (xs) ((@nil Z)))) (0)))) (PreH16 : (answer = ((oldkey + x ) % ( 20123 ) ))) (PreH17 : (0 <= answer)) (PreH18 : (answer < 20123)) (PreH19 : (j = m)) (PreH20 : (count = (sum (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))) (PreH21 : (1 <= count)) (PreH22 : (count <= m)) (PreH23 : (0 <= offset)) (PreH24 : (offset <= m)) (PreH25 : (0 <= need)) (PreH26 : (need <= count)) (PreH27 : (0 <= ((pos + offset ) % ( m ) ))) (PreH28 : (((pos + offset ) % ( m ) ) < m)) (PreH29 : (need = ((((x - 1 ) % ( count ) ) + 1 ) - (CircularStairCount (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (m) (pos) (offset)) ))) (PreH30 : ((need = 0) -> ((1 <= offset) /\ (((@Znth Z) ((((pos + offset ) - 1 ) % ( m ) )) (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (0)) = 1)))) (PreH31 : (TreasureBuilding n m ss xs )),
  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  ((( &( "room" ) )) # Int  |-> ((pos + offset ) % ( m ) ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "offset" ) )) # Int  |-> offset)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
|--
  “ ((need - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (need - 1 )) ”
.

Definition treasure_hunt_safety_wit_26 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (oldkey: Z) (floor: Z) (base: Z) (pos: Z) (x: Z) (answer: Z) (j: Z) (count: Z) (offset: Z) (need: Z)  (PreH1 : ((Znth ((base + ((pos + offset ) % ( m ) ) ) - base ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) 0) = 1)) (PreH2 : (need > 0)) (PreH3 : (0 <= start)) (PreH4 : (start < m)) (PreH5 : (0 <= floor)) (PreH6 : (floor < n)) (PreH7 : (base = (floor * m ))) (PreH8 : (0 <= pos)) (PreH9 : (pos < m)) (PreH10 : (0 <= oldkey)) (PreH11 : (oldkey < 20123)) (PreH12 : (TreasureJourney ss xs m start floor pos oldkey )) (PreH13 : (1 <= x)) (PreH14 : (x <= 1000000)) (PreH15 : (x = ((@Znth Z) (pos) (((@Znth (@list Z)) (floor) (xs) ((@nil Z)))) (0)))) (PreH16 : (answer = ((oldkey + x ) % ( 20123 ) ))) (PreH17 : (0 <= answer)) (PreH18 : (answer < 20123)) (PreH19 : (j = m)) (PreH20 : (count = (sum (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))) (PreH21 : (1 <= count)) (PreH22 : (count <= m)) (PreH23 : (0 <= offset)) (PreH24 : (offset <= m)) (PreH25 : (0 <= need)) (PreH26 : (need <= count)) (PreH27 : (0 <= ((pos + offset ) % ( m ) ))) (PreH28 : (((pos + offset ) % ( m ) ) < m)) (PreH29 : (need = ((((x - 1 ) % ( count ) ) + 1 ) - (CircularStairCount (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (m) (pos) (offset)) ))) (PreH30 : ((need = 0) -> ((1 <= offset) /\ (((@Znth Z) ((((pos + offset ) - 1 ) % ( m ) )) (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (0)) = 1)))) (PreH31 : (TreasureBuilding n m ss xs )),
  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  ((( &( "room" ) )) # Int  |-> ((pos + offset ) % ( m ) ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "offset" ) )) # Int  |-> offset)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition treasure_hunt_safety_wit_27 :=
(
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (oldkey: Z) (floor: Z) (base: Z) (pos: Z) (x: Z) (answer: Z) (j: Z) (count: Z) (offset: Z) (need: Z)  (PreH1 : ((Znth ((base + ((pos + offset ) % ( m ) ) ) - base ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) 0) = 1)) (PreH2 : (need > 0)) (PreH3 : (0 <= start)) (PreH4 : (start < m)) (PreH5 : (0 <= floor)) (PreH6 : (floor < n)) (PreH7 : (base = (floor * m ))) (PreH8 : (0 <= pos)) (PreH9 : (pos < m)) (PreH10 : (0 <= oldkey)) (PreH11 : (oldkey < 20123)) (PreH12 : (TreasureJourney ss xs m start floor pos oldkey )) (PreH13 : (1 <= x)) (PreH14 : (x <= 1000000)) (PreH15 : (x = ((@Znth Z) (pos) (((@Znth (@list Z)) (floor) (xs) ((@nil Z)))) (0)))) (PreH16 : (answer = ((oldkey + x ) % ( 20123 ) ))) (PreH17 : (0 <= answer)) (PreH18 : (answer < 20123)) (PreH19 : (j = m)) (PreH20 : (count = (sum (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))) (PreH21 : (1 <= count)) (PreH22 : (count <= m)) (PreH23 : (0 <= offset)) (PreH24 : (offset <= m)) (PreH25 : (0 <= need)) (PreH26 : (need <= count)) (PreH27 : (0 <= ((pos + offset ) % ( m ) ))) (PreH28 : (((pos + offset ) % ( m ) ) < m)) (PreH29 : (need = ((((x - 1 ) % ( count ) ) + 1 ) - (CircularStairCount (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (m) (pos) (offset)) ))) (PreH30 : ((need = 0) -> ((1 <= offset) /\ (((@Znth Z) ((((pos + offset ) - 1 ) % ( m ) )) (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (0)) = 1)))) (PreH31 : (TreasureBuilding n m ss xs )),
  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  ((( &( "room" ) )) # Int  |-> ((pos + offset ) % ( m ) ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "offset" ) )) # Int  |-> offset)
  **  ((( &( "need" ) )) # Int  |-> (need - 1 ))
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
|--
  “ ((offset + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (offset + 1 )) ”
) \/
(
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (oldkey: Z) (floor: Z) (base: Z) (pos: Z) (x: Z) (answer: Z) (j: Z) (count: Z) (offset: Z) (need: Z)  (PreH1 : ((Znth ((base + ((pos + offset ) % ( m ) ) ) - base ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) 0) = 1)) (PreH2 : (need > 0)) (PreH3 : (0 <= start)) (PreH4 : (start < m)) (PreH5 : (0 <= floor)) (PreH6 : (floor < n)) (PreH7 : (base = (floor * m ))) (PreH8 : (0 <= pos)) (PreH9 : (pos < m)) (PreH10 : (0 <= oldkey)) (PreH11 : (oldkey < 20123)) (PreH12 : (TreasureJourney ss xs m start floor pos oldkey )) (PreH13 : (1 <= x)) (PreH14 : (x <= 1000000)) (PreH15 : (x = ((@Znth Z) (pos) (((@Znth (@list Z)) (floor) (xs) ((@nil Z)))) (0)))) (PreH16 : (answer = ((oldkey + x ) % ( 20123 ) ))) (PreH17 : (0 <= answer)) (PreH18 : (answer < 20123)) (PreH19 : (j = m)) (PreH20 : (count = (sum (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))) (PreH21 : (1 <= count)) (PreH22 : (count <= m)) (PreH23 : (0 <= offset)) (PreH24 : (offset <= m)) (PreH25 : (0 <= need)) (PreH26 : (need <= count)) (PreH27 : (0 <= ((pos + offset ) % ( m ) ))) (PreH28 : (((pos + offset ) % ( m ) ) < m)) (PreH29 : (need = ((((x - 1 ) % ( count ) ) + 1 ) - (CircularStairCount (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (m) (pos) (offset)) ))) (PreH30 : ((need = 0) -> ((1 <= offset) /\ (((@Znth Z) ((((pos + offset ) - 1 ) % ( m ) )) (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (0)) = 1)))) (PreH31 : (TreasureBuilding n m ss xs )),
  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  ((( &( "room" ) )) # Int  |-> ((pos + offset ) % ( m ) ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "offset" ) )) # Int  |-> offset)
  **  ((( &( "need" ) )) # Int  |-> (need - 1 ))
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
|--
  “ ((offset + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (offset + 1 )) ”
).

Definition treasure_hunt_safety_wit_27_split_goal_1 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (oldkey: Z) (floor: Z) (base: Z) (pos: Z) (x: Z) (answer: Z) (j: Z) (count: Z) (offset: Z) (need: Z)  (PreH1 : ((Znth ((base + ((pos + offset ) % ( m ) ) ) - base ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) 0) = 1)) (PreH2 : (need > 0)) (PreH3 : (0 <= start)) (PreH4 : (start < m)) (PreH5 : (0 <= floor)) (PreH6 : (floor < n)) (PreH7 : (base = (floor * m ))) (PreH8 : (0 <= pos)) (PreH9 : (pos < m)) (PreH10 : (0 <= oldkey)) (PreH11 : (oldkey < 20123)) (PreH12 : (TreasureJourney ss xs m start floor pos oldkey )) (PreH13 : (1 <= x)) (PreH14 : (x <= 1000000)) (PreH15 : (x = ((@Znth Z) (pos) (((@Znth (@list Z)) (floor) (xs) ((@nil Z)))) (0)))) (PreH16 : (answer = ((oldkey + x ) % ( 20123 ) ))) (PreH17 : (0 <= answer)) (PreH18 : (answer < 20123)) (PreH19 : (j = m)) (PreH20 : (count = (sum (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))) (PreH21 : (1 <= count)) (PreH22 : (count <= m)) (PreH23 : (0 <= offset)) (PreH24 : (offset <= m)) (PreH25 : (0 <= need)) (PreH26 : (need <= count)) (PreH27 : (0 <= ((pos + offset ) % ( m ) ))) (PreH28 : (((pos + offset ) % ( m ) ) < m)) (PreH29 : (need = ((((x - 1 ) % ( count ) ) + 1 ) - (CircularStairCount (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (m) (pos) (offset)) ))) (PreH30 : ((need = 0) -> ((1 <= offset) /\ (((@Znth Z) ((((pos + offset ) - 1 ) % ( m ) )) (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (0)) = 1)))) (PreH31 : (TreasureBuilding n m ss xs )),
  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  ((( &( "room" ) )) # Int  |-> ((pos + offset ) % ( m ) ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "offset" ) )) # Int  |-> offset)
  **  ((( &( "need" ) )) # Int  |-> (need - 1 ))
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
|--
  “ ((offset + 1 ) <= INT_MAX) ”
.

Definition treasure_hunt_safety_wit_27_split_goal_2 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (oldkey: Z) (floor: Z) (base: Z) (pos: Z) (x: Z) (answer: Z) (j: Z) (count: Z) (offset: Z) (need: Z)  (PreH1 : ((Znth ((base + ((pos + offset ) % ( m ) ) ) - base ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) 0) = 1)) (PreH2 : (need > 0)) (PreH3 : (0 <= start)) (PreH4 : (start < m)) (PreH5 : (0 <= floor)) (PreH6 : (floor < n)) (PreH7 : (base = (floor * m ))) (PreH8 : (0 <= pos)) (PreH9 : (pos < m)) (PreH10 : (0 <= oldkey)) (PreH11 : (oldkey < 20123)) (PreH12 : (TreasureJourney ss xs m start floor pos oldkey )) (PreH13 : (1 <= x)) (PreH14 : (x <= 1000000)) (PreH15 : (x = ((@Znth Z) (pos) (((@Znth (@list Z)) (floor) (xs) ((@nil Z)))) (0)))) (PreH16 : (answer = ((oldkey + x ) % ( 20123 ) ))) (PreH17 : (0 <= answer)) (PreH18 : (answer < 20123)) (PreH19 : (j = m)) (PreH20 : (count = (sum (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))) (PreH21 : (1 <= count)) (PreH22 : (count <= m)) (PreH23 : (0 <= offset)) (PreH24 : (offset <= m)) (PreH25 : (0 <= need)) (PreH26 : (need <= count)) (PreH27 : (0 <= ((pos + offset ) % ( m ) ))) (PreH28 : (((pos + offset ) % ( m ) ) < m)) (PreH29 : (need = ((((x - 1 ) % ( count ) ) + 1 ) - (CircularStairCount (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (m) (pos) (offset)) ))) (PreH30 : ((need = 0) -> ((1 <= offset) /\ (((@Znth Z) ((((pos + offset ) - 1 ) % ( m ) )) (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (0)) = 1)))) (PreH31 : (TreasureBuilding n m ss xs )),
  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  ((( &( "room" ) )) # Int  |-> ((pos + offset ) % ( m ) ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "offset" ) )) # Int  |-> offset)
  **  ((( &( "need" ) )) # Int  |-> (need - 1 ))
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
|--
  “ ((INT_MIN) <= (offset + 1 )) ”
.

Definition treasure_hunt_safety_wit_28 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (oldkey: Z) (floor: Z) (base: Z) (pos: Z) (x: Z) (answer: Z) (j: Z) (count: Z) (offset: Z) (need: Z)  (PreH1 : ((Znth ((base + ((pos + offset ) % ( m ) ) ) - base ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) 0) = 1)) (PreH2 : (need > 0)) (PreH3 : (0 <= start)) (PreH4 : (start < m)) (PreH5 : (0 <= floor)) (PreH6 : (floor < n)) (PreH7 : (base = (floor * m ))) (PreH8 : (0 <= pos)) (PreH9 : (pos < m)) (PreH10 : (0 <= oldkey)) (PreH11 : (oldkey < 20123)) (PreH12 : (TreasureJourney ss xs m start floor pos oldkey )) (PreH13 : (1 <= x)) (PreH14 : (x <= 1000000)) (PreH15 : (x = ((@Znth Z) (pos) (((@Znth (@list Z)) (floor) (xs) ((@nil Z)))) (0)))) (PreH16 : (answer = ((oldkey + x ) % ( 20123 ) ))) (PreH17 : (0 <= answer)) (PreH18 : (answer < 20123)) (PreH19 : (j = m)) (PreH20 : (count = (sum (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))) (PreH21 : (1 <= count)) (PreH22 : (count <= m)) (PreH23 : (0 <= offset)) (PreH24 : (offset <= m)) (PreH25 : (0 <= need)) (PreH26 : (need <= count)) (PreH27 : (0 <= ((pos + offset ) % ( m ) ))) (PreH28 : (((pos + offset ) % ( m ) ) < m)) (PreH29 : (need = ((((x - 1 ) % ( count ) ) + 1 ) - (CircularStairCount (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (m) (pos) (offset)) ))) (PreH30 : ((need = 0) -> ((1 <= offset) /\ (((@Znth Z) ((((pos + offset ) - 1 ) % ( m ) )) (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (0)) = 1)))) (PreH31 : (TreasureBuilding n m ss xs )),
  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  ((( &( "room" ) )) # Int  |-> ((pos + offset ) % ( m ) ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "offset" ) )) # Int  |-> offset)
  **  ((( &( "need" ) )) # Int  |-> (need - 1 ))
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition treasure_hunt_safety_wit_29 :=
(
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (oldkey: Z) (floor: Z) (base: Z) (pos: Z) (x: Z) (answer: Z) (j: Z) (count: Z) (offset: Z) (need: Z)  (PreH1 : ((Znth ((base + ((pos + offset ) % ( m ) ) ) - base ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) 0) <> 1)) (PreH2 : (need > 0)) (PreH3 : (0 <= start)) (PreH4 : (start < m)) (PreH5 : (0 <= floor)) (PreH6 : (floor < n)) (PreH7 : (base = (floor * m ))) (PreH8 : (0 <= pos)) (PreH9 : (pos < m)) (PreH10 : (0 <= oldkey)) (PreH11 : (oldkey < 20123)) (PreH12 : (TreasureJourney ss xs m start floor pos oldkey )) (PreH13 : (1 <= x)) (PreH14 : (x <= 1000000)) (PreH15 : (x = ((@Znth Z) (pos) (((@Znth (@list Z)) (floor) (xs) ((@nil Z)))) (0)))) (PreH16 : (answer = ((oldkey + x ) % ( 20123 ) ))) (PreH17 : (0 <= answer)) (PreH18 : (answer < 20123)) (PreH19 : (j = m)) (PreH20 : (count = (sum (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))) (PreH21 : (1 <= count)) (PreH22 : (count <= m)) (PreH23 : (0 <= offset)) (PreH24 : (offset <= m)) (PreH25 : (0 <= need)) (PreH26 : (need <= count)) (PreH27 : (0 <= ((pos + offset ) % ( m ) ))) (PreH28 : (((pos + offset ) % ( m ) ) < m)) (PreH29 : (need = ((((x - 1 ) % ( count ) ) + 1 ) - (CircularStairCount (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (m) (pos) (offset)) ))) (PreH30 : ((need = 0) -> ((1 <= offset) /\ (((@Znth Z) ((((pos + offset ) - 1 ) % ( m ) )) (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (0)) = 1)))) (PreH31 : (TreasureBuilding n m ss xs )),
  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  ((( &( "room" ) )) # Int  |-> ((pos + offset ) % ( m ) ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "offset" ) )) # Int  |-> offset)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
|--
  “ ((offset + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (offset + 1 )) ”
) \/
(
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (oldkey: Z) (floor: Z) (base: Z) (pos: Z) (x: Z) (answer: Z) (j: Z) (count: Z) (offset: Z) (need: Z)  (PreH1 : ((Znth ((base + ((pos + offset ) % ( m ) ) ) - base ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) 0) <> 1)) (PreH2 : (need > 0)) (PreH3 : (0 <= start)) (PreH4 : (start < m)) (PreH5 : (0 <= floor)) (PreH6 : (floor < n)) (PreH7 : (base = (floor * m ))) (PreH8 : (0 <= pos)) (PreH9 : (pos < m)) (PreH10 : (0 <= oldkey)) (PreH11 : (oldkey < 20123)) (PreH12 : (TreasureJourney ss xs m start floor pos oldkey )) (PreH13 : (1 <= x)) (PreH14 : (x <= 1000000)) (PreH15 : (x = ((@Znth Z) (pos) (((@Znth (@list Z)) (floor) (xs) ((@nil Z)))) (0)))) (PreH16 : (answer = ((oldkey + x ) % ( 20123 ) ))) (PreH17 : (0 <= answer)) (PreH18 : (answer < 20123)) (PreH19 : (j = m)) (PreH20 : (count = (sum (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))) (PreH21 : (1 <= count)) (PreH22 : (count <= m)) (PreH23 : (0 <= offset)) (PreH24 : (offset <= m)) (PreH25 : (0 <= need)) (PreH26 : (need <= count)) (PreH27 : (0 <= ((pos + offset ) % ( m ) ))) (PreH28 : (((pos + offset ) % ( m ) ) < m)) (PreH29 : (need = ((((x - 1 ) % ( count ) ) + 1 ) - (CircularStairCount (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (m) (pos) (offset)) ))) (PreH30 : ((need = 0) -> ((1 <= offset) /\ (((@Znth Z) ((((pos + offset ) - 1 ) % ( m ) )) (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (0)) = 1)))) (PreH31 : (TreasureBuilding n m ss xs )),
  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  ((( &( "room" ) )) # Int  |-> ((pos + offset ) % ( m ) ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "offset" ) )) # Int  |-> offset)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
|--
  “ ((offset + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (offset + 1 )) ”
).

Definition treasure_hunt_safety_wit_29_split_goal_1 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (oldkey: Z) (floor: Z) (base: Z) (pos: Z) (x: Z) (answer: Z) (j: Z) (count: Z) (offset: Z) (need: Z)  (PreH1 : ((Znth ((base + ((pos + offset ) % ( m ) ) ) - base ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) 0) <> 1)) (PreH2 : (need > 0)) (PreH3 : (0 <= start)) (PreH4 : (start < m)) (PreH5 : (0 <= floor)) (PreH6 : (floor < n)) (PreH7 : (base = (floor * m ))) (PreH8 : (0 <= pos)) (PreH9 : (pos < m)) (PreH10 : (0 <= oldkey)) (PreH11 : (oldkey < 20123)) (PreH12 : (TreasureJourney ss xs m start floor pos oldkey )) (PreH13 : (1 <= x)) (PreH14 : (x <= 1000000)) (PreH15 : (x = ((@Znth Z) (pos) (((@Znth (@list Z)) (floor) (xs) ((@nil Z)))) (0)))) (PreH16 : (answer = ((oldkey + x ) % ( 20123 ) ))) (PreH17 : (0 <= answer)) (PreH18 : (answer < 20123)) (PreH19 : (j = m)) (PreH20 : (count = (sum (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))) (PreH21 : (1 <= count)) (PreH22 : (count <= m)) (PreH23 : (0 <= offset)) (PreH24 : (offset <= m)) (PreH25 : (0 <= need)) (PreH26 : (need <= count)) (PreH27 : (0 <= ((pos + offset ) % ( m ) ))) (PreH28 : (((pos + offset ) % ( m ) ) < m)) (PreH29 : (need = ((((x - 1 ) % ( count ) ) + 1 ) - (CircularStairCount (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (m) (pos) (offset)) ))) (PreH30 : ((need = 0) -> ((1 <= offset) /\ (((@Znth Z) ((((pos + offset ) - 1 ) % ( m ) )) (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (0)) = 1)))) (PreH31 : (TreasureBuilding n m ss xs )),
  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  ((( &( "room" ) )) # Int  |-> ((pos + offset ) % ( m ) ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "offset" ) )) # Int  |-> offset)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
|--
  “ ((offset + 1 ) <= INT_MAX) ”
.

Definition treasure_hunt_safety_wit_29_split_goal_2 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (oldkey: Z) (floor: Z) (base: Z) (pos: Z) (x: Z) (answer: Z) (j: Z) (count: Z) (offset: Z) (need: Z)  (PreH1 : ((Znth ((base + ((pos + offset ) % ( m ) ) ) - base ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) 0) <> 1)) (PreH2 : (need > 0)) (PreH3 : (0 <= start)) (PreH4 : (start < m)) (PreH5 : (0 <= floor)) (PreH6 : (floor < n)) (PreH7 : (base = (floor * m ))) (PreH8 : (0 <= pos)) (PreH9 : (pos < m)) (PreH10 : (0 <= oldkey)) (PreH11 : (oldkey < 20123)) (PreH12 : (TreasureJourney ss xs m start floor pos oldkey )) (PreH13 : (1 <= x)) (PreH14 : (x <= 1000000)) (PreH15 : (x = ((@Znth Z) (pos) (((@Znth (@list Z)) (floor) (xs) ((@nil Z)))) (0)))) (PreH16 : (answer = ((oldkey + x ) % ( 20123 ) ))) (PreH17 : (0 <= answer)) (PreH18 : (answer < 20123)) (PreH19 : (j = m)) (PreH20 : (count = (sum (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))) (PreH21 : (1 <= count)) (PreH22 : (count <= m)) (PreH23 : (0 <= offset)) (PreH24 : (offset <= m)) (PreH25 : (0 <= need)) (PreH26 : (need <= count)) (PreH27 : (0 <= ((pos + offset ) % ( m ) ))) (PreH28 : (((pos + offset ) % ( m ) ) < m)) (PreH29 : (need = ((((x - 1 ) % ( count ) ) + 1 ) - (CircularStairCount (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (m) (pos) (offset)) ))) (PreH30 : ((need = 0) -> ((1 <= offset) /\ (((@Znth Z) ((((pos + offset ) - 1 ) % ( m ) )) (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (0)) = 1)))) (PreH31 : (TreasureBuilding n m ss xs )),
  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  ((( &( "room" ) )) # Int  |-> ((pos + offset ) % ( m ) ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "offset" ) )) # Int  |-> offset)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
|--
  “ ((INT_MIN) <= (offset + 1 )) ”
.

Definition treasure_hunt_safety_wit_30 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (oldkey: Z) (floor: Z) (base: Z) (pos: Z) (x: Z) (answer: Z) (j: Z) (count: Z) (offset: Z) (need: Z)  (PreH1 : ((Znth ((base + ((pos + offset ) % ( m ) ) ) - base ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) 0) <> 1)) (PreH2 : (need > 0)) (PreH3 : (0 <= start)) (PreH4 : (start < m)) (PreH5 : (0 <= floor)) (PreH6 : (floor < n)) (PreH7 : (base = (floor * m ))) (PreH8 : (0 <= pos)) (PreH9 : (pos < m)) (PreH10 : (0 <= oldkey)) (PreH11 : (oldkey < 20123)) (PreH12 : (TreasureJourney ss xs m start floor pos oldkey )) (PreH13 : (1 <= x)) (PreH14 : (x <= 1000000)) (PreH15 : (x = ((@Znth Z) (pos) (((@Znth (@list Z)) (floor) (xs) ((@nil Z)))) (0)))) (PreH16 : (answer = ((oldkey + x ) % ( 20123 ) ))) (PreH17 : (0 <= answer)) (PreH18 : (answer < 20123)) (PreH19 : (j = m)) (PreH20 : (count = (sum (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))) (PreH21 : (1 <= count)) (PreH22 : (count <= m)) (PreH23 : (0 <= offset)) (PreH24 : (offset <= m)) (PreH25 : (0 <= need)) (PreH26 : (need <= count)) (PreH27 : (0 <= ((pos + offset ) % ( m ) ))) (PreH28 : (((pos + offset ) % ( m ) ) < m)) (PreH29 : (need = ((((x - 1 ) % ( count ) ) + 1 ) - (CircularStairCount (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (m) (pos) (offset)) ))) (PreH30 : ((need = 0) -> ((1 <= offset) /\ (((@Znth Z) ((((pos + offset ) - 1 ) % ( m ) )) (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (0)) = 1)))) (PreH31 : (TreasureBuilding n m ss xs )),
  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  ((( &( "room" ) )) # Int  |-> ((pos + offset ) % ( m ) ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "offset" ) )) # Int  |-> offset)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition treasure_hunt_safety_wit_31 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (oldkey: Z) (floor: Z) (base: Z) (pos: Z) (x: Z) (answer: Z) (j: Z) (count: Z) (offset: Z) (need: Z)  (PreH1 : (need <= 0)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= oldkey)) (PreH10 : (oldkey < 20123)) (PreH11 : (TreasureJourney ss xs m start floor pos oldkey )) (PreH12 : (1 <= x)) (PreH13 : (x <= 1000000)) (PreH14 : (x = ((@Znth Z) (pos) (((@Znth (@list Z)) (floor) (xs) ((@nil Z)))) (0)))) (PreH15 : (answer = ((oldkey + x ) % ( 20123 ) ))) (PreH16 : (0 <= answer)) (PreH17 : (answer < 20123)) (PreH18 : (j = m)) (PreH19 : (count = (sum (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))) (PreH20 : (1 <= count)) (PreH21 : (count <= m)) (PreH22 : (0 <= offset)) (PreH23 : (offset <= m)) (PreH24 : (0 <= need)) (PreH25 : (need <= count)) (PreH26 : (0 <= ((pos + offset ) % ( m ) ))) (PreH27 : (((pos + offset ) % ( m ) ) < m)) (PreH28 : (need = ((((x - 1 ) % ( count ) ) + 1 ) - (CircularStairCount (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (m) (pos) (offset)) ))) (PreH29 : ((need = 0) -> ((1 <= offset) /\ (((@Znth Z) ((((pos + offset ) - 1 ) % ( m ) )) (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (0)) = 1)))) (PreH30 : (TreasureBuilding n m ss xs )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "offset" ) )) # Int  |-> offset)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
|--
  “ ((((pos + offset ) - 1 ) <> (INT_MIN)) \/ (m <> (-1))) ”
  &&  “ (m <> 0) ”
.

Definition treasure_hunt_safety_wit_32 :=
(
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (oldkey: Z) (floor: Z) (base: Z) (pos: Z) (x: Z) (answer: Z) (j: Z) (count: Z) (offset: Z) (need: Z)  (PreH1 : (need <= 0)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= oldkey)) (PreH10 : (oldkey < 20123)) (PreH11 : (TreasureJourney ss xs m start floor pos oldkey )) (PreH12 : (1 <= x)) (PreH13 : (x <= 1000000)) (PreH14 : (x = ((@Znth Z) (pos) (((@Znth (@list Z)) (floor) (xs) ((@nil Z)))) (0)))) (PreH15 : (answer = ((oldkey + x ) % ( 20123 ) ))) (PreH16 : (0 <= answer)) (PreH17 : (answer < 20123)) (PreH18 : (j = m)) (PreH19 : (count = (sum (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))) (PreH20 : (1 <= count)) (PreH21 : (count <= m)) (PreH22 : (0 <= offset)) (PreH23 : (offset <= m)) (PreH24 : (0 <= need)) (PreH25 : (need <= count)) (PreH26 : (0 <= ((pos + offset ) % ( m ) ))) (PreH27 : (((pos + offset ) % ( m ) ) < m)) (PreH28 : (need = ((((x - 1 ) % ( count ) ) + 1 ) - (CircularStairCount (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (m) (pos) (offset)) ))) (PreH29 : ((need = 0) -> ((1 <= offset) /\ (((@Znth Z) ((((pos + offset ) - 1 ) % ( m ) )) (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (0)) = 1)))) (PreH30 : (TreasureBuilding n m ss xs )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "offset" ) )) # Int  |-> offset)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
|--
  “ (((pos + offset ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((pos + offset ) - 1 )) ”
) \/
(
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (oldkey: Z) (floor: Z) (base: Z) (pos: Z) (x: Z) (answer: Z) (j: Z) (count: Z) (offset: Z) (need: Z)  (PreH1 : (need <= 0)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= oldkey)) (PreH10 : (oldkey < 20123)) (PreH11 : (TreasureJourney ss xs m start floor pos oldkey )) (PreH12 : (1 <= x)) (PreH13 : (x <= 1000000)) (PreH14 : (x = ((@Znth Z) (pos) (((@Znth (@list Z)) (floor) (xs) ((@nil Z)))) (0)))) (PreH15 : (answer = ((oldkey + x ) % ( 20123 ) ))) (PreH16 : (0 <= answer)) (PreH17 : (answer < 20123)) (PreH18 : (j = m)) (PreH19 : (count = (sum (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))) (PreH20 : (1 <= count)) (PreH21 : (count <= m)) (PreH22 : (0 <= offset)) (PreH23 : (offset <= m)) (PreH24 : (0 <= need)) (PreH25 : (need <= count)) (PreH26 : (0 <= ((pos + offset ) % ( m ) ))) (PreH27 : (((pos + offset ) % ( m ) ) < m)) (PreH28 : (need = ((((x - 1 ) % ( count ) ) + 1 ) - (CircularStairCount (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (m) (pos) (offset)) ))) (PreH29 : ((need = 0) -> ((1 <= offset) /\ (((@Znth Z) ((((pos + offset ) - 1 ) % ( m ) )) (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (0)) = 1)))) (PreH30 : (TreasureBuilding n m ss xs )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "offset" ) )) # Int  |-> offset)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
|--
  “ (((pos + offset ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((pos + offset ) - 1 )) ”
).

Definition treasure_hunt_safety_wit_32_split_goal_1 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (oldkey: Z) (floor: Z) (base: Z) (pos: Z) (x: Z) (answer: Z) (j: Z) (count: Z) (offset: Z) (need: Z)  (PreH1 : (need <= 0)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= oldkey)) (PreH10 : (oldkey < 20123)) (PreH11 : (TreasureJourney ss xs m start floor pos oldkey )) (PreH12 : (1 <= x)) (PreH13 : (x <= 1000000)) (PreH14 : (x = ((@Znth Z) (pos) (((@Znth (@list Z)) (floor) (xs) ((@nil Z)))) (0)))) (PreH15 : (answer = ((oldkey + x ) % ( 20123 ) ))) (PreH16 : (0 <= answer)) (PreH17 : (answer < 20123)) (PreH18 : (j = m)) (PreH19 : (count = (sum (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))) (PreH20 : (1 <= count)) (PreH21 : (count <= m)) (PreH22 : (0 <= offset)) (PreH23 : (offset <= m)) (PreH24 : (0 <= need)) (PreH25 : (need <= count)) (PreH26 : (0 <= ((pos + offset ) % ( m ) ))) (PreH27 : (((pos + offset ) % ( m ) ) < m)) (PreH28 : (need = ((((x - 1 ) % ( count ) ) + 1 ) - (CircularStairCount (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (m) (pos) (offset)) ))) (PreH29 : ((need = 0) -> ((1 <= offset) /\ (((@Znth Z) ((((pos + offset ) - 1 ) % ( m ) )) (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (0)) = 1)))) (PreH30 : (TreasureBuilding n m ss xs )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "offset" ) )) # Int  |-> offset)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
|--
  “ (((pos + offset ) - 1 ) <= INT_MAX) ”
.

Definition treasure_hunt_safety_wit_32_split_goal_2 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (oldkey: Z) (floor: Z) (base: Z) (pos: Z) (x: Z) (answer: Z) (j: Z) (count: Z) (offset: Z) (need: Z)  (PreH1 : (need <= 0)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= oldkey)) (PreH10 : (oldkey < 20123)) (PreH11 : (TreasureJourney ss xs m start floor pos oldkey )) (PreH12 : (1 <= x)) (PreH13 : (x <= 1000000)) (PreH14 : (x = ((@Znth Z) (pos) (((@Znth (@list Z)) (floor) (xs) ((@nil Z)))) (0)))) (PreH15 : (answer = ((oldkey + x ) % ( 20123 ) ))) (PreH16 : (0 <= answer)) (PreH17 : (answer < 20123)) (PreH18 : (j = m)) (PreH19 : (count = (sum (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))) (PreH20 : (1 <= count)) (PreH21 : (count <= m)) (PreH22 : (0 <= offset)) (PreH23 : (offset <= m)) (PreH24 : (0 <= need)) (PreH25 : (need <= count)) (PreH26 : (0 <= ((pos + offset ) % ( m ) ))) (PreH27 : (((pos + offset ) % ( m ) ) < m)) (PreH28 : (need = ((((x - 1 ) % ( count ) ) + 1 ) - (CircularStairCount (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (m) (pos) (offset)) ))) (PreH29 : ((need = 0) -> ((1 <= offset) /\ (((@Znth Z) ((((pos + offset ) - 1 ) % ( m ) )) (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (0)) = 1)))) (PreH30 : (TreasureBuilding n m ss xs )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "offset" ) )) # Int  |-> offset)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
|--
  “ ((INT_MIN) <= ((pos + offset ) - 1 )) ”
.

Definition treasure_hunt_safety_wit_33 :=
(
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (oldkey: Z) (floor: Z) (base: Z) (pos: Z) (x: Z) (answer: Z) (j: Z) (count: Z) (offset: Z) (need: Z)  (PreH1 : (need <= 0)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= oldkey)) (PreH10 : (oldkey < 20123)) (PreH11 : (TreasureJourney ss xs m start floor pos oldkey )) (PreH12 : (1 <= x)) (PreH13 : (x <= 1000000)) (PreH14 : (x = ((@Znth Z) (pos) (((@Znth (@list Z)) (floor) (xs) ((@nil Z)))) (0)))) (PreH15 : (answer = ((oldkey + x ) % ( 20123 ) ))) (PreH16 : (0 <= answer)) (PreH17 : (answer < 20123)) (PreH18 : (j = m)) (PreH19 : (count = (sum (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))) (PreH20 : (1 <= count)) (PreH21 : (count <= m)) (PreH22 : (0 <= offset)) (PreH23 : (offset <= m)) (PreH24 : (0 <= need)) (PreH25 : (need <= count)) (PreH26 : (0 <= ((pos + offset ) % ( m ) ))) (PreH27 : (((pos + offset ) % ( m ) ) < m)) (PreH28 : (need = ((((x - 1 ) % ( count ) ) + 1 ) - (CircularStairCount (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (m) (pos) (offset)) ))) (PreH29 : ((need = 0) -> ((1 <= offset) /\ (((@Znth Z) ((((pos + offset ) - 1 ) % ( m ) )) (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (0)) = 1)))) (PreH30 : (TreasureBuilding n m ss xs )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "offset" ) )) # Int  |-> offset)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
|--
  “ ((pos + offset ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (pos + offset )) ”
) \/
(
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (oldkey: Z) (floor: Z) (base: Z) (pos: Z) (x: Z) (answer: Z) (j: Z) (count: Z) (offset: Z) (need: Z)  (PreH1 : (need <= 0)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= oldkey)) (PreH10 : (oldkey < 20123)) (PreH11 : (TreasureJourney ss xs m start floor pos oldkey )) (PreH12 : (1 <= x)) (PreH13 : (x <= 1000000)) (PreH14 : (x = ((@Znth Z) (pos) (((@Znth (@list Z)) (floor) (xs) ((@nil Z)))) (0)))) (PreH15 : (answer = ((oldkey + x ) % ( 20123 ) ))) (PreH16 : (0 <= answer)) (PreH17 : (answer < 20123)) (PreH18 : (j = m)) (PreH19 : (count = (sum (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))) (PreH20 : (1 <= count)) (PreH21 : (count <= m)) (PreH22 : (0 <= offset)) (PreH23 : (offset <= m)) (PreH24 : (0 <= need)) (PreH25 : (need <= count)) (PreH26 : (0 <= ((pos + offset ) % ( m ) ))) (PreH27 : (((pos + offset ) % ( m ) ) < m)) (PreH28 : (need = ((((x - 1 ) % ( count ) ) + 1 ) - (CircularStairCount (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (m) (pos) (offset)) ))) (PreH29 : ((need = 0) -> ((1 <= offset) /\ (((@Znth Z) ((((pos + offset ) - 1 ) % ( m ) )) (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (0)) = 1)))) (PreH30 : (TreasureBuilding n m ss xs )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "offset" ) )) # Int  |-> offset)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
|--
  “ ((pos + offset ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (pos + offset )) ”
).

Definition treasure_hunt_safety_wit_33_split_goal_1 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (oldkey: Z) (floor: Z) (base: Z) (pos: Z) (x: Z) (answer: Z) (j: Z) (count: Z) (offset: Z) (need: Z)  (PreH1 : (need <= 0)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= oldkey)) (PreH10 : (oldkey < 20123)) (PreH11 : (TreasureJourney ss xs m start floor pos oldkey )) (PreH12 : (1 <= x)) (PreH13 : (x <= 1000000)) (PreH14 : (x = ((@Znth Z) (pos) (((@Znth (@list Z)) (floor) (xs) ((@nil Z)))) (0)))) (PreH15 : (answer = ((oldkey + x ) % ( 20123 ) ))) (PreH16 : (0 <= answer)) (PreH17 : (answer < 20123)) (PreH18 : (j = m)) (PreH19 : (count = (sum (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))) (PreH20 : (1 <= count)) (PreH21 : (count <= m)) (PreH22 : (0 <= offset)) (PreH23 : (offset <= m)) (PreH24 : (0 <= need)) (PreH25 : (need <= count)) (PreH26 : (0 <= ((pos + offset ) % ( m ) ))) (PreH27 : (((pos + offset ) % ( m ) ) < m)) (PreH28 : (need = ((((x - 1 ) % ( count ) ) + 1 ) - (CircularStairCount (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (m) (pos) (offset)) ))) (PreH29 : ((need = 0) -> ((1 <= offset) /\ (((@Znth Z) ((((pos + offset ) - 1 ) % ( m ) )) (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (0)) = 1)))) (PreH30 : (TreasureBuilding n m ss xs )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "offset" ) )) # Int  |-> offset)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
|--
  “ ((pos + offset ) <= INT_MAX) ”
.

Definition treasure_hunt_safety_wit_33_split_goal_2 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (oldkey: Z) (floor: Z) (base: Z) (pos: Z) (x: Z) (answer: Z) (j: Z) (count: Z) (offset: Z) (need: Z)  (PreH1 : (need <= 0)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= oldkey)) (PreH10 : (oldkey < 20123)) (PreH11 : (TreasureJourney ss xs m start floor pos oldkey )) (PreH12 : (1 <= x)) (PreH13 : (x <= 1000000)) (PreH14 : (x = ((@Znth Z) (pos) (((@Znth (@list Z)) (floor) (xs) ((@nil Z)))) (0)))) (PreH15 : (answer = ((oldkey + x ) % ( 20123 ) ))) (PreH16 : (0 <= answer)) (PreH17 : (answer < 20123)) (PreH18 : (j = m)) (PreH19 : (count = (sum (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))) (PreH20 : (1 <= count)) (PreH21 : (count <= m)) (PreH22 : (0 <= offset)) (PreH23 : (offset <= m)) (PreH24 : (0 <= need)) (PreH25 : (need <= count)) (PreH26 : (0 <= ((pos + offset ) % ( m ) ))) (PreH27 : (((pos + offset ) % ( m ) ) < m)) (PreH28 : (need = ((((x - 1 ) % ( count ) ) + 1 ) - (CircularStairCount (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (m) (pos) (offset)) ))) (PreH29 : ((need = 0) -> ((1 <= offset) /\ (((@Znth Z) ((((pos + offset ) - 1 ) % ( m ) )) (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (0)) = 1)))) (PreH30 : (TreasureBuilding n m ss xs )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "offset" ) )) # Int  |-> offset)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
|--
  “ ((INT_MIN) <= (pos + offset )) ”
.

Definition treasure_hunt_safety_wit_34 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (oldkey: Z) (floor: Z) (base: Z) (pos: Z) (x: Z) (answer: Z) (j: Z) (count: Z) (offset: Z) (need: Z)  (PreH1 : (need <= 0)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= oldkey)) (PreH10 : (oldkey < 20123)) (PreH11 : (TreasureJourney ss xs m start floor pos oldkey )) (PreH12 : (1 <= x)) (PreH13 : (x <= 1000000)) (PreH14 : (x = ((@Znth Z) (pos) (((@Znth (@list Z)) (floor) (xs) ((@nil Z)))) (0)))) (PreH15 : (answer = ((oldkey + x ) % ( 20123 ) ))) (PreH16 : (0 <= answer)) (PreH17 : (answer < 20123)) (PreH18 : (j = m)) (PreH19 : (count = (sum (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))) (PreH20 : (1 <= count)) (PreH21 : (count <= m)) (PreH22 : (0 <= offset)) (PreH23 : (offset <= m)) (PreH24 : (0 <= need)) (PreH25 : (need <= count)) (PreH26 : (0 <= ((pos + offset ) % ( m ) ))) (PreH27 : (((pos + offset ) % ( m ) ) < m)) (PreH28 : (need = ((((x - 1 ) % ( count ) ) + 1 ) - (CircularStairCount (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (m) (pos) (offset)) ))) (PreH29 : ((need = 0) -> ((1 <= offset) /\ (((@Znth Z) ((((pos + offset ) - 1 ) % ( m ) )) (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (0)) = 1)))) (PreH30 : (TreasureBuilding n m ss xs )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "offset" ) )) # Int  |-> offset)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition treasure_hunt_safety_wit_35 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (oldkey: Z) (floor: Z) (base: Z) (pos: Z) (x: Z) (answer: Z) (j: Z) (count: Z) (offset: Z) (need: Z)  (PreH1 : (need <= 0)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= oldkey)) (PreH10 : (oldkey < 20123)) (PreH11 : (TreasureJourney ss xs m start floor pos oldkey )) (PreH12 : (1 <= x)) (PreH13 : (x <= 1000000)) (PreH14 : (x = ((@Znth Z) (pos) (((@Znth (@list Z)) (floor) (xs) ((@nil Z)))) (0)))) (PreH15 : (answer = ((oldkey + x ) % ( 20123 ) ))) (PreH16 : (0 <= answer)) (PreH17 : (answer < 20123)) (PreH18 : (j = m)) (PreH19 : (count = (sum (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))) (PreH20 : (1 <= count)) (PreH21 : (count <= m)) (PreH22 : (0 <= offset)) (PreH23 : (offset <= m)) (PreH24 : (0 <= need)) (PreH25 : (need <= count)) (PreH26 : (0 <= ((pos + offset ) % ( m ) ))) (PreH27 : (((pos + offset ) % ( m ) ) < m)) (PreH28 : (need = ((((x - 1 ) % ( count ) ) + 1 ) - (CircularStairCount (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (m) (pos) (offset)) ))) (PreH29 : ((need = 0) -> ((1 <= offset) /\ (((@Znth Z) ((((pos + offset ) - 1 ) % ( m ) )) (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (0)) = 1)))) (PreH30 : (TreasureBuilding n m ss xs )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> (((pos + offset ) - 1 ) % ( m ) ))
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "offset" ) )) # Int  |-> offset)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
|--
  “ ((floor + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (floor + 1 )) ”
.

Definition treasure_hunt_safety_wit_36 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (oldkey: Z) (floor: Z) (base: Z) (pos: Z) (x: Z) (answer: Z) (j: Z) (count: Z) (offset: Z) (need: Z)  (PreH1 : (need <= 0)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= oldkey)) (PreH10 : (oldkey < 20123)) (PreH11 : (TreasureJourney ss xs m start floor pos oldkey )) (PreH12 : (1 <= x)) (PreH13 : (x <= 1000000)) (PreH14 : (x = ((@Znth Z) (pos) (((@Znth (@list Z)) (floor) (xs) ((@nil Z)))) (0)))) (PreH15 : (answer = ((oldkey + x ) % ( 20123 ) ))) (PreH16 : (0 <= answer)) (PreH17 : (answer < 20123)) (PreH18 : (j = m)) (PreH19 : (count = (sum (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))) (PreH20 : (1 <= count)) (PreH21 : (count <= m)) (PreH22 : (0 <= offset)) (PreH23 : (offset <= m)) (PreH24 : (0 <= need)) (PreH25 : (need <= count)) (PreH26 : (0 <= ((pos + offset ) % ( m ) ))) (PreH27 : (((pos + offset ) % ( m ) ) < m)) (PreH28 : (need = ((((x - 1 ) % ( count ) ) + 1 ) - (CircularStairCount (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (m) (pos) (offset)) ))) (PreH29 : ((need = 0) -> ((1 <= offset) /\ (((@Znth Z) ((((pos + offset ) - 1 ) % ( m ) )) (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (0)) = 1)))) (PreH30 : (TreasureBuilding n m ss xs )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "stairs" ) )) # Ptr  |-> stairs)
  **  ((( &( "signs" ) )) # Ptr  |-> signs)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "floor" ) )) # Int  |-> floor)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "pos" ) )) # Int  |-> (((pos + offset ) - 1 ) % ( m ) ))
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "offset" ) )) # Int  |-> offset)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition treasure_hunt_entail_wit_1 :=
(
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z)  (PreH1 : (0 <= start)) (PreH2 : (start < m)) (PreH3 : (TreasureBuilding n m ss xs )),
  (IntArray2.full stairs n m ss )
  **  (IntArray2.full signs n m xs )
|--
  “ (0 <= start) ”
  &&  “ (start < m) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= start) ”
  &&  “ (start < m) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < 20123) ”
  &&  “ (TreasureJourney ss xs m start 0 start 0 ) ”
  &&  “ (TreasureBuilding n m ss xs ) ”
  &&  (IntArray2.full stairs n m ss )
  **  (IntArray2.full signs n m xs )
) \/
(
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (start: Z)  (PreH1 : (0 <= start)) (PreH2 : (start < m)) (PreH3 : (TreasureBuilding n m ss xs )),
  TT && emp 
|--
  “ (TreasureJourney ss xs m start 0 start 0 ) ”
  &&  “ (0 <= n) ”
  &&  emp
).

Definition treasure_hunt_entail_wit_1_split_goal_1 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (start: Z)  (PreH1 : (0 <= start)) (PreH2 : (start < m)) (PreH3 : (TreasureBuilding n m ss xs )),
  (TreasureJourney ss xs m start 0 start 0 )
.

Definition treasure_hunt_entail_wit_1_split_goal_2 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (start: Z)  (PreH1 : (0 <= start)) (PreH2 : (start < m)) (PreH3 : (TreasureBuilding n m ss xs )),
  (0 <= n)
.

Definition treasure_hunt_entail_wit_2 :=
(
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (floor: Z) (pos: Z) (answer: Z)  (PreH1 : (floor < n)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor <= n)) (PreH6 : (0 <= pos)) (PreH7 : (pos < m)) (PreH8 : (0 <= answer)) (PreH9 : (answer < 20123)) (PreH10 : (TreasureJourney ss xs m start floor pos answer )) (PreH11 : (TreasureBuilding n m ss xs )),
  (IntArray2.full stairs n m ss )
  **  (IntArray2.full signs n m xs )
|--
  “ (0 <= start) ”
  &&  “ (start < m) ”
  &&  “ (0 <= floor) ”
  &&  “ (floor < n) ”
  &&  “ ((floor * m ) = (floor * m )) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos < m) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer < 20123) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= m) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 = (sum (((@sublist Z) (0) (0) (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))))))) ”
  &&  “ (TreasureJourney ss xs m start floor pos answer ) ”
  &&  “ (TreasureBuilding n m ss xs ) ”
  &&  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs (floor * m ) ((floor * m ) + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs (floor * m ) ((floor * m ) + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
) \/
(
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (floor: Z) (pos: Z) (answer: Z)  (PreH1 : (floor < n)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor <= n)) (PreH6 : (0 <= pos)) (PreH7 : (pos < m)) (PreH8 : (0 <= answer)) (PreH9 : (answer < 20123)) (PreH10 : (TreasureJourney ss xs m start floor pos answer )) (PreH11 : (TreasureBuilding n m ss xs )),
  (IntArray2.full stairs n m ss )
  **  (IntArray2.full signs n m xs )
|--
  “ (0 = (sum (((@sublist Z) (0) (0) (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))))))) ”
  &&  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs (floor * m ) ((floor * m ) + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs (floor * m ) ((floor * m ) + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
).

Definition treasure_hunt_entail_wit_2_split_goal_1 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (floor: Z) (pos: Z) (answer: Z)  (PreH1 : (floor < n)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor <= n)) (PreH6 : (0 <= pos)) (PreH7 : (pos < m)) (PreH8 : (0 <= answer)) (PreH9 : (answer < 20123)) (PreH10 : (TreasureJourney ss xs m start floor pos answer )) (PreH11 : (TreasureBuilding n m ss xs )),
  (IntArray2.full stairs n m ss )
  **  (IntArray2.full signs n m xs )
|--
  “ (0 = (sum (((@sublist Z) (0) (0) (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))))))) ”
.

Definition treasure_hunt_entail_wit_2_split_goal_spatial :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (floor: Z) (pos: Z) (answer: Z)  (PreH1 : (floor < n)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor <= n)) (PreH6 : (0 <= pos)) (PreH7 : (pos < m)) (PreH8 : (0 <= answer)) (PreH9 : (answer < 20123)) (PreH10 : (TreasureJourney ss xs m start floor pos answer )) (PreH11 : (TreasureBuilding n m ss xs )),
  (IntArray2.full stairs n m ss )
  **  (IntArray2.full signs n m xs )
|--
  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs (floor * m ) ((floor * m ) + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs (floor * m ) ((floor * m ) + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
.

Definition treasure_hunt_entail_wit_3 :=
(
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (floor: Z) (base: Z) (pos: Z) (answer: Z) (j: Z) (count: Z)  (PreH1 : (j < m)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer < 20123)) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (0 <= count)) (PreH14 : (count <= j)) (PreH15 : (count = (sum (((@sublist Z) (0) (j) (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))))) (PreH16 : (TreasureJourney ss xs m start floor pos answer )) (PreH17 : (TreasureBuilding n m ss xs )),
  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
|--
  “ (0 <= start) ”
  &&  “ (start < m) ”
  &&  “ (0 <= floor) ”
  &&  “ (floor < n) ”
  &&  “ (base = (floor * m )) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos < m) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer < 20123) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= m) ”
  &&  “ (0 <= (count + (Znth ((base + j ) - base ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) 0) )) ”
  &&  “ ((count + (Znth ((base + j ) - base ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) 0) ) <= (j + 1 )) ”
  &&  “ ((count + (Znth ((base + j ) - base ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) 0) ) = (sum (((@sublist Z) (0) ((j + 1 )) (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))))))) ”
  &&  “ (TreasureJourney ss xs m start floor pos answer ) ”
  &&  “ (TreasureBuilding n m ss xs ) ”
  &&  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
) \/
(
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (start: Z) (floor: Z) (base: Z) (pos: Z) (answer: Z) (j: Z) (count: Z)  (PreH1 : (j < m)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer < 20123)) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (0 <= count)) (PreH14 : (count <= j)) (PreH15 : (count = (sum (((@sublist Z) (0) (j) (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))))) (PreH16 : (TreasureJourney ss xs m start floor pos answer )) (PreH17 : (TreasureBuilding n m ss xs )),
  TT && emp 
|--
  “ ((count + (Znth (((floor * m ) + j ) - (floor * m ) ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) 0) ) = (sum (((@sublist Z) (0) ((j + 1 )) (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))))))) ”
  &&  “ ((count + (Znth (((floor * m ) + j ) - (floor * m ) ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) 0) ) <= (j + 1 )) ”
  &&  “ (0 <= (count + (Znth (((floor * m ) + j ) - (floor * m ) ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) 0) )) ”
  &&  emp
).

Definition treasure_hunt_entail_wit_3_split_goal_1 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (start: Z) (floor: Z) (base: Z) (pos: Z) (answer: Z) (j: Z) (count: Z)  (PreH1 : (j < m)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer < 20123)) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (0 <= count)) (PreH14 : (count <= j)) (PreH15 : (count = (sum (((@sublist Z) (0) (j) (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))))) (PreH16 : (TreasureJourney ss xs m start floor pos answer )) (PreH17 : (TreasureBuilding n m ss xs )),
  ((count + (Znth (((floor * m ) + j ) - (floor * m ) ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) 0) ) = (sum (((@sublist Z) (0) ((j + 1 )) (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))))
.

Definition treasure_hunt_entail_wit_3_split_goal_2 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (start: Z) (floor: Z) (base: Z) (pos: Z) (answer: Z) (j: Z) (count: Z)  (PreH1 : (j < m)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer < 20123)) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (0 <= count)) (PreH14 : (count <= j)) (PreH15 : (count = (sum (((@sublist Z) (0) (j) (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))))) (PreH16 : (TreasureJourney ss xs m start floor pos answer )) (PreH17 : (TreasureBuilding n m ss xs )),
  ((count + (Znth (((floor * m ) + j ) - (floor * m ) ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) 0) ) <= (j + 1 ))
.

Definition treasure_hunt_entail_wit_3_split_goal_3 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (start: Z) (floor: Z) (base: Z) (pos: Z) (answer: Z) (j: Z) (count: Z)  (PreH1 : (j < m)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer < 20123)) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (0 <= count)) (PreH14 : (count <= j)) (PreH15 : (count = (sum (((@sublist Z) (0) (j) (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))))) (PreH16 : (TreasureJourney ss xs m start floor pos answer )) (PreH17 : (TreasureBuilding n m ss xs )),
  (0 <= (count + (Znth (((floor * m ) + j ) - (floor * m ) ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) 0) ))
.

Definition treasure_hunt_entail_wit_4 :=
(
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (floor: Z) (base: Z) (pos: Z) (answer: Z) (j: Z) (count: Z)  (PreH1 : (j >= m)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer < 20123)) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (0 <= count)) (PreH14 : (count <= j)) (PreH15 : (count = (sum (((@sublist Z) (0) (j) (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))))) (PreH16 : (TreasureJourney ss xs m start floor pos answer )) (PreH17 : (TreasureBuilding n m ss xs )),
  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
|--
  EX (oldkey: Z) ,
  “ (0 <= start) ”
  &&  “ (start < m) ”
  &&  “ (0 <= floor) ”
  &&  “ (floor < n) ”
  &&  “ (base = (floor * m )) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos < m) ”
  &&  “ (0 <= oldkey) ”
  &&  “ (oldkey < 20123) ”
  &&  “ (TreasureJourney ss xs m start floor pos oldkey ) ”
  &&  “ (1 <= (Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0)) ”
  &&  “ ((Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) <= 1000000) ”
  &&  “ ((Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) = ((@Znth Z) (pos) (((@Znth (@list Z)) (floor) (xs) ((@nil Z)))) (0))) ”
  &&  “ (((answer + (Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) ) % ( 20123 ) ) = ((oldkey + (Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) ) % ( 20123 ) )) ”
  &&  “ (0 <= ((answer + (Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) ) % ( 20123 ) )) ”
  &&  “ (((answer + (Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) ) % ( 20123 ) ) < 20123) ”
  &&  “ (j = m) ”
  &&  “ (count = (sum (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))))) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= m) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= m) ”
  &&  “ (0 <= ((((Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) - 1 ) % ( count ) ) + 1 )) ”
  &&  “ (((((Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) - 1 ) % ( count ) ) + 1 ) <= count) ”
  &&  “ (0 <= ((pos + 0 ) % ( m ) )) ”
  &&  “ (((pos + 0 ) % ( m ) ) < m) ”
  &&  “ (((((Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) - 1 ) % ( count ) ) + 1 ) = (((((Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) - 1 ) % ( count ) ) + 1 ) - (CircularStairCount (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (m) (pos) (0)) )) ”
  &&  “ ((((((Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) - 1 ) % ( count ) ) + 1 ) = 0) -> ((1 <= 0) /\ (((@Znth Z) ((((pos + 0 ) - 1 ) % ( m ) )) (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (0)) = 1))) ”
  &&  “ (TreasureBuilding n m ss xs ) ”
  &&  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
) \/
(
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (start: Z) (floor: Z) (base: Z) (pos: Z) (answer: Z) (j: Z) (count: Z)  (PreH1 : (j >= m)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer < 20123)) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (0 <= count)) (PreH14 : (count <= j)) (PreH15 : (count = (sum (((@sublist Z) (0) (j) (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))))) (PreH16 : (TreasureJourney ss xs m start floor pos answer )) (PreH17 : (TreasureBuilding n m ss xs )),
  TT && emp 
|--
  “ ((((((Znth (((floor * m ) + pos ) - (floor * m ) ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) - 1 ) % ( count ) ) + 1 ) = 0) -> ((1 <= 0) /\ (((@Znth Z) ((((pos + 0 ) - 1 ) % ( m ) )) (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (0)) = 1))) ”
  &&  “ (((((Znth (((floor * m ) + pos ) - (floor * m ) ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) - 1 ) % ( count ) ) + 1 ) = (((((Znth (((floor * m ) + pos ) - (floor * m ) ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) - 1 ) % ( count ) ) + 1 ) - (CircularStairCount (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (m) (pos) (0)) )) ”
  &&  “ (((pos + 0 ) % ( m ) ) < m) ”
  &&  “ (0 <= ((pos + 0 ) % ( m ) )) ”
  &&  “ (((((Znth (((floor * m ) + pos ) - (floor * m ) ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) - 1 ) % ( count ) ) + 1 ) <= count) ”
  &&  “ (0 <= ((((Znth (((floor * m ) + pos ) - (floor * m ) ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) - 1 ) % ( count ) ) + 1 )) ”
  &&  “ (1 <= count) ”
  &&  “ (count = (sum (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))))) ”
  &&  “ (((answer + (Znth (((floor * m ) + pos ) - (floor * m ) ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) ) % ( 20123 ) ) < 20123) ”
  &&  “ (0 <= ((answer + (Znth (((floor * m ) + pos ) - (floor * m ) ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) ) % ( 20123 ) )) ”
  &&  “ ((Znth (((floor * m ) + pos ) - (floor * m ) ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) = ((@Znth Z) (pos) (((@Znth (@list Z)) (floor) (xs) ((@nil Z)))) (0))) ”
  &&  “ ((Znth (((floor * m ) + pos ) - (floor * m ) ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) <= 1000000) ”
  &&  “ (1 <= (Znth (((floor * m ) + pos ) - (floor * m ) ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0)) ”
  &&  emp
).

Definition treasure_hunt_entail_wit_4_split_goal_1 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (start: Z) (floor: Z) (base: Z) (pos: Z) (answer: Z) (j: Z) (count: Z)  (PreH1 : (j >= m)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer < 20123)) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (0 <= count)) (PreH14 : (count <= j)) (PreH15 : (count = (sum (((@sublist Z) (0) (j) (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))))) (PreH16 : (TreasureJourney ss xs m start floor pos answer )) (PreH17 : (TreasureBuilding n m ss xs )),
  ((((((Znth (((floor * m ) + pos ) - (floor * m ) ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) - 1 ) % ( count ) ) + 1 ) = 0) -> ((1 <= 0) /\ (((@Znth Z) ((((pos + 0 ) - 1 ) % ( m ) )) (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (0)) = 1)))
.

Definition treasure_hunt_entail_wit_4_split_goal_2 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (start: Z) (floor: Z) (base: Z) (pos: Z) (answer: Z) (j: Z) (count: Z)  (PreH1 : (j >= m)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer < 20123)) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (0 <= count)) (PreH14 : (count <= j)) (PreH15 : (count = (sum (((@sublist Z) (0) (j) (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))))) (PreH16 : (TreasureJourney ss xs m start floor pos answer )) (PreH17 : (TreasureBuilding n m ss xs )),
  (((((Znth (((floor * m ) + pos ) - (floor * m ) ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) - 1 ) % ( count ) ) + 1 ) = (((((Znth (((floor * m ) + pos ) - (floor * m ) ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) - 1 ) % ( count ) ) + 1 ) - (CircularStairCount (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (m) (pos) (0)) ))
.

Definition treasure_hunt_entail_wit_4_split_goal_3 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (start: Z) (floor: Z) (base: Z) (pos: Z) (answer: Z) (j: Z) (count: Z)  (PreH1 : (j >= m)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer < 20123)) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (0 <= count)) (PreH14 : (count <= j)) (PreH15 : (count = (sum (((@sublist Z) (0) (j) (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))))) (PreH16 : (TreasureJourney ss xs m start floor pos answer )) (PreH17 : (TreasureBuilding n m ss xs )),
  (((pos + 0 ) % ( m ) ) < m)
.

Definition treasure_hunt_entail_wit_4_split_goal_4 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (start: Z) (floor: Z) (base: Z) (pos: Z) (answer: Z) (j: Z) (count: Z)  (PreH1 : (j >= m)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer < 20123)) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (0 <= count)) (PreH14 : (count <= j)) (PreH15 : (count = (sum (((@sublist Z) (0) (j) (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))))) (PreH16 : (TreasureJourney ss xs m start floor pos answer )) (PreH17 : (TreasureBuilding n m ss xs )),
  (0 <= ((pos + 0 ) % ( m ) ))
.

Definition treasure_hunt_entail_wit_4_split_goal_5 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (start: Z) (floor: Z) (base: Z) (pos: Z) (answer: Z) (j: Z) (count: Z)  (PreH1 : (j >= m)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer < 20123)) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (0 <= count)) (PreH14 : (count <= j)) (PreH15 : (count = (sum (((@sublist Z) (0) (j) (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))))) (PreH16 : (TreasureJourney ss xs m start floor pos answer )) (PreH17 : (TreasureBuilding n m ss xs )),
  (((((Znth (((floor * m ) + pos ) - (floor * m ) ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) - 1 ) % ( count ) ) + 1 ) <= count)
.

Definition treasure_hunt_entail_wit_4_split_goal_6 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (start: Z) (floor: Z) (base: Z) (pos: Z) (answer: Z) (j: Z) (count: Z)  (PreH1 : (j >= m)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer < 20123)) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (0 <= count)) (PreH14 : (count <= j)) (PreH15 : (count = (sum (((@sublist Z) (0) (j) (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))))) (PreH16 : (TreasureJourney ss xs m start floor pos answer )) (PreH17 : (TreasureBuilding n m ss xs )),
  (0 <= ((((Znth (((floor * m ) + pos ) - (floor * m ) ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) - 1 ) % ( count ) ) + 1 ))
.

Definition treasure_hunt_entail_wit_4_split_goal_7 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (start: Z) (floor: Z) (base: Z) (pos: Z) (answer: Z) (j: Z) (count: Z)  (PreH1 : (j >= m)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer < 20123)) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (0 <= count)) (PreH14 : (count <= j)) (PreH15 : (count = (sum (((@sublist Z) (0) (j) (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))))) (PreH16 : (TreasureJourney ss xs m start floor pos answer )) (PreH17 : (TreasureBuilding n m ss xs )),
  (1 <= count)
.

Definition treasure_hunt_entail_wit_4_split_goal_8 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (start: Z) (floor: Z) (base: Z) (pos: Z) (answer: Z) (j: Z) (count: Z)  (PreH1 : (j >= m)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer < 20123)) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (0 <= count)) (PreH14 : (count <= j)) (PreH15 : (count = (sum (((@sublist Z) (0) (j) (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))))) (PreH16 : (TreasureJourney ss xs m start floor pos answer )) (PreH17 : (TreasureBuilding n m ss xs )),
  (count = (sum (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))
.

Definition treasure_hunt_entail_wit_4_split_goal_9 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (start: Z) (floor: Z) (base: Z) (pos: Z) (answer: Z) (j: Z) (count: Z)  (PreH1 : (j >= m)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer < 20123)) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (0 <= count)) (PreH14 : (count <= j)) (PreH15 : (count = (sum (((@sublist Z) (0) (j) (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))))) (PreH16 : (TreasureJourney ss xs m start floor pos answer )) (PreH17 : (TreasureBuilding n m ss xs )),
  (((answer + (Znth (((floor * m ) + pos ) - (floor * m ) ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) ) % ( 20123 ) ) < 20123)
.

Definition treasure_hunt_entail_wit_4_split_goal_10 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (start: Z) (floor: Z) (base: Z) (pos: Z) (answer: Z) (j: Z) (count: Z)  (PreH1 : (j >= m)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer < 20123)) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (0 <= count)) (PreH14 : (count <= j)) (PreH15 : (count = (sum (((@sublist Z) (0) (j) (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))))) (PreH16 : (TreasureJourney ss xs m start floor pos answer )) (PreH17 : (TreasureBuilding n m ss xs )),
  (0 <= ((answer + (Znth (((floor * m ) + pos ) - (floor * m ) ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) ) % ( 20123 ) ))
.

Definition treasure_hunt_entail_wit_4_split_goal_11 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (start: Z) (floor: Z) (base: Z) (pos: Z) (answer: Z) (j: Z) (count: Z)  (PreH1 : (j >= m)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer < 20123)) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (0 <= count)) (PreH14 : (count <= j)) (PreH15 : (count = (sum (((@sublist Z) (0) (j) (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))))) (PreH16 : (TreasureJourney ss xs m start floor pos answer )) (PreH17 : (TreasureBuilding n m ss xs )),
  ((Znth (((floor * m ) + pos ) - (floor * m ) ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) = ((@Znth Z) (pos) (((@Znth (@list Z)) (floor) (xs) ((@nil Z)))) (0)))
.

Definition treasure_hunt_entail_wit_4_split_goal_12 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (start: Z) (floor: Z) (base: Z) (pos: Z) (answer: Z) (j: Z) (count: Z)  (PreH1 : (j >= m)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer < 20123)) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (0 <= count)) (PreH14 : (count <= j)) (PreH15 : (count = (sum (((@sublist Z) (0) (j) (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))))) (PreH16 : (TreasureJourney ss xs m start floor pos answer )) (PreH17 : (TreasureBuilding n m ss xs )),
  ((Znth (((floor * m ) + pos ) - (floor * m ) ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0) <= 1000000)
.

Definition treasure_hunt_entail_wit_4_split_goal_13 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (start: Z) (floor: Z) (base: Z) (pos: Z) (answer: Z) (j: Z) (count: Z)  (PreH1 : (j >= m)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer < 20123)) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (0 <= count)) (PreH14 : (count <= j)) (PreH15 : (count = (sum (((@sublist Z) (0) (j) (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))))) (PreH16 : (TreasureJourney ss xs m start floor pos answer )) (PreH17 : (TreasureBuilding n m ss xs )),
  (1 <= (Znth (((floor * m ) + pos ) - (floor * m ) ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0))
.

Definition treasure_hunt_entail_wit_5_1 :=
(
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (oldkey: Z) (floor: Z) (base: Z) (pos: Z) (x: Z) (answer: Z) (j: Z) (count: Z) (offset: Z) (need: Z)  (PreH1 : ((Znth ((base + ((pos + offset ) % ( m ) ) ) - base ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) 0) = 1)) (PreH2 : (need > 0)) (PreH3 : (0 <= start)) (PreH4 : (start < m)) (PreH5 : (0 <= floor)) (PreH6 : (floor < n)) (PreH7 : (base = (floor * m ))) (PreH8 : (0 <= pos)) (PreH9 : (pos < m)) (PreH10 : (0 <= oldkey)) (PreH11 : (oldkey < 20123)) (PreH12 : (TreasureJourney ss xs m start floor pos oldkey )) (PreH13 : (1 <= x)) (PreH14 : (x <= 1000000)) (PreH15 : (x = ((@Znth Z) (pos) (((@Znth (@list Z)) (floor) (xs) ((@nil Z)))) (0)))) (PreH16 : (answer = ((oldkey + x ) % ( 20123 ) ))) (PreH17 : (0 <= answer)) (PreH18 : (answer < 20123)) (PreH19 : (j = m)) (PreH20 : (count = (sum (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))) (PreH21 : (1 <= count)) (PreH22 : (count <= m)) (PreH23 : (0 <= offset)) (PreH24 : (offset <= m)) (PreH25 : (0 <= need)) (PreH26 : (need <= count)) (PreH27 : (0 <= ((pos + offset ) % ( m ) ))) (PreH28 : (((pos + offset ) % ( m ) ) < m)) (PreH29 : (need = ((((x - 1 ) % ( count ) ) + 1 ) - (CircularStairCount (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (m) (pos) (offset)) ))) (PreH30 : ((need = 0) -> ((1 <= offset) /\ (((@Znth Z) ((((pos + offset ) - 1 ) % ( m ) )) (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (0)) = 1)))) (PreH31 : (TreasureBuilding n m ss xs )),
  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
|--
  EX (oldkey_2: Z) ,
  “ (0 <= start) ”
  &&  “ (start < m) ”
  &&  “ (0 <= floor) ”
  &&  “ (floor < n) ”
  &&  “ (base = (floor * m )) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos < m) ”
  &&  “ (0 <= oldkey_2) ”
  &&  “ (oldkey_2 < 20123) ”
  &&  “ (TreasureJourney ss xs m start floor pos oldkey_2 ) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= 1000000) ”
  &&  “ (x = ((@Znth Z) (pos) (((@Znth (@list Z)) (floor) (xs) ((@nil Z)))) (0))) ”
  &&  “ (answer = ((oldkey_2 + x ) % ( 20123 ) )) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer < 20123) ”
  &&  “ (j = m) ”
  &&  “ (count = (sum (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))))) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= m) ”
  &&  “ (0 <= (offset + 1 )) ”
  &&  “ ((offset + 1 ) <= m) ”
  &&  “ (0 <= (need - 1 )) ”
  &&  “ ((need - 1 ) <= count) ”
  &&  “ (0 <= ((pos + (offset + 1 ) ) % ( m ) )) ”
  &&  “ (((pos + (offset + 1 ) ) % ( m ) ) < m) ”
  &&  “ ((need - 1 ) = ((((x - 1 ) % ( count ) ) + 1 ) - (CircularStairCount (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (m) (pos) ((offset + 1 ))) )) ”
  &&  “ (((need - 1 ) = 0) -> ((1 <= (offset + 1 )) /\ (((@Znth Z) ((((pos + (offset + 1 ) ) - 1 ) % ( m ) )) (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (0)) = 1))) ”
  &&  “ (TreasureBuilding n m ss xs ) ”
  &&  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
) \/
(
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (start: Z) (oldkey: Z) (floor: Z) (base: Z) (pos: Z) (x: Z) (answer: Z) (j: Z) (count: Z) (offset: Z) (need: Z)  (PreH1 : ((Znth ((base + ((pos + offset ) % ( m ) ) ) - base ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) 0) = 1)) (PreH2 : (need > 0)) (PreH3 : (0 <= start)) (PreH4 : (start < m)) (PreH5 : (0 <= floor)) (PreH6 : (floor < n)) (PreH7 : (base = (floor * m ))) (PreH8 : (0 <= pos)) (PreH9 : (pos < m)) (PreH10 : (0 <= oldkey)) (PreH11 : (oldkey < 20123)) (PreH12 : (TreasureJourney ss xs m start floor pos oldkey )) (PreH13 : (1 <= x)) (PreH14 : (x <= 1000000)) (PreH15 : (x = ((@Znth Z) (pos) (((@Znth (@list Z)) (floor) (xs) ((@nil Z)))) (0)))) (PreH16 : (answer = ((oldkey + x ) % ( 20123 ) ))) (PreH17 : (0 <= answer)) (PreH18 : (answer < 20123)) (PreH19 : (j = m)) (PreH20 : (count = (sum (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))) (PreH21 : (1 <= count)) (PreH22 : (count <= m)) (PreH23 : (0 <= offset)) (PreH24 : (offset <= m)) (PreH25 : (0 <= need)) (PreH26 : (need <= count)) (PreH27 : (0 <= ((pos + offset ) % ( m ) ))) (PreH28 : (((pos + offset ) % ( m ) ) < m)) (PreH29 : (need = ((((x - 1 ) % ( count ) ) + 1 ) - (CircularStairCount (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (m) (pos) (offset)) ))) (PreH30 : ((need = 0) -> ((1 <= offset) /\ (((@Znth Z) ((((pos + offset ) - 1 ) % ( m ) )) (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (0)) = 1)))) (PreH31 : (TreasureBuilding n m ss xs )),
  TT && emp 
|--
  EX (oldkey_2: Z) ,
  “ (0 <= oldkey_2) ”
  &&  “ (oldkey_2 < 20123) ”
  &&  “ (TreasureJourney ss xs m start floor pos oldkey_2 ) ”
  &&  “ (((oldkey + x ) % ( 20123 ) ) = ((oldkey_2 + ((@Znth Z) (pos) (((@Znth (@list Z)) (floor) (xs) ((@nil Z)))) (0)) ) % ( 20123 ) )) ”
  &&  “ (0 <= (offset + 1 )) ”
  &&  “ ((offset + 1 ) <= m) ”
  &&  “ (0 <= (((((x - 1 ) % ( count ) ) + 1 ) - (CircularStairCount (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (m) (pos) (offset)) ) - 1 )) ”
  &&  “ ((((((x - 1 ) % ( count ) ) + 1 ) - (CircularStairCount (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (m) (pos) (offset)) ) - 1 ) <= (sum (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))))) ”
  &&  “ (0 <= ((pos + (offset + 1 ) ) % ( m ) )) ”
  &&  “ (((pos + (offset + 1 ) ) % ( m ) ) < m) ”
  &&  “ ((((((x - 1 ) % ( count ) ) + 1 ) - (CircularStairCount (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (m) (pos) (offset)) ) - 1 ) = ((((((@Znth Z) (pos) (((@Znth (@list Z)) (floor) (xs) ((@nil Z)))) (0)) - 1 ) % ( (sum (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))) ) ) + 1 ) - (CircularStairCount (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (m) (pos) ((offset + 1 ))) )) ”
  &&  “ (((((((x - 1 ) % ( count ) ) + 1 ) - (CircularStairCount (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (m) (pos) (offset)) ) - 1 ) = 0) -> ((1 <= (offset + 1 )) /\ (((@Znth Z) ((((pos + (offset + 1 ) ) - 1 ) % ( m ) )) (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (0)) = 1))) ”
  &&  emp
).

Definition treasure_hunt_entail_wit_5_2 :=
(
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (oldkey: Z) (floor: Z) (base: Z) (pos: Z) (x: Z) (answer: Z) (j: Z) (count: Z) (offset: Z) (need: Z)  (PreH1 : ((Znth ((base + ((pos + offset ) % ( m ) ) ) - base ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) 0) <> 1)) (PreH2 : (need > 0)) (PreH3 : (0 <= start)) (PreH4 : (start < m)) (PreH5 : (0 <= floor)) (PreH6 : (floor < n)) (PreH7 : (base = (floor * m ))) (PreH8 : (0 <= pos)) (PreH9 : (pos < m)) (PreH10 : (0 <= oldkey)) (PreH11 : (oldkey < 20123)) (PreH12 : (TreasureJourney ss xs m start floor pos oldkey )) (PreH13 : (1 <= x)) (PreH14 : (x <= 1000000)) (PreH15 : (x = ((@Znth Z) (pos) (((@Znth (@list Z)) (floor) (xs) ((@nil Z)))) (0)))) (PreH16 : (answer = ((oldkey + x ) % ( 20123 ) ))) (PreH17 : (0 <= answer)) (PreH18 : (answer < 20123)) (PreH19 : (j = m)) (PreH20 : (count = (sum (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))) (PreH21 : (1 <= count)) (PreH22 : (count <= m)) (PreH23 : (0 <= offset)) (PreH24 : (offset <= m)) (PreH25 : (0 <= need)) (PreH26 : (need <= count)) (PreH27 : (0 <= ((pos + offset ) % ( m ) ))) (PreH28 : (((pos + offset ) % ( m ) ) < m)) (PreH29 : (need = ((((x - 1 ) % ( count ) ) + 1 ) - (CircularStairCount (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (m) (pos) (offset)) ))) (PreH30 : ((need = 0) -> ((1 <= offset) /\ (((@Znth Z) ((((pos + offset ) - 1 ) % ( m ) )) (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (0)) = 1)))) (PreH31 : (TreasureBuilding n m ss xs )),
  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
|--
  EX (oldkey_2: Z) ,
  “ (0 <= start) ”
  &&  “ (start < m) ”
  &&  “ (0 <= floor) ”
  &&  “ (floor < n) ”
  &&  “ (base = (floor * m )) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos < m) ”
  &&  “ (0 <= oldkey_2) ”
  &&  “ (oldkey_2 < 20123) ”
  &&  “ (TreasureJourney ss xs m start floor pos oldkey_2 ) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= 1000000) ”
  &&  “ (x = ((@Znth Z) (pos) (((@Znth (@list Z)) (floor) (xs) ((@nil Z)))) (0))) ”
  &&  “ (answer = ((oldkey_2 + x ) % ( 20123 ) )) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer < 20123) ”
  &&  “ (j = m) ”
  &&  “ (count = (sum (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))))) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= m) ”
  &&  “ (0 <= (offset + 1 )) ”
  &&  “ ((offset + 1 ) <= m) ”
  &&  “ (0 <= need) ”
  &&  “ (need <= count) ”
  &&  “ (0 <= ((pos + (offset + 1 ) ) % ( m ) )) ”
  &&  “ (((pos + (offset + 1 ) ) % ( m ) ) < m) ”
  &&  “ (need = ((((x - 1 ) % ( count ) ) + 1 ) - (CircularStairCount (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (m) (pos) ((offset + 1 ))) )) ”
  &&  “ ((need = 0) -> ((1 <= (offset + 1 )) /\ (((@Znth Z) ((((pos + (offset + 1 ) ) - 1 ) % ( m ) )) (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (0)) = 1))) ”
  &&  “ (TreasureBuilding n m ss xs ) ”
  &&  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
) \/
(
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (start: Z) (oldkey: Z) (floor: Z) (base: Z) (pos: Z) (x: Z) (answer: Z) (j: Z) (count: Z) (offset: Z) (need: Z)  (PreH1 : ((Znth ((base + ((pos + offset ) % ( m ) ) ) - base ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) 0) <> 1)) (PreH2 : (need > 0)) (PreH3 : (0 <= start)) (PreH4 : (start < m)) (PreH5 : (0 <= floor)) (PreH6 : (floor < n)) (PreH7 : (base = (floor * m ))) (PreH8 : (0 <= pos)) (PreH9 : (pos < m)) (PreH10 : (0 <= oldkey)) (PreH11 : (oldkey < 20123)) (PreH12 : (TreasureJourney ss xs m start floor pos oldkey )) (PreH13 : (1 <= x)) (PreH14 : (x <= 1000000)) (PreH15 : (x = ((@Znth Z) (pos) (((@Znth (@list Z)) (floor) (xs) ((@nil Z)))) (0)))) (PreH16 : (answer = ((oldkey + x ) % ( 20123 ) ))) (PreH17 : (0 <= answer)) (PreH18 : (answer < 20123)) (PreH19 : (j = m)) (PreH20 : (count = (sum (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))) (PreH21 : (1 <= count)) (PreH22 : (count <= m)) (PreH23 : (0 <= offset)) (PreH24 : (offset <= m)) (PreH25 : (0 <= need)) (PreH26 : (need <= count)) (PreH27 : (0 <= ((pos + offset ) % ( m ) ))) (PreH28 : (((pos + offset ) % ( m ) ) < m)) (PreH29 : (need = ((((x - 1 ) % ( count ) ) + 1 ) - (CircularStairCount (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (m) (pos) (offset)) ))) (PreH30 : ((need = 0) -> ((1 <= offset) /\ (((@Znth Z) ((((pos + offset ) - 1 ) % ( m ) )) (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (0)) = 1)))) (PreH31 : (TreasureBuilding n m ss xs )),
  TT && emp 
|--
  EX (oldkey_2: Z) ,
  “ (0 <= oldkey_2) ”
  &&  “ (oldkey_2 < 20123) ”
  &&  “ (TreasureJourney ss xs m start floor pos oldkey_2 ) ”
  &&  “ (((oldkey + x ) % ( 20123 ) ) = ((oldkey_2 + ((@Znth Z) (pos) (((@Znth (@list Z)) (floor) (xs) ((@nil Z)))) (0)) ) % ( 20123 ) )) ”
  &&  “ (0 <= (offset + 1 )) ”
  &&  “ ((offset + 1 ) <= m) ”
  &&  “ (0 <= ((pos + (offset + 1 ) ) % ( m ) )) ”
  &&  “ (((pos + (offset + 1 ) ) % ( m ) ) < m) ”
  &&  “ (((((x - 1 ) % ( count ) ) + 1 ) - (CircularStairCount (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (m) (pos) (offset)) ) = ((((((@Znth Z) (pos) (((@Znth (@list Z)) (floor) (xs) ((@nil Z)))) (0)) - 1 ) % ( (sum (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))) ) ) + 1 ) - (CircularStairCount (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (m) (pos) ((offset + 1 ))) )) ”
  &&  “ ((((((x - 1 ) % ( count ) ) + 1 ) - (CircularStairCount (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (m) (pos) (offset)) ) = 0) -> ((1 <= (offset + 1 )) /\ (((@Znth Z) ((((pos + (offset + 1 ) ) - 1 ) % ( m ) )) (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (0)) = 1))) ”
  &&  emp
).

Definition treasure_hunt_entail_wit_6 :=
(
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (oldkey: Z) (floor: Z) (base: Z) (pos: Z) (x: Z) (answer: Z) (j: Z) (count: Z) (offset: Z) (need: Z)  (PreH1 : (need <= 0)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= oldkey)) (PreH10 : (oldkey < 20123)) (PreH11 : (TreasureJourney ss xs m start floor pos oldkey )) (PreH12 : (1 <= x)) (PreH13 : (x <= 1000000)) (PreH14 : (x = ((@Znth Z) (pos) (((@Znth (@list Z)) (floor) (xs) ((@nil Z)))) (0)))) (PreH15 : (answer = ((oldkey + x ) % ( 20123 ) ))) (PreH16 : (0 <= answer)) (PreH17 : (answer < 20123)) (PreH18 : (j = m)) (PreH19 : (count = (sum (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))) (PreH20 : (1 <= count)) (PreH21 : (count <= m)) (PreH22 : (0 <= offset)) (PreH23 : (offset <= m)) (PreH24 : (0 <= need)) (PreH25 : (need <= count)) (PreH26 : (0 <= ((pos + offset ) % ( m ) ))) (PreH27 : (((pos + offset ) % ( m ) ) < m)) (PreH28 : (need = ((((x - 1 ) % ( count ) ) + 1 ) - (CircularStairCount (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (m) (pos) (offset)) ))) (PreH29 : ((need = 0) -> ((1 <= offset) /\ (((@Znth Z) ((((pos + offset ) - 1 ) % ( m ) )) (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (0)) = 1)))) (PreH30 : (TreasureBuilding n m ss xs )),
  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
|--
  “ (0 <= start) ”
  &&  “ (start < m) ”
  &&  “ (0 <= (floor + 1 )) ”
  &&  “ ((floor + 1 ) <= n) ”
  &&  “ (0 <= (((pos + offset ) - 1 ) % ( m ) )) ”
  &&  “ ((((pos + offset ) - 1 ) % ( m ) ) < m) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer < 20123) ”
  &&  “ (TreasureJourney ss xs m start (floor + 1 ) (((pos + offset ) - 1 ) % ( m ) ) answer ) ”
  &&  “ (TreasureBuilding n m ss xs ) ”
  &&  (IntArray2.full stairs n m ss )
  **  (IntArray2.full signs n m xs )
) \/
(
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (oldkey: Z) (floor: Z) (base: Z) (pos: Z) (x: Z) (answer: Z) (j: Z) (count: Z) (offset: Z) (need: Z)  (PreH1 : (need <= 0)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= oldkey)) (PreH10 : (oldkey < 20123)) (PreH11 : (TreasureJourney ss xs m start floor pos oldkey )) (PreH12 : (1 <= x)) (PreH13 : (x <= 1000000)) (PreH14 : (x = ((@Znth Z) (pos) (((@Znth (@list Z)) (floor) (xs) ((@nil Z)))) (0)))) (PreH15 : (answer = ((oldkey + x ) % ( 20123 ) ))) (PreH16 : (0 <= answer)) (PreH17 : (answer < 20123)) (PreH18 : (j = m)) (PreH19 : (count = (sum (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))) (PreH20 : (1 <= count)) (PreH21 : (count <= m)) (PreH22 : (0 <= offset)) (PreH23 : (offset <= m)) (PreH24 : (0 <= need)) (PreH25 : (need <= count)) (PreH26 : (0 <= ((pos + offset ) % ( m ) ))) (PreH27 : (((pos + offset ) % ( m ) ) < m)) (PreH28 : (need = ((((x - 1 ) % ( count ) ) + 1 ) - (CircularStairCount (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (m) (pos) (offset)) ))) (PreH29 : ((need = 0) -> ((1 <= offset) /\ (((@Znth Z) ((((pos + offset ) - 1 ) % ( m ) )) (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (0)) = 1)))) (PreH30 : (TreasureBuilding n m ss xs )),
  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
|--
  “ (TreasureJourney ss xs m start (floor + 1 ) (((pos + offset ) - 1 ) % ( m ) ) ((oldkey + x ) % ( 20123 ) ) ) ”
  &&  “ ((((pos + offset ) - 1 ) % ( m ) ) < m) ”
  &&  “ (0 <= (((pos + offset ) - 1 ) % ( m ) )) ”
  &&  (IntArray2.full stairs n m ss )
  **  (IntArray2.full signs n m xs )
).

Definition treasure_hunt_entail_wit_6_split_goal_1 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (oldkey: Z) (floor: Z) (base: Z) (pos: Z) (x: Z) (answer: Z) (j: Z) (count: Z) (offset: Z) (need: Z)  (PreH1 : (need <= 0)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= oldkey)) (PreH10 : (oldkey < 20123)) (PreH11 : (TreasureJourney ss xs m start floor pos oldkey )) (PreH12 : (1 <= x)) (PreH13 : (x <= 1000000)) (PreH14 : (x = ((@Znth Z) (pos) (((@Znth (@list Z)) (floor) (xs) ((@nil Z)))) (0)))) (PreH15 : (answer = ((oldkey + x ) % ( 20123 ) ))) (PreH16 : (0 <= answer)) (PreH17 : (answer < 20123)) (PreH18 : (j = m)) (PreH19 : (count = (sum (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))) (PreH20 : (1 <= count)) (PreH21 : (count <= m)) (PreH22 : (0 <= offset)) (PreH23 : (offset <= m)) (PreH24 : (0 <= need)) (PreH25 : (need <= count)) (PreH26 : (0 <= ((pos + offset ) % ( m ) ))) (PreH27 : (((pos + offset ) % ( m ) ) < m)) (PreH28 : (need = ((((x - 1 ) % ( count ) ) + 1 ) - (CircularStairCount (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (m) (pos) (offset)) ))) (PreH29 : ((need = 0) -> ((1 <= offset) /\ (((@Znth Z) ((((pos + offset ) - 1 ) % ( m ) )) (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (0)) = 1)))) (PreH30 : (TreasureBuilding n m ss xs )),
  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
|--
  “ (TreasureJourney ss xs m start (floor + 1 ) (((pos + offset ) - 1 ) % ( m ) ) ((oldkey + x ) % ( 20123 ) ) ) ”
.

Definition treasure_hunt_entail_wit_6_split_goal_2 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (oldkey: Z) (floor: Z) (base: Z) (pos: Z) (x: Z) (answer: Z) (j: Z) (count: Z) (offset: Z) (need: Z)  (PreH1 : (need <= 0)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= oldkey)) (PreH10 : (oldkey < 20123)) (PreH11 : (TreasureJourney ss xs m start floor pos oldkey )) (PreH12 : (1 <= x)) (PreH13 : (x <= 1000000)) (PreH14 : (x = ((@Znth Z) (pos) (((@Znth (@list Z)) (floor) (xs) ((@nil Z)))) (0)))) (PreH15 : (answer = ((oldkey + x ) % ( 20123 ) ))) (PreH16 : (0 <= answer)) (PreH17 : (answer < 20123)) (PreH18 : (j = m)) (PreH19 : (count = (sum (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))) (PreH20 : (1 <= count)) (PreH21 : (count <= m)) (PreH22 : (0 <= offset)) (PreH23 : (offset <= m)) (PreH24 : (0 <= need)) (PreH25 : (need <= count)) (PreH26 : (0 <= ((pos + offset ) % ( m ) ))) (PreH27 : (((pos + offset ) % ( m ) ) < m)) (PreH28 : (need = ((((x - 1 ) % ( count ) ) + 1 ) - (CircularStairCount (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (m) (pos) (offset)) ))) (PreH29 : ((need = 0) -> ((1 <= offset) /\ (((@Znth Z) ((((pos + offset ) - 1 ) % ( m ) )) (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (0)) = 1)))) (PreH30 : (TreasureBuilding n m ss xs )),
  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
|--
  “ ((((pos + offset ) - 1 ) % ( m ) ) < m) ”
.

Definition treasure_hunt_entail_wit_6_split_goal_3 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (oldkey: Z) (floor: Z) (base: Z) (pos: Z) (x: Z) (answer: Z) (j: Z) (count: Z) (offset: Z) (need: Z)  (PreH1 : (need <= 0)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= oldkey)) (PreH10 : (oldkey < 20123)) (PreH11 : (TreasureJourney ss xs m start floor pos oldkey )) (PreH12 : (1 <= x)) (PreH13 : (x <= 1000000)) (PreH14 : (x = ((@Znth Z) (pos) (((@Znth (@list Z)) (floor) (xs) ((@nil Z)))) (0)))) (PreH15 : (answer = ((oldkey + x ) % ( 20123 ) ))) (PreH16 : (0 <= answer)) (PreH17 : (answer < 20123)) (PreH18 : (j = m)) (PreH19 : (count = (sum (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))) (PreH20 : (1 <= count)) (PreH21 : (count <= m)) (PreH22 : (0 <= offset)) (PreH23 : (offset <= m)) (PreH24 : (0 <= need)) (PreH25 : (need <= count)) (PreH26 : (0 <= ((pos + offset ) % ( m ) ))) (PreH27 : (((pos + offset ) % ( m ) ) < m)) (PreH28 : (need = ((((x - 1 ) % ( count ) ) + 1 ) - (CircularStairCount (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (m) (pos) (offset)) ))) (PreH29 : ((need = 0) -> ((1 <= offset) /\ (((@Znth Z) ((((pos + offset ) - 1 ) % ( m ) )) (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (0)) = 1)))) (PreH30 : (TreasureBuilding n m ss xs )),
  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
|--
  “ (0 <= (((pos + offset ) - 1 ) % ( m ) )) ”
.

Definition treasure_hunt_entail_wit_6_split_goal_spatial :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (oldkey: Z) (floor: Z) (base: Z) (pos: Z) (x: Z) (answer: Z) (j: Z) (count: Z) (offset: Z) (need: Z)  (PreH1 : (need <= 0)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= oldkey)) (PreH10 : (oldkey < 20123)) (PreH11 : (TreasureJourney ss xs m start floor pos oldkey )) (PreH12 : (1 <= x)) (PreH13 : (x <= 1000000)) (PreH14 : (x = ((@Znth Z) (pos) (((@Znth (@list Z)) (floor) (xs) ((@nil Z)))) (0)))) (PreH15 : (answer = ((oldkey + x ) % ( 20123 ) ))) (PreH16 : (0 <= answer)) (PreH17 : (answer < 20123)) (PreH18 : (j = m)) (PreH19 : (count = (sum (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))) (PreH20 : (1 <= count)) (PreH21 : (count <= m)) (PreH22 : (0 <= offset)) (PreH23 : (offset <= m)) (PreH24 : (0 <= need)) (PreH25 : (need <= count)) (PreH26 : (0 <= ((pos + offset ) % ( m ) ))) (PreH27 : (((pos + offset ) % ( m ) ) < m)) (PreH28 : (need = ((((x - 1 ) % ( count ) ) + 1 ) - (CircularStairCount (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (m) (pos) (offset)) ))) (PreH29 : ((need = 0) -> ((1 <= offset) /\ (((@Znth Z) ((((pos + offset ) - 1 ) % ( m ) )) (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (0)) = 1)))) (PreH30 : (TreasureBuilding n m ss xs )),
  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
|--
  (IntArray2.full stairs n m ss )
  **  (IntArray2.full signs n m xs )
.

Definition treasure_hunt_return_wit_1 :=
(
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (floor: Z) (pos: Z) (answer: Z)  (PreH1 : (floor >= n)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor <= n)) (PreH6 : (0 <= pos)) (PreH7 : (pos < m)) (PreH8 : (0 <= answer)) (PreH9 : (answer < 20123)) (PreH10 : (TreasureJourney ss xs m start floor pos answer )) (PreH11 : (TreasureBuilding n m ss xs )),
  (IntArray2.full stairs n m ss )
  **  (IntArray2.full signs n m xs )
|--
  EX (endpoint: Z) ,
  “ (TreasureJourney ss xs m start n endpoint answer ) ”
  &&  (IntArray2.full stairs n m ss )
  **  (IntArray2.full signs n m xs )
) \/
(
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (start: Z) (floor: Z) (pos: Z) (answer: Z)  (PreH1 : (floor >= n)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor <= n)) (PreH6 : (0 <= pos)) (PreH7 : (pos < m)) (PreH8 : (0 <= answer)) (PreH9 : (answer < 20123)) (PreH10 : (TreasureJourney ss xs m start floor pos answer )) (PreH11 : (TreasureBuilding n m ss xs )),
  TT && emp 
|--
  EX (endpoint: Z) ,
  “ (TreasureJourney ss xs m start n endpoint answer ) ”
  &&  emp
).

Definition treasure_hunt_partial_solve_wit_1 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (floor: Z) (base: Z) (pos: Z) (answer: Z) (j: Z) (count: Z)  (PreH1 : (j < m)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer < 20123)) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (0 <= count)) (PreH14 : (count <= j)) (PreH15 : (count = (sum (((@sublist Z) (0) (j) (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))))) (PreH16 : (TreasureJourney ss xs m start floor pos answer )) (PreH17 : (TreasureBuilding n m ss xs )),
  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
|--
  “ (j < m) ”
  &&  “ (0 <= start) ”
  &&  “ (start < m) ”
  &&  “ (0 <= floor) ”
  &&  “ (floor < n) ”
  &&  “ (base = (floor * m )) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos < m) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer < 20123) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= m) ”
  &&  “ (0 <= count) ”
  &&  “ (count <= j) ”
  &&  “ (count = (sum (((@sublist Z) (0) (j) (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))))))) ”
  &&  “ (TreasureJourney ss xs m start floor pos answer ) ”
  &&  “ (TreasureBuilding n m ss xs ) ”
  &&  (((stairs + ((base + j ) * sizeof(INT)))) # Int  |-> (Znth ((base + j ) - base ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) 0))
  **  (IntArray.missing_i stairs (base + j ) base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
.

Definition treasure_hunt_partial_solve_wit_2 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (floor: Z) (base: Z) (pos: Z) (answer: Z) (j: Z) (count: Z)  (PreH1 : (j >= m)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer < 20123)) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (0 <= count)) (PreH14 : (count <= j)) (PreH15 : (count = (sum (((@sublist Z) (0) (j) (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))))) (PreH16 : (TreasureJourney ss xs m start floor pos answer )) (PreH17 : (TreasureBuilding n m ss xs )),
  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
|--
  “ (j >= m) ”
  &&  “ (0 <= start) ”
  &&  “ (start < m) ”
  &&  “ (0 <= floor) ”
  &&  “ (floor < n) ”
  &&  “ (base = (floor * m )) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos < m) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer < 20123) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= m) ”
  &&  “ (0 <= count) ”
  &&  “ (count <= j) ”
  &&  “ (count = (sum (((@sublist Z) (0) (j) (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))))))) ”
  &&  “ (TreasureJourney ss xs m start floor pos answer ) ”
  &&  “ (TreasureBuilding n m ss xs ) ”
  &&  (((signs + ((base + pos ) * sizeof(INT)))) # Int  |-> (Znth ((base + pos ) - base ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) 0))
  **  (IntArray.missing_i signs (base + pos ) base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
.

Definition treasure_hunt_partial_solve_wit_3 :=
forall (ss: (@list (@list Z))) (xs: (@list (@list Z))) (n: Z) (m: Z) (stairs: Z) (signs: Z) (start: Z) (oldkey: Z) (floor: Z) (base: Z) (pos: Z) (x: Z) (answer: Z) (j: Z) (count: Z) (offset: Z) (need: Z)  (PreH1 : (need > 0)) (PreH2 : (0 <= start)) (PreH3 : (start < m)) (PreH4 : (0 <= floor)) (PreH5 : (floor < n)) (PreH6 : (base = (floor * m ))) (PreH7 : (0 <= pos)) (PreH8 : (pos < m)) (PreH9 : (0 <= oldkey)) (PreH10 : (oldkey < 20123)) (PreH11 : (TreasureJourney ss xs m start floor pos oldkey )) (PreH12 : (1 <= x)) (PreH13 : (x <= 1000000)) (PreH14 : (x = ((@Znth Z) (pos) (((@Znth (@list Z)) (floor) (xs) ((@nil Z)))) (0)))) (PreH15 : (answer = ((oldkey + x ) % ( 20123 ) ))) (PreH16 : (0 <= answer)) (PreH17 : (answer < 20123)) (PreH18 : (j = m)) (PreH19 : (count = (sum (((@Znth (@list Z)) (floor) (ss) ((@nil Z))))))) (PreH20 : (1 <= count)) (PreH21 : (count <= m)) (PreH22 : (0 <= offset)) (PreH23 : (offset <= m)) (PreH24 : (0 <= need)) (PreH25 : (need <= count)) (PreH26 : (0 <= ((pos + offset ) % ( m ) ))) (PreH27 : (((pos + offset ) % ( m ) ) < m)) (PreH28 : (need = ((((x - 1 ) % ( count ) ) + 1 ) - (CircularStairCount (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (m) (pos) (offset)) ))) (PreH29 : ((need = 0) -> ((1 <= offset) /\ (((@Znth Z) ((((pos + offset ) - 1 ) % ( m ) )) (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (0)) = 1)))) (PreH30 : (TreasureBuilding n m ss xs )),
  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray.seg stairs base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
|--
  “ (need > 0) ”
  &&  “ (0 <= start) ”
  &&  “ (start < m) ”
  &&  “ (0 <= floor) ”
  &&  “ (floor < n) ”
  &&  “ (base = (floor * m )) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos < m) ”
  &&  “ (0 <= oldkey) ”
  &&  “ (oldkey < 20123) ”
  &&  “ (TreasureJourney ss xs m start floor pos oldkey ) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= 1000000) ”
  &&  “ (x = ((@Znth Z) (pos) (((@Znth (@list Z)) (floor) (xs) ((@nil Z)))) (0))) ”
  &&  “ (answer = ((oldkey + x ) % ( 20123 ) )) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer < 20123) ”
  &&  “ (j = m) ”
  &&  “ (count = (sum (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))))) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= m) ”
  &&  “ (0 <= offset) ”
  &&  “ (offset <= m) ”
  &&  “ (0 <= need) ”
  &&  “ (need <= count) ”
  &&  “ (0 <= ((pos + offset ) % ( m ) )) ”
  &&  “ (((pos + offset ) % ( m ) ) < m) ”
  &&  “ (need = ((((x - 1 ) % ( count ) ) + 1 ) - (CircularStairCount (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (m) (pos) (offset)) )) ”
  &&  “ ((need = 0) -> ((1 <= offset) /\ (((@Znth Z) ((((pos + offset ) - 1 ) % ( m ) )) (((@Znth (@list Z)) (floor) (ss) ((@nil Z)))) (0)) = 1))) ”
  &&  “ (TreasureBuilding n m ss xs ) ”
  &&  (((stairs + ((base + ((pos + offset ) % ( m ) ) ) * sizeof(INT)))) # Int  |-> (Znth ((base + ((pos + offset ) % ( m ) ) ) - base ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) 0))
  **  (IntArray.missing_i stairs (base + ((pos + offset ) % ( m ) ) ) base (base + m ) ((@Znth (@list Z)) (floor) (ss) ((@nil Z))) )
  **  (IntArray2.missing_i stairs floor 0 n m ss )
  **  (IntArray2.missing_i signs floor 0 n m xs )
  **  (IntArray.seg signs base (base + m ) ((@Znth (@list Z)) (floor) (xs) ((@nil Z))) )
.

Module Type VC_Correct.

Include array2_Strategy_Correct.

Axiom proof_of_treasure_hunt_safety_wit_1 : treasure_hunt_safety_wit_1.
Axiom proof_of_treasure_hunt_safety_wit_2 : treasure_hunt_safety_wit_2.
Axiom proof_of_treasure_hunt_safety_wit_3 : treasure_hunt_safety_wit_3.
Axiom proof_of_treasure_hunt_safety_wit_4 : treasure_hunt_safety_wit_4.
Axiom proof_of_treasure_hunt_safety_wit_5 : treasure_hunt_safety_wit_5.
Axiom proof_of_treasure_hunt_safety_wit_6 : treasure_hunt_safety_wit_6.
Axiom proof_of_treasure_hunt_safety_wit_7 : treasure_hunt_safety_wit_7.
Axiom proof_of_treasure_hunt_safety_wit_8 : treasure_hunt_safety_wit_8.
Axiom proof_of_treasure_hunt_safety_wit_9 : treasure_hunt_safety_wit_9.
Axiom proof_of_treasure_hunt_safety_wit_10 : treasure_hunt_safety_wit_10.
Axiom proof_of_treasure_hunt_safety_wit_11 : treasure_hunt_safety_wit_11.
Axiom proof_of_treasure_hunt_safety_wit_12 : treasure_hunt_safety_wit_12.
Axiom proof_of_treasure_hunt_safety_wit_13 : treasure_hunt_safety_wit_13.
Axiom proof_of_treasure_hunt_safety_wit_14 : treasure_hunt_safety_wit_14.
Axiom proof_of_treasure_hunt_safety_wit_15 : treasure_hunt_safety_wit_15.
Axiom proof_of_treasure_hunt_safety_wit_16 : treasure_hunt_safety_wit_16.
Axiom proof_of_treasure_hunt_safety_wit_17 : treasure_hunt_safety_wit_17.
Axiom proof_of_treasure_hunt_safety_wit_18 : treasure_hunt_safety_wit_18.
Axiom proof_of_treasure_hunt_safety_wit_19 : treasure_hunt_safety_wit_19.
Axiom proof_of_treasure_hunt_safety_wit_20 : treasure_hunt_safety_wit_20.
Axiom proof_of_treasure_hunt_safety_wit_21 : treasure_hunt_safety_wit_21.
Axiom proof_of_treasure_hunt_safety_wit_22 : treasure_hunt_safety_wit_22.
Axiom proof_of_treasure_hunt_safety_wit_23 : treasure_hunt_safety_wit_23.
Axiom proof_of_treasure_hunt_safety_wit_24 : treasure_hunt_safety_wit_24.
Axiom proof_of_treasure_hunt_safety_wit_25 : treasure_hunt_safety_wit_25.
Axiom proof_of_treasure_hunt_safety_wit_26 : treasure_hunt_safety_wit_26.
Axiom proof_of_treasure_hunt_safety_wit_27 : treasure_hunt_safety_wit_27.
Axiom proof_of_treasure_hunt_safety_wit_28 : treasure_hunt_safety_wit_28.
Axiom proof_of_treasure_hunt_safety_wit_29 : treasure_hunt_safety_wit_29.
Axiom proof_of_treasure_hunt_safety_wit_30 : treasure_hunt_safety_wit_30.
Axiom proof_of_treasure_hunt_safety_wit_31 : treasure_hunt_safety_wit_31.
Axiom proof_of_treasure_hunt_safety_wit_32 : treasure_hunt_safety_wit_32.
Axiom proof_of_treasure_hunt_safety_wit_33 : treasure_hunt_safety_wit_33.
Axiom proof_of_treasure_hunt_safety_wit_34 : treasure_hunt_safety_wit_34.
Axiom proof_of_treasure_hunt_safety_wit_35 : treasure_hunt_safety_wit_35.
Axiom proof_of_treasure_hunt_safety_wit_36 : treasure_hunt_safety_wit_36.
Axiom proof_of_treasure_hunt_entail_wit_1 : treasure_hunt_entail_wit_1.
Axiom proof_of_treasure_hunt_entail_wit_2 : treasure_hunt_entail_wit_2.
Axiom proof_of_treasure_hunt_entail_wit_3 : treasure_hunt_entail_wit_3.
Axiom proof_of_treasure_hunt_entail_wit_4 : treasure_hunt_entail_wit_4.
Axiom proof_of_treasure_hunt_entail_wit_5_1 : treasure_hunt_entail_wit_5_1.
Axiom proof_of_treasure_hunt_entail_wit_5_2 : treasure_hunt_entail_wit_5_2.
Axiom proof_of_treasure_hunt_entail_wit_6 : treasure_hunt_entail_wit_6.
Axiom proof_of_treasure_hunt_return_wit_1 : treasure_hunt_return_wit_1.
Axiom proof_of_treasure_hunt_partial_solve_wit_1 : treasure_hunt_partial_solve_wit_1.
Axiom proof_of_treasure_hunt_partial_solve_wit_2 : treasure_hunt_partial_solve_wit_2.
Axiom proof_of_treasure_hunt_partial_solve_wit_3 : treasure_hunt_partial_solve_wit_3.

End VC_Correct.
