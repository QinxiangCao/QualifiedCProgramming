From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2006.P1063 Require Import P1063_c_program.
From SimpleC.Verification Require Import array2_strategy_goal.
From SimpleC.Verification Require Import array2_strategy_proof.
From SimpleC.EE.LLM_bench.NOIP.y2006.P1063 Require Import P1063_c_program_spec.
Import P1063_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2006.P1063.P1063_lib.
Local Open Scope sac_scope.

(*----- Function max_necklace_energy -----*)

Definition max_necklace_energy_safety_wit_1 :=
forall (labels: (@list Z)) (initial: (@list (@list Z))) (n: Z) (heads: Z) (energy: Z)  (PreH1 : (4 <= n)) (PreH2 : (n <= 100)) (PreH3 : ((@Forall Z) (Z.le (1)) labels )) (PreH4 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH5 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))),
  ((( &( "start" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heads" ) )) # Ptr  |-> heads)
  **  ((( &( "energy" ) )) # Ptr  |-> energy)
  **  (IntArray.full heads n labels )
  **  (IntArray2.full energy 200 200 initial )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition max_necklace_energy_safety_wit_2 :=
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (start: Z)  (PreH1 : (4 <= n)) (PreH2 : (n <= 100)) (PreH3 : (0 <= start)) (PreH4 : (start <= (2 * n ))) (PreH5 : ((@Forall Z) (Z.le (1)) labels )) (PreH6 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH7 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH8 : (NecklaceSolved labels n table 1 start )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heads" ) )) # Ptr  |-> heads)
  **  ((( &( "energy" ) )) # Ptr  |-> energy)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  (IntArray.full heads n labels )
  **  (IntArray2.full energy 200 200 table )
|--
  “ ((2 * n ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * n )) ”
.

Definition max_necklace_energy_safety_wit_3 :=
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (start: Z)  (PreH1 : (4 <= n)) (PreH2 : (n <= 100)) (PreH3 : (0 <= start)) (PreH4 : (start <= (2 * n ))) (PreH5 : ((@Forall Z) (Z.le (1)) labels )) (PreH6 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH7 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH8 : (NecklaceSolved labels n table 1 start )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heads" ) )) # Ptr  |-> heads)
  **  ((( &( "energy" ) )) # Ptr  |-> energy)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  (IntArray.full heads n labels )
  **  (IntArray2.full energy 200 200 table )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition max_necklace_energy_safety_wit_4 :=
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (start: Z)  (PreH1 : (start < (2 * n ))) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= start)) (PreH5 : (start <= (2 * n ))) (PreH6 : ((@Forall Z) (Z.le (1)) labels )) (PreH7 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH8 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH9 : (NecklaceSolved labels n table 1 start )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heads" ) )) # Ptr  |-> heads)
  **  ((( &( "energy" ) )) # Ptr  |-> energy)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  (IntArray.full heads n labels )
  **  (IntArray2.full energy 200 200 table )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition max_necklace_energy_safety_wit_5 :=
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (start: Z)  `(Inhabited (@list Z)) (PreH1 : (start < (2 * n ))) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= start)) (PreH5 : (start <= (2 * n ))) (PreH6 : ((@Forall Z) (Z.le (1)) labels )) (PreH7 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH8 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH9 : (NecklaceSolved labels n table 1 start )),
  (IntArray2.full energy 200 200 ((@replace_Znth (@list Z)) (start) (((@replace_Znth Z) (start) (0) ((Znth start table inhabitant)))) (table)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heads" ) )) # Ptr  |-> heads)
  **  ((( &( "energy" ) )) # Ptr  |-> energy)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  (IntArray.full heads n labels )
|--
  “ ((start + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (start + 1 )) ”
.

Definition max_necklace_energy_safety_wit_6 :=
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (start: Z)  `(Inhabited (@list Z)) (PreH1 : (start < (2 * n ))) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= start)) (PreH5 : (start <= (2 * n ))) (PreH6 : ((@Forall Z) (Z.le (1)) labels )) (PreH7 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH8 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH9 : (NecklaceSolved labels n table 1 start )),
  (IntArray2.full energy 200 200 ((@replace_Znth (@list Z)) (start) (((@replace_Znth Z) (start) (0) ((Znth start table inhabitant)))) (table)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heads" ) )) # Ptr  |-> heads)
  **  ((( &( "energy" ) )) # Ptr  |-> energy)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  (IntArray.full heads n labels )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition max_necklace_energy_safety_wit_7 :=
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (start: Z)  (PreH1 : (start >= (2 * n ))) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= start)) (PreH5 : (start <= (2 * n ))) (PreH6 : ((@Forall Z) (Z.le (1)) labels )) (PreH7 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH8 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH9 : (NecklaceSolved labels n table 1 start )),
  ((( &( "answer" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heads" ) )) # Ptr  |-> heads)
  **  ((( &( "energy" ) )) # Ptr  |-> energy)
  **  (IntArray.full heads n labels )
  **  (IntArray2.full energy 200 200 table )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition max_necklace_energy_safety_wit_8 :=
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (start: Z)  (PreH1 : (start >= (2 * n ))) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= start)) (PreH5 : (start <= (2 * n ))) (PreH6 : ((@Forall Z) (Z.le (1)) labels )) (PreH7 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH8 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH9 : (NecklaceSolved labels n table 1 start )),
  ((( &( "length" ) )) # Int  |->_)
  **  ((( &( "answer" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heads" ) )) # Ptr  |-> heads)
  **  ((( &( "energy" ) )) # Ptr  |-> energy)
  **  (IntArray.full heads n labels )
  **  (IntArray2.full energy 200 200 table )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition max_necklace_energy_safety_wit_9 :=
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (length: Z) (answer: Z)  (PreH1 : (length <= n)) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (2 <= length)) (PreH5 : (length <= (n + 1 ))) (PreH6 : ((@Forall Z) (Z.le (1)) labels )) (PreH7 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH8 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH9 : (NecklaceSolved labels n table length 0 )) (PreH10 : ((length <= n) -> (answer = 0))) (PreH11 : ((length = (n + 1 )) -> (NecklaceAnswer labels n answer ))),
  ((( &( "start" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heads" ) )) # Ptr  |-> heads)
  **  ((( &( "energy" ) )) # Ptr  |-> energy)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full heads n labels )
  **  (IntArray2.full energy 200 200 table )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition max_necklace_energy_safety_wit_10 :=
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (answer: Z)  (PreH1 : (4 <= n)) (PreH2 : (n <= 100)) (PreH3 : (2 <= length)) (PreH4 : (length <= n)) (PreH5 : (0 <= start)) (PreH6 : ((start + length ) <= ((2 * n ) + 1 ))) (PreH7 : ((@Forall Z) (Z.le (1)) labels )) (PreH8 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH9 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH10 : (NecklaceSolved labels n table length start )) (PreH11 : ((length < n) -> (answer = 0))) (PreH12 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heads" ) )) # Ptr  |-> heads)
  **  ((( &( "energy" ) )) # Ptr  |-> energy)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full heads n labels )
  **  (IntArray2.full energy 200 200 table )
|--
  “ ((2 * n ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * n )) ”
.

Definition max_necklace_energy_safety_wit_11 :=
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (answer: Z)  (PreH1 : (4 <= n)) (PreH2 : (n <= 100)) (PreH3 : (2 <= length)) (PreH4 : (length <= n)) (PreH5 : (0 <= start)) (PreH6 : ((start + length ) <= ((2 * n ) + 1 ))) (PreH7 : ((@Forall Z) (Z.le (1)) labels )) (PreH8 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH9 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH10 : (NecklaceSolved labels n table length start )) (PreH11 : ((length < n) -> (answer = 0))) (PreH12 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heads" ) )) # Ptr  |-> heads)
  **  ((( &( "energy" ) )) # Ptr  |-> energy)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full heads n labels )
  **  (IntArray2.full energy 200 200 table )
|--
  “ ((start + length ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (start + length )) ”
.

Definition max_necklace_energy_safety_wit_12 :=
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (answer: Z)  (PreH1 : (4 <= n)) (PreH2 : (n <= 100)) (PreH3 : (2 <= length)) (PreH4 : (length <= n)) (PreH5 : (0 <= start)) (PreH6 : ((start + length ) <= ((2 * n ) + 1 ))) (PreH7 : ((@Forall Z) (Z.le (1)) labels )) (PreH8 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH9 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH10 : (NecklaceSolved labels n table length start )) (PreH11 : ((length < n) -> (answer = 0))) (PreH12 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heads" ) )) # Ptr  |-> heads)
  **  ((( &( "energy" ) )) # Ptr  |-> energy)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full heads n labels )
  **  (IntArray2.full energy 200 200 table )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition max_necklace_energy_safety_wit_13 :=
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (answer: Z)  (PreH1 : ((start + length ) <= (2 * n ))) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (2 <= length)) (PreH5 : (length <= n)) (PreH6 : (0 <= start)) (PreH7 : ((start + length ) <= ((2 * n ) + 1 ))) (PreH8 : ((@Forall Z) (Z.le (1)) labels )) (PreH9 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH10 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH11 : (NecklaceSolved labels n table length start )) (PreH12 : ((length < n) -> (answer = 0))) (PreH13 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  ((( &( "end" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heads" ) )) # Ptr  |-> heads)
  **  ((( &( "energy" ) )) # Ptr  |-> energy)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full heads n labels )
  **  (IntArray2.full energy 200 200 table )
|--
  “ (((start + length ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((start + length ) - 1 )) ”
.

Definition max_necklace_energy_safety_wit_14 :=
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (answer: Z)  (PreH1 : ((start + length ) <= (2 * n ))) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (2 <= length)) (PreH5 : (length <= n)) (PreH6 : (0 <= start)) (PreH7 : ((start + length ) <= ((2 * n ) + 1 ))) (PreH8 : ((@Forall Z) (Z.le (1)) labels )) (PreH9 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH10 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH11 : (NecklaceSolved labels n table length start )) (PreH12 : ((length < n) -> (answer = 0))) (PreH13 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  ((( &( "end" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heads" ) )) # Ptr  |-> heads)
  **  ((( &( "energy" ) )) # Ptr  |-> energy)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full heads n labels )
  **  (IntArray2.full energy 200 200 table )
|--
  “ ((start + length ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (start + length )) ”
.

Definition max_necklace_energy_safety_wit_15 :=
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (answer: Z)  (PreH1 : ((start + length ) <= (2 * n ))) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (2 <= length)) (PreH5 : (length <= n)) (PreH6 : (0 <= start)) (PreH7 : ((start + length ) <= ((2 * n ) + 1 ))) (PreH8 : ((@Forall Z) (Z.le (1)) labels )) (PreH9 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH10 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH11 : (NecklaceSolved labels n table length start )) (PreH12 : ((length < n) -> (answer = 0))) (PreH13 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  ((( &( "end" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heads" ) )) # Ptr  |-> heads)
  **  ((( &( "energy" ) )) # Ptr  |-> energy)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full heads n labels )
  **  (IntArray2.full energy 200 200 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition max_necklace_energy_safety_wit_16 :=
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (answer: Z)  (PreH1 : ((start + length ) <= (2 * n ))) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (2 <= length)) (PreH5 : (length <= n)) (PreH6 : (0 <= start)) (PreH7 : ((start + length ) <= ((2 * n ) + 1 ))) (PreH8 : ((@Forall Z) (Z.le (1)) labels )) (PreH9 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH10 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH11 : (NecklaceSolved labels n table length start )) (PreH12 : ((length < n) -> (answer = 0))) (PreH13 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "end" ) )) # Int  |-> ((start + length ) - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heads" ) )) # Ptr  |-> heads)
  **  ((( &( "energy" ) )) # Ptr  |-> energy)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full heads n labels )
  **  (IntArray2.full energy 200 200 table )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition max_necklace_energy_safety_wit_17 :=
(
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (end_: Z) (split: Z) (best: Z) (answer: Z)  (PreH1 : (split < end_)) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (2 <= length)) (PreH5 : (length <= n)) (PreH6 : (0 <= start)) (PreH7 : (end_ = ((start + length ) - 1 ))) (PreH8 : (end_ < (2 * n ))) (PreH9 : (start <= split)) (PreH10 : (split <= end_)) (PreH11 : (0 <= (start % ( n ) ))) (PreH12 : ((start % ( n ) ) < n)) (PreH13 : (0 <= ((split + 1 ) % ( n ) ))) (PreH14 : (((split + 1 ) % ( n ) ) < n)) (PreH15 : (0 <= ((end_ + 1 ) % ( n ) ))) (PreH16 : (((end_ + 1 ) % ( n ) ) < n)) (PreH17 : ((@Forall Z) (Z.le (1)) labels )) (PreH18 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH19 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH20 : (NecklaceSolved labels n table length start )) (PreH21 : (NecklaceSplitPrefix labels n start end_ split best )) (PreH22 : ((length < n) -> (answer = 0))) (PreH23 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  (IntArray.full heads n labels )
  **  ((( &( "gain" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heads" ) )) # Ptr  |-> heads)
  **  ((( &( "energy" ) )) # Ptr  |-> energy)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray2.full energy 200 200 table )
|--
  “ ((((Znth (start % ( n ) ) labels 0) * (Znth ((split + 1 ) % ( n ) ) labels 0) ) * (Znth ((end_ + 1 ) % ( n ) ) labels 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((Znth (start % ( n ) ) labels 0) * (Znth ((split + 1 ) % ( n ) ) labels 0) ) * (Znth ((end_ + 1 ) % ( n ) ) labels 0) )) ”
) \/
(
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (end_: Z) (split: Z) (best: Z) (answer: Z)  (PreH1 : (split < end_)) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (2 <= length)) (PreH5 : (length <= n)) (PreH6 : (0 <= start)) (PreH7 : (end_ = ((start + length ) - 1 ))) (PreH8 : (end_ < (2 * n ))) (PreH9 : (start <= split)) (PreH10 : (split <= end_)) (PreH11 : (0 <= (start % ( n ) ))) (PreH12 : ((start % ( n ) ) < n)) (PreH13 : (0 <= ((split + 1 ) % ( n ) ))) (PreH14 : (((split + 1 ) % ( n ) ) < n)) (PreH15 : (0 <= ((end_ + 1 ) % ( n ) ))) (PreH16 : (((end_ + 1 ) % ( n ) ) < n)) (PreH17 : ((@Forall Z) (Z.le (1)) labels )) (PreH18 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH19 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH20 : (NecklaceSolved labels n table length start )) (PreH21 : (NecklaceSplitPrefix labels n start end_ split best )) (PreH22 : ((length < n) -> (answer = 0))) (PreH23 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  (IntArray.full heads n labels )
  **  ((( &( "gain" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heads" ) )) # Ptr  |-> heads)
  **  ((( &( "energy" ) )) # Ptr  |-> energy)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray2.full energy 200 200 table )
|--
  “ ((((Znth (start % ( n ) ) labels 0) * (Znth ((split + 1 ) % ( n ) ) labels 0) ) * (Znth ((end_ + 1 ) % ( n ) ) labels 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((Znth (start % ( n ) ) labels 0) * (Znth ((split + 1 ) % ( n ) ) labels 0) ) * (Znth ((end_ + 1 ) % ( n ) ) labels 0) )) ”
).

Definition max_necklace_energy_safety_wit_17_split_goal_1 :=
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (end_: Z) (split: Z) (best: Z) (answer: Z)  (PreH1 : (split < end_)) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (2 <= length)) (PreH5 : (length <= n)) (PreH6 : (0 <= start)) (PreH7 : (end_ = ((start + length ) - 1 ))) (PreH8 : (end_ < (2 * n ))) (PreH9 : (start <= split)) (PreH10 : (split <= end_)) (PreH11 : (0 <= (start % ( n ) ))) (PreH12 : ((start % ( n ) ) < n)) (PreH13 : (0 <= ((split + 1 ) % ( n ) ))) (PreH14 : (((split + 1 ) % ( n ) ) < n)) (PreH15 : (0 <= ((end_ + 1 ) % ( n ) ))) (PreH16 : (((end_ + 1 ) % ( n ) ) < n)) (PreH17 : ((@Forall Z) (Z.le (1)) labels )) (PreH18 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH19 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH20 : (NecklaceSolved labels n table length start )) (PreH21 : (NecklaceSplitPrefix labels n start end_ split best )) (PreH22 : ((length < n) -> (answer = 0))) (PreH23 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  (IntArray.full heads n labels )
  **  ((( &( "gain" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heads" ) )) # Ptr  |-> heads)
  **  ((( &( "energy" ) )) # Ptr  |-> energy)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray2.full energy 200 200 table )
|--
  “ ((((Znth (start % ( n ) ) labels 0) * (Znth ((split + 1 ) % ( n ) ) labels 0) ) * (Znth ((end_ + 1 ) % ( n ) ) labels 0) ) <= INT_MAX) ”
.

Definition max_necklace_energy_safety_wit_17_split_goal_2 :=
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (end_: Z) (split: Z) (best: Z) (answer: Z)  (PreH1 : (split < end_)) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (2 <= length)) (PreH5 : (length <= n)) (PreH6 : (0 <= start)) (PreH7 : (end_ = ((start + length ) - 1 ))) (PreH8 : (end_ < (2 * n ))) (PreH9 : (start <= split)) (PreH10 : (split <= end_)) (PreH11 : (0 <= (start % ( n ) ))) (PreH12 : ((start % ( n ) ) < n)) (PreH13 : (0 <= ((split + 1 ) % ( n ) ))) (PreH14 : (((split + 1 ) % ( n ) ) < n)) (PreH15 : (0 <= ((end_ + 1 ) % ( n ) ))) (PreH16 : (((end_ + 1 ) % ( n ) ) < n)) (PreH17 : ((@Forall Z) (Z.le (1)) labels )) (PreH18 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH19 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH20 : (NecklaceSolved labels n table length start )) (PreH21 : (NecklaceSplitPrefix labels n start end_ split best )) (PreH22 : ((length < n) -> (answer = 0))) (PreH23 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  (IntArray.full heads n labels )
  **  ((( &( "gain" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heads" ) )) # Ptr  |-> heads)
  **  ((( &( "energy" ) )) # Ptr  |-> energy)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray2.full energy 200 200 table )
|--
  “ ((INT_MIN) <= (((Znth (start % ( n ) ) labels 0) * (Znth ((split + 1 ) % ( n ) ) labels 0) ) * (Znth ((end_ + 1 ) % ( n ) ) labels 0) )) ”
.

Definition max_necklace_energy_safety_wit_18 :=
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (end_: Z) (split: Z) (best: Z) (answer: Z)  (PreH1 : (split < end_)) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (2 <= length)) (PreH5 : (length <= n)) (PreH6 : (0 <= start)) (PreH7 : (end_ = ((start + length ) - 1 ))) (PreH8 : (end_ < (2 * n ))) (PreH9 : (start <= split)) (PreH10 : (split <= end_)) (PreH11 : (0 <= (start % ( n ) ))) (PreH12 : ((start % ( n ) ) < n)) (PreH13 : (0 <= ((split + 1 ) % ( n ) ))) (PreH14 : (((split + 1 ) % ( n ) ) < n)) (PreH15 : (0 <= ((end_ + 1 ) % ( n ) ))) (PreH16 : (((end_ + 1 ) % ( n ) ) < n)) (PreH17 : ((@Forall Z) (Z.le (1)) labels )) (PreH18 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH19 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH20 : (NecklaceSolved labels n table length start )) (PreH21 : (NecklaceSplitPrefix labels n start end_ split best )) (PreH22 : ((length < n) -> (answer = 0))) (PreH23 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  (IntArray.full heads n labels )
  **  ((( &( "gain" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heads" ) )) # Ptr  |-> heads)
  **  ((( &( "energy" ) )) # Ptr  |-> energy)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray2.full energy 200 200 table )
|--
  “ (((end_ + 1 ) <> (INT_MIN)) \/ (n <> (-1))) ”
  &&  “ (n <> 0) ”
.

Definition max_necklace_energy_safety_wit_19 :=
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (end_: Z) (split: Z) (best: Z) (answer: Z)  (PreH1 : (split < end_)) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (2 <= length)) (PreH5 : (length <= n)) (PreH6 : (0 <= start)) (PreH7 : (end_ = ((start + length ) - 1 ))) (PreH8 : (end_ < (2 * n ))) (PreH9 : (start <= split)) (PreH10 : (split <= end_)) (PreH11 : (0 <= (start % ( n ) ))) (PreH12 : ((start % ( n ) ) < n)) (PreH13 : (0 <= ((split + 1 ) % ( n ) ))) (PreH14 : (((split + 1 ) % ( n ) ) < n)) (PreH15 : (0 <= ((end_ + 1 ) % ( n ) ))) (PreH16 : (((end_ + 1 ) % ( n ) ) < n)) (PreH17 : ((@Forall Z) (Z.le (1)) labels )) (PreH18 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH19 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH20 : (NecklaceSolved labels n table length start )) (PreH21 : (NecklaceSplitPrefix labels n start end_ split best )) (PreH22 : ((length < n) -> (answer = 0))) (PreH23 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  (IntArray.full heads n labels )
  **  ((( &( "gain" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heads" ) )) # Ptr  |-> heads)
  **  ((( &( "energy" ) )) # Ptr  |-> energy)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray2.full energy 200 200 table )
|--
  “ ((end_ + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (end_ + 1 )) ”
.

Definition max_necklace_energy_safety_wit_20 :=
(
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (end_: Z) (split: Z) (best: Z) (answer: Z)  (PreH1 : (split < end_)) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (2 <= length)) (PreH5 : (length <= n)) (PreH6 : (0 <= start)) (PreH7 : (end_ = ((start + length ) - 1 ))) (PreH8 : (end_ < (2 * n ))) (PreH9 : (start <= split)) (PreH10 : (split <= end_)) (PreH11 : (0 <= (start % ( n ) ))) (PreH12 : ((start % ( n ) ) < n)) (PreH13 : (0 <= ((split + 1 ) % ( n ) ))) (PreH14 : (((split + 1 ) % ( n ) ) < n)) (PreH15 : (0 <= ((end_ + 1 ) % ( n ) ))) (PreH16 : (((end_ + 1 ) % ( n ) ) < n)) (PreH17 : ((@Forall Z) (Z.le (1)) labels )) (PreH18 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH19 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH20 : (NecklaceSolved labels n table length start )) (PreH21 : (NecklaceSplitPrefix labels n start end_ split best )) (PreH22 : ((length < n) -> (answer = 0))) (PreH23 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  (IntArray.full heads n labels )
  **  ((( &( "gain" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heads" ) )) # Ptr  |-> heads)
  **  ((( &( "energy" ) )) # Ptr  |-> energy)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray2.full energy 200 200 table )
|--
  “ (((Znth (start % ( n ) ) labels 0) * (Znth ((split + 1 ) % ( n ) ) labels 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (start % ( n ) ) labels 0) * (Znth ((split + 1 ) % ( n ) ) labels 0) )) ”
) \/
(
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (end_: Z) (split: Z) (best: Z) (answer: Z)  (PreH1 : (split < end_)) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (2 <= length)) (PreH5 : (length <= n)) (PreH6 : (0 <= start)) (PreH7 : (end_ = ((start + length ) - 1 ))) (PreH8 : (end_ < (2 * n ))) (PreH9 : (start <= split)) (PreH10 : (split <= end_)) (PreH11 : (0 <= (start % ( n ) ))) (PreH12 : ((start % ( n ) ) < n)) (PreH13 : (0 <= ((split + 1 ) % ( n ) ))) (PreH14 : (((split + 1 ) % ( n ) ) < n)) (PreH15 : (0 <= ((end_ + 1 ) % ( n ) ))) (PreH16 : (((end_ + 1 ) % ( n ) ) < n)) (PreH17 : ((@Forall Z) (Z.le (1)) labels )) (PreH18 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH19 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH20 : (NecklaceSolved labels n table length start )) (PreH21 : (NecklaceSplitPrefix labels n start end_ split best )) (PreH22 : ((length < n) -> (answer = 0))) (PreH23 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  (IntArray.full heads n labels )
  **  ((( &( "gain" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heads" ) )) # Ptr  |-> heads)
  **  ((( &( "energy" ) )) # Ptr  |-> energy)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray2.full energy 200 200 table )
|--
  “ (((Znth (start % ( n ) ) labels 0) * (Znth ((split + 1 ) % ( n ) ) labels 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (start % ( n ) ) labels 0) * (Znth ((split + 1 ) % ( n ) ) labels 0) )) ”
).

Definition max_necklace_energy_safety_wit_20_split_goal_1 :=
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (end_: Z) (split: Z) (best: Z) (answer: Z)  (PreH1 : (split < end_)) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (2 <= length)) (PreH5 : (length <= n)) (PreH6 : (0 <= start)) (PreH7 : (end_ = ((start + length ) - 1 ))) (PreH8 : (end_ < (2 * n ))) (PreH9 : (start <= split)) (PreH10 : (split <= end_)) (PreH11 : (0 <= (start % ( n ) ))) (PreH12 : ((start % ( n ) ) < n)) (PreH13 : (0 <= ((split + 1 ) % ( n ) ))) (PreH14 : (((split + 1 ) % ( n ) ) < n)) (PreH15 : (0 <= ((end_ + 1 ) % ( n ) ))) (PreH16 : (((end_ + 1 ) % ( n ) ) < n)) (PreH17 : ((@Forall Z) (Z.le (1)) labels )) (PreH18 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH19 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH20 : (NecklaceSolved labels n table length start )) (PreH21 : (NecklaceSplitPrefix labels n start end_ split best )) (PreH22 : ((length < n) -> (answer = 0))) (PreH23 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  (IntArray.full heads n labels )
  **  ((( &( "gain" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heads" ) )) # Ptr  |-> heads)
  **  ((( &( "energy" ) )) # Ptr  |-> energy)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray2.full energy 200 200 table )
|--
  “ (((Znth (start % ( n ) ) labels 0) * (Znth ((split + 1 ) % ( n ) ) labels 0) ) <= INT_MAX) ”
.

Definition max_necklace_energy_safety_wit_20_split_goal_2 :=
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (end_: Z) (split: Z) (best: Z) (answer: Z)  (PreH1 : (split < end_)) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (2 <= length)) (PreH5 : (length <= n)) (PreH6 : (0 <= start)) (PreH7 : (end_ = ((start + length ) - 1 ))) (PreH8 : (end_ < (2 * n ))) (PreH9 : (start <= split)) (PreH10 : (split <= end_)) (PreH11 : (0 <= (start % ( n ) ))) (PreH12 : ((start % ( n ) ) < n)) (PreH13 : (0 <= ((split + 1 ) % ( n ) ))) (PreH14 : (((split + 1 ) % ( n ) ) < n)) (PreH15 : (0 <= ((end_ + 1 ) % ( n ) ))) (PreH16 : (((end_ + 1 ) % ( n ) ) < n)) (PreH17 : ((@Forall Z) (Z.le (1)) labels )) (PreH18 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH19 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH20 : (NecklaceSolved labels n table length start )) (PreH21 : (NecklaceSplitPrefix labels n start end_ split best )) (PreH22 : ((length < n) -> (answer = 0))) (PreH23 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  (IntArray.full heads n labels )
  **  ((( &( "gain" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heads" ) )) # Ptr  |-> heads)
  **  ((( &( "energy" ) )) # Ptr  |-> energy)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray2.full energy 200 200 table )
|--
  “ ((INT_MIN) <= ((Znth (start % ( n ) ) labels 0) * (Znth ((split + 1 ) % ( n ) ) labels 0) )) ”
.

Definition max_necklace_energy_safety_wit_21 :=
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (end_: Z) (split: Z) (best: Z) (answer: Z)  (PreH1 : (split < end_)) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (2 <= length)) (PreH5 : (length <= n)) (PreH6 : (0 <= start)) (PreH7 : (end_ = ((start + length ) - 1 ))) (PreH8 : (end_ < (2 * n ))) (PreH9 : (start <= split)) (PreH10 : (split <= end_)) (PreH11 : (0 <= (start % ( n ) ))) (PreH12 : ((start % ( n ) ) < n)) (PreH13 : (0 <= ((split + 1 ) % ( n ) ))) (PreH14 : (((split + 1 ) % ( n ) ) < n)) (PreH15 : (0 <= ((end_ + 1 ) % ( n ) ))) (PreH16 : (((end_ + 1 ) % ( n ) ) < n)) (PreH17 : ((@Forall Z) (Z.le (1)) labels )) (PreH18 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH19 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH20 : (NecklaceSolved labels n table length start )) (PreH21 : (NecklaceSplitPrefix labels n start end_ split best )) (PreH22 : ((length < n) -> (answer = 0))) (PreH23 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  (IntArray.full heads n labels )
  **  ((( &( "gain" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heads" ) )) # Ptr  |-> heads)
  **  ((( &( "energy" ) )) # Ptr  |-> energy)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray2.full energy 200 200 table )
|--
  “ (((split + 1 ) <> (INT_MIN)) \/ (n <> (-1))) ”
  &&  “ (n <> 0) ”
.

Definition max_necklace_energy_safety_wit_22 :=
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (end_: Z) (split: Z) (best: Z) (answer: Z)  (PreH1 : (split < end_)) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (2 <= length)) (PreH5 : (length <= n)) (PreH6 : (0 <= start)) (PreH7 : (end_ = ((start + length ) - 1 ))) (PreH8 : (end_ < (2 * n ))) (PreH9 : (start <= split)) (PreH10 : (split <= end_)) (PreH11 : (0 <= (start % ( n ) ))) (PreH12 : ((start % ( n ) ) < n)) (PreH13 : (0 <= ((split + 1 ) % ( n ) ))) (PreH14 : (((split + 1 ) % ( n ) ) < n)) (PreH15 : (0 <= ((end_ + 1 ) % ( n ) ))) (PreH16 : (((end_ + 1 ) % ( n ) ) < n)) (PreH17 : ((@Forall Z) (Z.le (1)) labels )) (PreH18 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH19 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH20 : (NecklaceSolved labels n table length start )) (PreH21 : (NecklaceSplitPrefix labels n start end_ split best )) (PreH22 : ((length < n) -> (answer = 0))) (PreH23 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  (IntArray.full heads n labels )
  **  ((( &( "gain" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heads" ) )) # Ptr  |-> heads)
  **  ((( &( "energy" ) )) # Ptr  |-> energy)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray2.full energy 200 200 table )
|--
  “ ((split + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (split + 1 )) ”
.

Definition max_necklace_energy_safety_wit_23 :=
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (end_: Z) (split: Z) (best: Z) (answer: Z)  (PreH1 : (split < end_)) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (2 <= length)) (PreH5 : (length <= n)) (PreH6 : (0 <= start)) (PreH7 : (end_ = ((start + length ) - 1 ))) (PreH8 : (end_ < (2 * n ))) (PreH9 : (start <= split)) (PreH10 : (split <= end_)) (PreH11 : (0 <= (start % ( n ) ))) (PreH12 : ((start % ( n ) ) < n)) (PreH13 : (0 <= ((split + 1 ) % ( n ) ))) (PreH14 : (((split + 1 ) % ( n ) ) < n)) (PreH15 : (0 <= ((end_ + 1 ) % ( n ) ))) (PreH16 : (((end_ + 1 ) % ( n ) ) < n)) (PreH17 : ((@Forall Z) (Z.le (1)) labels )) (PreH18 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH19 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH20 : (NecklaceSolved labels n table length start )) (PreH21 : (NecklaceSplitPrefix labels n start end_ split best )) (PreH22 : ((length < n) -> (answer = 0))) (PreH23 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  ((( &( "gain" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heads" ) )) # Ptr  |-> heads)
  **  ((( &( "energy" ) )) # Ptr  |-> energy)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full heads n labels )
  **  (IntArray2.full energy 200 200 table )
|--
  “ ((start <> (INT_MIN)) \/ (n <> (-1))) ”
  &&  “ (n <> 0) ”
.

Definition max_necklace_energy_safety_wit_24 :=
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (end_: Z) (split: Z) (best: Z) (answer: Z)  (PreH1 : (split < end_)) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (2 <= length)) (PreH5 : (length <= n)) (PreH6 : (0 <= start)) (PreH7 : (end_ = ((start + length ) - 1 ))) (PreH8 : (end_ < (2 * n ))) (PreH9 : (start <= split)) (PreH10 : (split <= end_)) (PreH11 : (0 <= (start % ( n ) ))) (PreH12 : ((start % ( n ) ) < n)) (PreH13 : (0 <= ((split + 1 ) % ( n ) ))) (PreH14 : (((split + 1 ) % ( n ) ) < n)) (PreH15 : (0 <= ((end_ + 1 ) % ( n ) ))) (PreH16 : (((end_ + 1 ) % ( n ) ) < n)) (PreH17 : ((@Forall Z) (Z.le (1)) labels )) (PreH18 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH19 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH20 : (NecklaceSolved labels n table length start )) (PreH21 : (NecklaceSplitPrefix labels n start end_ split best )) (PreH22 : ((length < n) -> (answer = 0))) (PreH23 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  (IntArray.full heads n labels )
  **  ((( &( "gain" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heads" ) )) # Ptr  |-> heads)
  **  ((( &( "energy" ) )) # Ptr  |-> energy)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray2.full energy 200 200 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition max_necklace_energy_safety_wit_25 :=
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (end_: Z) (split: Z) (best: Z) (answer: Z)  (PreH1 : (split < end_)) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (2 <= length)) (PreH5 : (length <= n)) (PreH6 : (0 <= start)) (PreH7 : (end_ = ((start + length ) - 1 ))) (PreH8 : (end_ < (2 * n ))) (PreH9 : (start <= split)) (PreH10 : (split <= end_)) (PreH11 : (0 <= (start % ( n ) ))) (PreH12 : ((start % ( n ) ) < n)) (PreH13 : (0 <= ((split + 1 ) % ( n ) ))) (PreH14 : (((split + 1 ) % ( n ) ) < n)) (PreH15 : (0 <= ((end_ + 1 ) % ( n ) ))) (PreH16 : (((end_ + 1 ) % ( n ) ) < n)) (PreH17 : ((@Forall Z) (Z.le (1)) labels )) (PreH18 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH19 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH20 : (NecklaceSolved labels n table length start )) (PreH21 : (NecklaceSplitPrefix labels n start end_ split best )) (PreH22 : ((length < n) -> (answer = 0))) (PreH23 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  (IntArray.full heads n labels )
  **  ((( &( "gain" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heads" ) )) # Ptr  |-> heads)
  **  ((( &( "energy" ) )) # Ptr  |-> energy)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray2.full energy 200 200 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition max_necklace_energy_safety_wit_26 :=
(
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (end_: Z) (split: Z) (best: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (split < end_)) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (2 <= length)) (PreH5 : (length <= n)) (PreH6 : (0 <= start)) (PreH7 : (end_ = ((start + length ) - 1 ))) (PreH8 : (end_ < (2 * n ))) (PreH9 : (start <= split)) (PreH10 : (split <= end_)) (PreH11 : (0 <= (start % ( n ) ))) (PreH12 : ((start % ( n ) ) < n)) (PreH13 : (0 <= ((split + 1 ) % ( n ) ))) (PreH14 : (((split + 1 ) % ( n ) ) < n)) (PreH15 : (0 <= ((end_ + 1 ) % ( n ) ))) (PreH16 : (((end_ + 1 ) % ( n ) ) < n)) (PreH17 : ((@Forall Z) (Z.le (1)) labels )) (PreH18 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH19 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH20 : (NecklaceSolved labels n table length start )) (PreH21 : (NecklaceSplitPrefix labels n start end_ split best )) (PreH22 : ((length < n) -> (answer = 0))) (PreH23 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  (IntArray2.full energy 200 200 table )
  **  ((( &( "candidate" ) )) # Int  |->_)
  **  (IntArray.full heads n labels )
  **  ((( &( "gain" ) )) # Int  |-> (((Znth (start % ( n ) ) labels 0) * (Znth ((split + 1 ) % ( n ) ) labels 0) ) * (Znth ((end_ + 1 ) % ( n ) ) labels 0) ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heads" ) )) # Ptr  |-> heads)
  **  ((( &( "energy" ) )) # Ptr  |-> energy)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ (((((@Znth Z) (split) ((Znth start table inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth (split + 1 ) table inhabitant)) (0)) ) + (((Znth (start % ( n ) ) labels 0) * (Znth ((split + 1 ) % ( n ) ) labels 0) ) * (Znth ((end_ + 1 ) % ( n ) ) labels 0) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((@Znth Z) (split) ((Znth start table inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth (split + 1 ) table inhabitant)) (0)) ) + (((Znth (start % ( n ) ) labels 0) * (Znth ((split + 1 ) % ( n ) ) labels 0) ) * (Znth ((end_ + 1 ) % ( n ) ) labels 0) ) )) ”
) \/
(
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (end_: Z) (split: Z) (best: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (split < end_)) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (2 <= length)) (PreH5 : (length <= n)) (PreH6 : (0 <= start)) (PreH7 : (end_ = ((start + length ) - 1 ))) (PreH8 : (end_ < (2 * n ))) (PreH9 : (start <= split)) (PreH10 : (split <= end_)) (PreH11 : (0 <= (start % ( n ) ))) (PreH12 : ((start % ( n ) ) < n)) (PreH13 : (0 <= ((split + 1 ) % ( n ) ))) (PreH14 : (((split + 1 ) % ( n ) ) < n)) (PreH15 : (0 <= ((end_ + 1 ) % ( n ) ))) (PreH16 : (((end_ + 1 ) % ( n ) ) < n)) (PreH17 : ((@Forall Z) (Z.le (1)) labels )) (PreH18 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH19 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH20 : (NecklaceSolved labels n table length start )) (PreH21 : (NecklaceSplitPrefix labels n start end_ split best )) (PreH22 : ((length < n) -> (answer = 0))) (PreH23 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  (IntArray2.full energy 200 200 table )
  **  ((( &( "candidate" ) )) # Int  |->_)
  **  (IntArray.full heads n labels )
  **  ((( &( "gain" ) )) # Int  |-> (((Znth (start % ( n ) ) labels 0) * (Znth ((split + 1 ) % ( n ) ) labels 0) ) * (Znth ((end_ + 1 ) % ( n ) ) labels 0) ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heads" ) )) # Ptr  |-> heads)
  **  ((( &( "energy" ) )) # Ptr  |-> energy)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ (((((@Znth Z) (split) ((Znth start table inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth (split + 1 ) table inhabitant)) (0)) ) + (((Znth (start % ( n ) ) labels 0) * (Znth ((split + 1 ) % ( n ) ) labels 0) ) * (Znth ((end_ + 1 ) % ( n ) ) labels 0) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((@Znth Z) (split) ((Znth start table inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth (split + 1 ) table inhabitant)) (0)) ) + (((Znth (start % ( n ) ) labels 0) * (Znth ((split + 1 ) % ( n ) ) labels 0) ) * (Znth ((end_ + 1 ) % ( n ) ) labels 0) ) )) ”
).

Definition max_necklace_energy_safety_wit_26_split_goal_1 :=
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (end_: Z) (split: Z) (best: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (split < end_)) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (2 <= length)) (PreH5 : (length <= n)) (PreH6 : (0 <= start)) (PreH7 : (end_ = ((start + length ) - 1 ))) (PreH8 : (end_ < (2 * n ))) (PreH9 : (start <= split)) (PreH10 : (split <= end_)) (PreH11 : (0 <= (start % ( n ) ))) (PreH12 : ((start % ( n ) ) < n)) (PreH13 : (0 <= ((split + 1 ) % ( n ) ))) (PreH14 : (((split + 1 ) % ( n ) ) < n)) (PreH15 : (0 <= ((end_ + 1 ) % ( n ) ))) (PreH16 : (((end_ + 1 ) % ( n ) ) < n)) (PreH17 : ((@Forall Z) (Z.le (1)) labels )) (PreH18 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH19 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH20 : (NecklaceSolved labels n table length start )) (PreH21 : (NecklaceSplitPrefix labels n start end_ split best )) (PreH22 : ((length < n) -> (answer = 0))) (PreH23 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  (IntArray2.full energy 200 200 table )
  **  ((( &( "candidate" ) )) # Int  |->_)
  **  (IntArray.full heads n labels )
  **  ((( &( "gain" ) )) # Int  |-> (((Znth (start % ( n ) ) labels 0) * (Znth ((split + 1 ) % ( n ) ) labels 0) ) * (Znth ((end_ + 1 ) % ( n ) ) labels 0) ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heads" ) )) # Ptr  |-> heads)
  **  ((( &( "energy" ) )) # Ptr  |-> energy)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ (((((@Znth Z) (split) ((Znth start table inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth (split + 1 ) table inhabitant)) (0)) ) + (((Znth (start % ( n ) ) labels 0) * (Znth ((split + 1 ) % ( n ) ) labels 0) ) * (Znth ((end_ + 1 ) % ( n ) ) labels 0) ) ) <= INT_MAX) ”
.

Definition max_necklace_energy_safety_wit_26_split_goal_2 :=
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (end_: Z) (split: Z) (best: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (split < end_)) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (2 <= length)) (PreH5 : (length <= n)) (PreH6 : (0 <= start)) (PreH7 : (end_ = ((start + length ) - 1 ))) (PreH8 : (end_ < (2 * n ))) (PreH9 : (start <= split)) (PreH10 : (split <= end_)) (PreH11 : (0 <= (start % ( n ) ))) (PreH12 : ((start % ( n ) ) < n)) (PreH13 : (0 <= ((split + 1 ) % ( n ) ))) (PreH14 : (((split + 1 ) % ( n ) ) < n)) (PreH15 : (0 <= ((end_ + 1 ) % ( n ) ))) (PreH16 : (((end_ + 1 ) % ( n ) ) < n)) (PreH17 : ((@Forall Z) (Z.le (1)) labels )) (PreH18 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH19 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH20 : (NecklaceSolved labels n table length start )) (PreH21 : (NecklaceSplitPrefix labels n start end_ split best )) (PreH22 : ((length < n) -> (answer = 0))) (PreH23 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  (IntArray2.full energy 200 200 table )
  **  ((( &( "candidate" ) )) # Int  |->_)
  **  (IntArray.full heads n labels )
  **  ((( &( "gain" ) )) # Int  |-> (((Znth (start % ( n ) ) labels 0) * (Znth ((split + 1 ) % ( n ) ) labels 0) ) * (Znth ((end_ + 1 ) % ( n ) ) labels 0) ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heads" ) )) # Ptr  |-> heads)
  **  ((( &( "energy" ) )) # Ptr  |-> energy)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ ((INT_MIN) <= ((((@Znth Z) (split) ((Znth start table inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth (split + 1 ) table inhabitant)) (0)) ) + (((Znth (start % ( n ) ) labels 0) * (Znth ((split + 1 ) % ( n ) ) labels 0) ) * (Znth ((end_ + 1 ) % ( n ) ) labels 0) ) )) ”
.

Definition max_necklace_energy_safety_wit_27 :=
(
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (end_: Z) (split: Z) (best: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (split < end_)) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (2 <= length)) (PreH5 : (length <= n)) (PreH6 : (0 <= start)) (PreH7 : (end_ = ((start + length ) - 1 ))) (PreH8 : (end_ < (2 * n ))) (PreH9 : (start <= split)) (PreH10 : (split <= end_)) (PreH11 : (0 <= (start % ( n ) ))) (PreH12 : ((start % ( n ) ) < n)) (PreH13 : (0 <= ((split + 1 ) % ( n ) ))) (PreH14 : (((split + 1 ) % ( n ) ) < n)) (PreH15 : (0 <= ((end_ + 1 ) % ( n ) ))) (PreH16 : (((end_ + 1 ) % ( n ) ) < n)) (PreH17 : ((@Forall Z) (Z.le (1)) labels )) (PreH18 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH19 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH20 : (NecklaceSolved labels n table length start )) (PreH21 : (NecklaceSplitPrefix labels n start end_ split best )) (PreH22 : ((length < n) -> (answer = 0))) (PreH23 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  (IntArray2.full energy 200 200 table )
  **  ((( &( "candidate" ) )) # Int  |->_)
  **  (IntArray.full heads n labels )
  **  ((( &( "gain" ) )) # Int  |-> (((Znth (start % ( n ) ) labels 0) * (Znth ((split + 1 ) % ( n ) ) labels 0) ) * (Znth ((end_ + 1 ) % ( n ) ) labels 0) ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heads" ) )) # Ptr  |-> heads)
  **  ((( &( "energy" ) )) # Ptr  |-> energy)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ ((((@Znth Z) (split) ((Znth start table inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth (split + 1 ) table inhabitant)) (0)) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((@Znth Z) (split) ((Znth start table inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth (split + 1 ) table inhabitant)) (0)) )) ”
) \/
(
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (end_: Z) (split: Z) (best: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (split < end_)) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (2 <= length)) (PreH5 : (length <= n)) (PreH6 : (0 <= start)) (PreH7 : (end_ = ((start + length ) - 1 ))) (PreH8 : (end_ < (2 * n ))) (PreH9 : (start <= split)) (PreH10 : (split <= end_)) (PreH11 : (0 <= (start % ( n ) ))) (PreH12 : ((start % ( n ) ) < n)) (PreH13 : (0 <= ((split + 1 ) % ( n ) ))) (PreH14 : (((split + 1 ) % ( n ) ) < n)) (PreH15 : (0 <= ((end_ + 1 ) % ( n ) ))) (PreH16 : (((end_ + 1 ) % ( n ) ) < n)) (PreH17 : ((@Forall Z) (Z.le (1)) labels )) (PreH18 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH19 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH20 : (NecklaceSolved labels n table length start )) (PreH21 : (NecklaceSplitPrefix labels n start end_ split best )) (PreH22 : ((length < n) -> (answer = 0))) (PreH23 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  (IntArray2.full energy 200 200 table )
  **  ((( &( "candidate" ) )) # Int  |->_)
  **  (IntArray.full heads n labels )
  **  ((( &( "gain" ) )) # Int  |-> (((Znth (start % ( n ) ) labels 0) * (Znth ((split + 1 ) % ( n ) ) labels 0) ) * (Znth ((end_ + 1 ) % ( n ) ) labels 0) ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heads" ) )) # Ptr  |-> heads)
  **  ((( &( "energy" ) )) # Ptr  |-> energy)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ ((((@Znth Z) (split) ((Znth start table inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth (split + 1 ) table inhabitant)) (0)) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((@Znth Z) (split) ((Znth start table inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth (split + 1 ) table inhabitant)) (0)) )) ”
).

Definition max_necklace_energy_safety_wit_27_split_goal_1 :=
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (end_: Z) (split: Z) (best: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (split < end_)) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (2 <= length)) (PreH5 : (length <= n)) (PreH6 : (0 <= start)) (PreH7 : (end_ = ((start + length ) - 1 ))) (PreH8 : (end_ < (2 * n ))) (PreH9 : (start <= split)) (PreH10 : (split <= end_)) (PreH11 : (0 <= (start % ( n ) ))) (PreH12 : ((start % ( n ) ) < n)) (PreH13 : (0 <= ((split + 1 ) % ( n ) ))) (PreH14 : (((split + 1 ) % ( n ) ) < n)) (PreH15 : (0 <= ((end_ + 1 ) % ( n ) ))) (PreH16 : (((end_ + 1 ) % ( n ) ) < n)) (PreH17 : ((@Forall Z) (Z.le (1)) labels )) (PreH18 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH19 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH20 : (NecklaceSolved labels n table length start )) (PreH21 : (NecklaceSplitPrefix labels n start end_ split best )) (PreH22 : ((length < n) -> (answer = 0))) (PreH23 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  (IntArray2.full energy 200 200 table )
  **  ((( &( "candidate" ) )) # Int  |->_)
  **  (IntArray.full heads n labels )
  **  ((( &( "gain" ) )) # Int  |-> (((Znth (start % ( n ) ) labels 0) * (Znth ((split + 1 ) % ( n ) ) labels 0) ) * (Znth ((end_ + 1 ) % ( n ) ) labels 0) ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heads" ) )) # Ptr  |-> heads)
  **  ((( &( "energy" ) )) # Ptr  |-> energy)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ ((((@Znth Z) (split) ((Znth start table inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth (split + 1 ) table inhabitant)) (0)) ) <= INT_MAX) ”
.

Definition max_necklace_energy_safety_wit_27_split_goal_2 :=
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (end_: Z) (split: Z) (best: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (split < end_)) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (2 <= length)) (PreH5 : (length <= n)) (PreH6 : (0 <= start)) (PreH7 : (end_ = ((start + length ) - 1 ))) (PreH8 : (end_ < (2 * n ))) (PreH9 : (start <= split)) (PreH10 : (split <= end_)) (PreH11 : (0 <= (start % ( n ) ))) (PreH12 : ((start % ( n ) ) < n)) (PreH13 : (0 <= ((split + 1 ) % ( n ) ))) (PreH14 : (((split + 1 ) % ( n ) ) < n)) (PreH15 : (0 <= ((end_ + 1 ) % ( n ) ))) (PreH16 : (((end_ + 1 ) % ( n ) ) < n)) (PreH17 : ((@Forall Z) (Z.le (1)) labels )) (PreH18 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH19 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH20 : (NecklaceSolved labels n table length start )) (PreH21 : (NecklaceSplitPrefix labels n start end_ split best )) (PreH22 : ((length < n) -> (answer = 0))) (PreH23 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  (IntArray2.full energy 200 200 table )
  **  ((( &( "candidate" ) )) # Int  |->_)
  **  (IntArray.full heads n labels )
  **  ((( &( "gain" ) )) # Int  |-> (((Znth (start % ( n ) ) labels 0) * (Znth ((split + 1 ) % ( n ) ) labels 0) ) * (Znth ((end_ + 1 ) % ( n ) ) labels 0) ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heads" ) )) # Ptr  |-> heads)
  **  ((( &( "energy" ) )) # Ptr  |-> energy)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ ((INT_MIN) <= (((@Znth Z) (split) ((Znth start table inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth (split + 1 ) table inhabitant)) (0)) )) ”
.

Definition max_necklace_energy_safety_wit_28 :=
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (end_: Z) (split: Z) (best: Z) (answer: Z)  (PreH1 : (split < end_)) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (2 <= length)) (PreH5 : (length <= n)) (PreH6 : (0 <= start)) (PreH7 : (end_ = ((start + length ) - 1 ))) (PreH8 : (end_ < (2 * n ))) (PreH9 : (start <= split)) (PreH10 : (split <= end_)) (PreH11 : (0 <= (start % ( n ) ))) (PreH12 : ((start % ( n ) ) < n)) (PreH13 : (0 <= ((split + 1 ) % ( n ) ))) (PreH14 : (((split + 1 ) % ( n ) ) < n)) (PreH15 : (0 <= ((end_ + 1 ) % ( n ) ))) (PreH16 : (((end_ + 1 ) % ( n ) ) < n)) (PreH17 : ((@Forall Z) (Z.le (1)) labels )) (PreH18 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH19 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH20 : (NecklaceSolved labels n table length start )) (PreH21 : (NecklaceSplitPrefix labels n start end_ split best )) (PreH22 : ((length < n) -> (answer = 0))) (PreH23 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  (IntArray2.full energy 200 200 table )
  **  ((( &( "candidate" ) )) # Int  |->_)
  **  (IntArray.full heads n labels )
  **  ((( &( "gain" ) )) # Int  |-> (((Znth (start % ( n ) ) labels 0) * (Znth ((split + 1 ) % ( n ) ) labels 0) ) * (Znth ((end_ + 1 ) % ( n ) ) labels 0) ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heads" ) )) # Ptr  |-> heads)
  **  ((( &( "energy" ) )) # Ptr  |-> energy)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ ((split + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (split + 1 )) ”
.

Definition max_necklace_energy_safety_wit_29 :=
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (end_: Z) (split: Z) (best: Z) (answer: Z)  (PreH1 : (split < end_)) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (2 <= length)) (PreH5 : (length <= n)) (PreH6 : (0 <= start)) (PreH7 : (end_ = ((start + length ) - 1 ))) (PreH8 : (end_ < (2 * n ))) (PreH9 : (start <= split)) (PreH10 : (split <= end_)) (PreH11 : (0 <= (start % ( n ) ))) (PreH12 : ((start % ( n ) ) < n)) (PreH13 : (0 <= ((split + 1 ) % ( n ) ))) (PreH14 : (((split + 1 ) % ( n ) ) < n)) (PreH15 : (0 <= ((end_ + 1 ) % ( n ) ))) (PreH16 : (((end_ + 1 ) % ( n ) ) < n)) (PreH17 : ((@Forall Z) (Z.le (1)) labels )) (PreH18 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH19 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH20 : (NecklaceSolved labels n table length start )) (PreH21 : (NecklaceSplitPrefix labels n start end_ split best )) (PreH22 : ((length < n) -> (answer = 0))) (PreH23 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  (IntArray2.full energy 200 200 table )
  **  ((( &( "candidate" ) )) # Int  |->_)
  **  (IntArray.full heads n labels )
  **  ((( &( "gain" ) )) # Int  |-> (((Znth (start % ( n ) ) labels 0) * (Znth ((split + 1 ) % ( n ) ) labels 0) ) * (Znth ((end_ + 1 ) % ( n ) ) labels 0) ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heads" ) )) # Ptr  |-> heads)
  **  ((( &( "energy" ) )) # Ptr  |-> energy)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition max_necklace_energy_safety_wit_30 :=
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (end_: Z) (split: Z) (best: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (((((@Znth Z) (split) ((Znth start table inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth (split + 1 ) table inhabitant)) (0)) ) + (((Znth (start % ( n ) ) labels 0) * (Znth ((split + 1 ) % ( n ) ) labels 0) ) * (Znth ((end_ + 1 ) % ( n ) ) labels 0) ) ) > best)) (PreH2 : (split < end_)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (2 <= length)) (PreH6 : (length <= n)) (PreH7 : (0 <= start)) (PreH8 : (end_ = ((start + length ) - 1 ))) (PreH9 : (end_ < (2 * n ))) (PreH10 : (start <= split)) (PreH11 : (split <= end_)) (PreH12 : (0 <= (start % ( n ) ))) (PreH13 : ((start % ( n ) ) < n)) (PreH14 : (0 <= ((split + 1 ) % ( n ) ))) (PreH15 : (((split + 1 ) % ( n ) ) < n)) (PreH16 : (0 <= ((end_ + 1 ) % ( n ) ))) (PreH17 : (((end_ + 1 ) % ( n ) ) < n)) (PreH18 : ((@Forall Z) (Z.le (1)) labels )) (PreH19 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH20 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH21 : (NecklaceSolved labels n table length start )) (PreH22 : (NecklaceSplitPrefix labels n start end_ split best )) (PreH23 : ((length < n) -> (answer = 0))) (PreH24 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  (IntArray2.full energy 200 200 table )
  **  (IntArray.full heads n labels )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heads" ) )) # Ptr  |-> heads)
  **  ((( &( "energy" ) )) # Ptr  |-> energy)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "best" ) )) # Int  |-> ((((@Znth Z) (split) ((Znth start table inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth (split + 1 ) table inhabitant)) (0)) ) + (((Znth (start % ( n ) ) labels 0) * (Znth ((split + 1 ) % ( n ) ) labels 0) ) * (Znth ((end_ + 1 ) % ( n ) ) labels 0) ) ))
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ ((split + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (split + 1 )) ”
.

Definition max_necklace_energy_safety_wit_31 :=
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (end_: Z) (split: Z) (best: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (((((@Znth Z) (split) ((Znth start table inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth (split + 1 ) table inhabitant)) (0)) ) + (((Znth (start % ( n ) ) labels 0) * (Znth ((split + 1 ) % ( n ) ) labels 0) ) * (Znth ((end_ + 1 ) % ( n ) ) labels 0) ) ) > best)) (PreH2 : (split < end_)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (2 <= length)) (PreH6 : (length <= n)) (PreH7 : (0 <= start)) (PreH8 : (end_ = ((start + length ) - 1 ))) (PreH9 : (end_ < (2 * n ))) (PreH10 : (start <= split)) (PreH11 : (split <= end_)) (PreH12 : (0 <= (start % ( n ) ))) (PreH13 : ((start % ( n ) ) < n)) (PreH14 : (0 <= ((split + 1 ) % ( n ) ))) (PreH15 : (((split + 1 ) % ( n ) ) < n)) (PreH16 : (0 <= ((end_ + 1 ) % ( n ) ))) (PreH17 : (((end_ + 1 ) % ( n ) ) < n)) (PreH18 : ((@Forall Z) (Z.le (1)) labels )) (PreH19 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH20 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH21 : (NecklaceSolved labels n table length start )) (PreH22 : (NecklaceSplitPrefix labels n start end_ split best )) (PreH23 : ((length < n) -> (answer = 0))) (PreH24 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  (IntArray2.full energy 200 200 table )
  **  (IntArray.full heads n labels )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heads" ) )) # Ptr  |-> heads)
  **  ((( &( "energy" ) )) # Ptr  |-> energy)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "best" ) )) # Int  |-> ((((@Znth Z) (split) ((Znth start table inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth (split + 1 ) table inhabitant)) (0)) ) + (((Znth (start % ( n ) ) labels 0) * (Znth ((split + 1 ) % ( n ) ) labels 0) ) * (Znth ((end_ + 1 ) % ( n ) ) labels 0) ) ))
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition max_necklace_energy_safety_wit_32 :=
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (end_: Z) (split: Z) (best: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (((((@Znth Z) (split) ((Znth start table inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth (split + 1 ) table inhabitant)) (0)) ) + (((Znth (start % ( n ) ) labels 0) * (Znth ((split + 1 ) % ( n ) ) labels 0) ) * (Znth ((end_ + 1 ) % ( n ) ) labels 0) ) ) <= best)) (PreH2 : (split < end_)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (2 <= length)) (PreH6 : (length <= n)) (PreH7 : (0 <= start)) (PreH8 : (end_ = ((start + length ) - 1 ))) (PreH9 : (end_ < (2 * n ))) (PreH10 : (start <= split)) (PreH11 : (split <= end_)) (PreH12 : (0 <= (start % ( n ) ))) (PreH13 : ((start % ( n ) ) < n)) (PreH14 : (0 <= ((split + 1 ) % ( n ) ))) (PreH15 : (((split + 1 ) % ( n ) ) < n)) (PreH16 : (0 <= ((end_ + 1 ) % ( n ) ))) (PreH17 : (((end_ + 1 ) % ( n ) ) < n)) (PreH18 : ((@Forall Z) (Z.le (1)) labels )) (PreH19 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH20 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH21 : (NecklaceSolved labels n table length start )) (PreH22 : (NecklaceSplitPrefix labels n start end_ split best )) (PreH23 : ((length < n) -> (answer = 0))) (PreH24 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  (IntArray2.full energy 200 200 table )
  **  (IntArray.full heads n labels )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heads" ) )) # Ptr  |-> heads)
  **  ((( &( "energy" ) )) # Ptr  |-> energy)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ ((split + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (split + 1 )) ”
.

Definition max_necklace_energy_safety_wit_33 :=
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (end_: Z) (split: Z) (best: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (((((@Znth Z) (split) ((Znth start table inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth (split + 1 ) table inhabitant)) (0)) ) + (((Znth (start % ( n ) ) labels 0) * (Znth ((split + 1 ) % ( n ) ) labels 0) ) * (Znth ((end_ + 1 ) % ( n ) ) labels 0) ) ) <= best)) (PreH2 : (split < end_)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (2 <= length)) (PreH6 : (length <= n)) (PreH7 : (0 <= start)) (PreH8 : (end_ = ((start + length ) - 1 ))) (PreH9 : (end_ < (2 * n ))) (PreH10 : (start <= split)) (PreH11 : (split <= end_)) (PreH12 : (0 <= (start % ( n ) ))) (PreH13 : ((start % ( n ) ) < n)) (PreH14 : (0 <= ((split + 1 ) % ( n ) ))) (PreH15 : (((split + 1 ) % ( n ) ) < n)) (PreH16 : (0 <= ((end_ + 1 ) % ( n ) ))) (PreH17 : (((end_ + 1 ) % ( n ) ) < n)) (PreH18 : ((@Forall Z) (Z.le (1)) labels )) (PreH19 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH20 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH21 : (NecklaceSolved labels n table length start )) (PreH22 : (NecklaceSplitPrefix labels n start end_ split best )) (PreH23 : ((length < n) -> (answer = 0))) (PreH24 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  (IntArray2.full energy 200 200 table )
  **  (IntArray.full heads n labels )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heads" ) )) # Ptr  |-> heads)
  **  ((( &( "energy" ) )) # Ptr  |-> energy)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "split" ) )) # Int  |-> split)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition max_necklace_energy_safety_wit_34 :=
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (end_: Z) (split: Z) (best: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (best > answer)) (PreH2 : (length = n)) (PreH3 : (split >= end_)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (2 <= length)) (PreH7 : (length <= n)) (PreH8 : (0 <= start)) (PreH9 : (end_ = ((start + length ) - 1 ))) (PreH10 : (end_ < (2 * n ))) (PreH11 : (start <= split)) (PreH12 : (split <= end_)) (PreH13 : (0 <= (start % ( n ) ))) (PreH14 : ((start % ( n ) ) < n)) (PreH15 : (0 <= ((split + 1 ) % ( n ) ))) (PreH16 : (((split + 1 ) % ( n ) ) < n)) (PreH17 : (0 <= ((end_ + 1 ) % ( n ) ))) (PreH18 : (((end_ + 1 ) % ( n ) ) < n)) (PreH19 : ((@Forall Z) (Z.le (1)) labels )) (PreH20 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH21 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH22 : (NecklaceSolved labels n table length start )) (PreH23 : (NecklaceSplitPrefix labels n start end_ split best )) (PreH24 : ((length < n) -> (answer = 0))) (PreH25 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  (IntArray2.full energy 200 200 ((@replace_Znth (@list Z)) (start) (((@replace_Znth Z) (end_) (best) ((Znth start table inhabitant)))) (table)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heads" ) )) # Ptr  |-> heads)
  **  ((( &( "energy" ) )) # Ptr  |-> energy)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> best)
  **  (IntArray.full heads n labels )
|--
  “ ((start + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (start + 1 )) ”
.

Definition max_necklace_energy_safety_wit_35 :=
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (end_: Z) (split: Z) (best: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (best > answer)) (PreH2 : (length = n)) (PreH3 : (split >= end_)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (2 <= length)) (PreH7 : (length <= n)) (PreH8 : (0 <= start)) (PreH9 : (end_ = ((start + length ) - 1 ))) (PreH10 : (end_ < (2 * n ))) (PreH11 : (start <= split)) (PreH12 : (split <= end_)) (PreH13 : (0 <= (start % ( n ) ))) (PreH14 : ((start % ( n ) ) < n)) (PreH15 : (0 <= ((split + 1 ) % ( n ) ))) (PreH16 : (((split + 1 ) % ( n ) ) < n)) (PreH17 : (0 <= ((end_ + 1 ) % ( n ) ))) (PreH18 : (((end_ + 1 ) % ( n ) ) < n)) (PreH19 : ((@Forall Z) (Z.le (1)) labels )) (PreH20 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH21 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH22 : (NecklaceSolved labels n table length start )) (PreH23 : (NecklaceSplitPrefix labels n start end_ split best )) (PreH24 : ((length < n) -> (answer = 0))) (PreH25 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  (IntArray2.full energy 200 200 ((@replace_Znth (@list Z)) (start) (((@replace_Znth Z) (end_) (best) ((Znth start table inhabitant)))) (table)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heads" ) )) # Ptr  |-> heads)
  **  ((( &( "energy" ) )) # Ptr  |-> energy)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> best)
  **  (IntArray.full heads n labels )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition max_necklace_energy_safety_wit_36 :=
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (end_: Z) (split: Z) (best: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (length <> n)) (PreH2 : (split >= end_)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (2 <= length)) (PreH6 : (length <= n)) (PreH7 : (0 <= start)) (PreH8 : (end_ = ((start + length ) - 1 ))) (PreH9 : (end_ < (2 * n ))) (PreH10 : (start <= split)) (PreH11 : (split <= end_)) (PreH12 : (0 <= (start % ( n ) ))) (PreH13 : ((start % ( n ) ) < n)) (PreH14 : (0 <= ((split + 1 ) % ( n ) ))) (PreH15 : (((split + 1 ) % ( n ) ) < n)) (PreH16 : (0 <= ((end_ + 1 ) % ( n ) ))) (PreH17 : (((end_ + 1 ) % ( n ) ) < n)) (PreH18 : ((@Forall Z) (Z.le (1)) labels )) (PreH19 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH20 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH21 : (NecklaceSolved labels n table length start )) (PreH22 : (NecklaceSplitPrefix labels n start end_ split best )) (PreH23 : ((length < n) -> (answer = 0))) (PreH24 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  (IntArray2.full energy 200 200 ((@replace_Znth (@list Z)) (start) (((@replace_Znth Z) (end_) (best) ((Znth start table inhabitant)))) (table)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heads" ) )) # Ptr  |-> heads)
  **  ((( &( "energy" ) )) # Ptr  |-> energy)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full heads n labels )
|--
  “ ((start + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (start + 1 )) ”
.

Definition max_necklace_energy_safety_wit_37 :=
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (end_: Z) (split: Z) (best: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (length <> n)) (PreH2 : (split >= end_)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (2 <= length)) (PreH6 : (length <= n)) (PreH7 : (0 <= start)) (PreH8 : (end_ = ((start + length ) - 1 ))) (PreH9 : (end_ < (2 * n ))) (PreH10 : (start <= split)) (PreH11 : (split <= end_)) (PreH12 : (0 <= (start % ( n ) ))) (PreH13 : ((start % ( n ) ) < n)) (PreH14 : (0 <= ((split + 1 ) % ( n ) ))) (PreH15 : (((split + 1 ) % ( n ) ) < n)) (PreH16 : (0 <= ((end_ + 1 ) % ( n ) ))) (PreH17 : (((end_ + 1 ) % ( n ) ) < n)) (PreH18 : ((@Forall Z) (Z.le (1)) labels )) (PreH19 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH20 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH21 : (NecklaceSolved labels n table length start )) (PreH22 : (NecklaceSplitPrefix labels n start end_ split best )) (PreH23 : ((length < n) -> (answer = 0))) (PreH24 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  (IntArray2.full energy 200 200 ((@replace_Znth (@list Z)) (start) (((@replace_Znth Z) (end_) (best) ((Znth start table inhabitant)))) (table)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heads" ) )) # Ptr  |-> heads)
  **  ((( &( "energy" ) )) # Ptr  |-> energy)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full heads n labels )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition max_necklace_energy_safety_wit_38 :=
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (end_: Z) (split: Z) (best: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (best <= answer)) (PreH2 : (length = n)) (PreH3 : (split >= end_)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (2 <= length)) (PreH7 : (length <= n)) (PreH8 : (0 <= start)) (PreH9 : (end_ = ((start + length ) - 1 ))) (PreH10 : (end_ < (2 * n ))) (PreH11 : (start <= split)) (PreH12 : (split <= end_)) (PreH13 : (0 <= (start % ( n ) ))) (PreH14 : ((start % ( n ) ) < n)) (PreH15 : (0 <= ((split + 1 ) % ( n ) ))) (PreH16 : (((split + 1 ) % ( n ) ) < n)) (PreH17 : (0 <= ((end_ + 1 ) % ( n ) ))) (PreH18 : (((end_ + 1 ) % ( n ) ) < n)) (PreH19 : ((@Forall Z) (Z.le (1)) labels )) (PreH20 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH21 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH22 : (NecklaceSolved labels n table length start )) (PreH23 : (NecklaceSplitPrefix labels n start end_ split best )) (PreH24 : ((length < n) -> (answer = 0))) (PreH25 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  (IntArray2.full energy 200 200 ((@replace_Znth (@list Z)) (start) (((@replace_Znth Z) (end_) (best) ((Znth start table inhabitant)))) (table)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heads" ) )) # Ptr  |-> heads)
  **  ((( &( "energy" ) )) # Ptr  |-> energy)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full heads n labels )
|--
  “ ((start + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (start + 1 )) ”
.

Definition max_necklace_energy_safety_wit_39 :=
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (end_: Z) (split: Z) (best: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (best <= answer)) (PreH2 : (length = n)) (PreH3 : (split >= end_)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (2 <= length)) (PreH7 : (length <= n)) (PreH8 : (0 <= start)) (PreH9 : (end_ = ((start + length ) - 1 ))) (PreH10 : (end_ < (2 * n ))) (PreH11 : (start <= split)) (PreH12 : (split <= end_)) (PreH13 : (0 <= (start % ( n ) ))) (PreH14 : ((start % ( n ) ) < n)) (PreH15 : (0 <= ((split + 1 ) % ( n ) ))) (PreH16 : (((split + 1 ) % ( n ) ) < n)) (PreH17 : (0 <= ((end_ + 1 ) % ( n ) ))) (PreH18 : (((end_ + 1 ) % ( n ) ) < n)) (PreH19 : ((@Forall Z) (Z.le (1)) labels )) (PreH20 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH21 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH22 : (NecklaceSolved labels n table length start )) (PreH23 : (NecklaceSplitPrefix labels n start end_ split best )) (PreH24 : ((length < n) -> (answer = 0))) (PreH25 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  (IntArray2.full energy 200 200 ((@replace_Znth (@list Z)) (start) (((@replace_Znth Z) (end_) (best) ((Znth start table inhabitant)))) (table)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heads" ) )) # Ptr  |-> heads)
  **  ((( &( "energy" ) )) # Ptr  |-> energy)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full heads n labels )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition max_necklace_energy_safety_wit_40 :=
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (answer: Z)  (PreH1 : ((start + length ) > (2 * n ))) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (2 <= length)) (PreH5 : (length <= n)) (PreH6 : (0 <= start)) (PreH7 : ((start + length ) <= ((2 * n ) + 1 ))) (PreH8 : ((@Forall Z) (Z.le (1)) labels )) (PreH9 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH10 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH11 : (NecklaceSolved labels n table length start )) (PreH12 : ((length < n) -> (answer = 0))) (PreH13 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heads" ) )) # Ptr  |-> heads)
  **  ((( &( "energy" ) )) # Ptr  |-> energy)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full heads n labels )
  **  (IntArray2.full energy 200 200 table )
|--
  “ ((length + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (length + 1 )) ”
.

Definition max_necklace_energy_safety_wit_41 :=
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (answer: Z)  (PreH1 : ((start + length ) > (2 * n ))) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (2 <= length)) (PreH5 : (length <= n)) (PreH6 : (0 <= start)) (PreH7 : ((start + length ) <= ((2 * n ) + 1 ))) (PreH8 : ((@Forall Z) (Z.le (1)) labels )) (PreH9 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH10 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH11 : (NecklaceSolved labels n table length start )) (PreH12 : ((length < n) -> (answer = 0))) (PreH13 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heads" ) )) # Ptr  |-> heads)
  **  ((( &( "energy" ) )) # Ptr  |-> energy)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full heads n labels )
  **  (IntArray2.full energy 200 200 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition max_necklace_energy_entail_wit_1 :=
(
forall (labels: (@list Z)) (initial: (@list (@list Z))) (n: Z) (heads: Z) (energy: Z)  (PreH1 : (4 <= n)) (PreH2 : (n <= 100)) (PreH3 : ((@Forall Z) (Z.le (1)) labels )) (PreH4 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH5 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))),
  (IntArray.full heads n labels )
  **  (IntArray2.full energy 200 200 initial )
|--
  EX (table: (@list (@list Z))) ,
  “ (4 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (2 * n )) ”
  &&  “ ((@Forall Z) (Z.le (1)) labels ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) labels ) ”
  &&  “ forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000)) ”
  &&  “ (NecklaceSolved labels n table 1 0 ) ”
  &&  (IntArray.full heads n labels )
  **  (IntArray2.full energy 200 200 table )
) \/
(
forall (labels: (@list Z)) (initial: (@list (@list Z))) (n: Z)  (PreH1 : (4 <= n)) (PreH2 : (n <= 100)) (PreH3 : ((@Forall Z) (Z.le (1)) labels )) (PreH4 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH5 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))),
  TT && emp 
|--
  “ (NecklaceSolved labels n initial 1 0 ) ”
  &&  emp
).

Definition max_necklace_energy_entail_wit_1_split_goal_1 :=
forall (labels: (@list Z)) (initial: (@list (@list Z))) (n: Z)  (PreH1 : (4 <= n)) (PreH2 : (n <= 100)) (PreH3 : ((@Forall Z) (Z.le (1)) labels )) (PreH4 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH5 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))),
  (NecklaceSolved labels n initial 1 0 )
.

Definition max_necklace_energy_entail_wit_2 :=
(
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (start: Z)  `(Inhabited (@list Z)) (PreH1 : (start < (2 * n ))) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= start)) (PreH5 : (start <= (2 * n ))) (PreH6 : ((@Forall Z) (Z.le (1)) labels )) (PreH7 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH8 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH9 : (NecklaceSolved labels n table 1 start )),
  (IntArray2.full energy 200 200 ((@replace_Znth (@list Z)) (start) (((@replace_Znth Z) (start) (0) ((Znth start table inhabitant)))) (table)) )
  **  (IntArray.full heads n labels )
|--
  EX (table_2: (@list (@list Z))) ,
  “ (4 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= (start + 1 )) ”
  &&  “ ((start + 1 ) <= (2 * n )) ”
  &&  “ ((@Forall Z) (Z.le (1)) labels ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) labels ) ”
  &&  “ forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000)) ”
  &&  “ (NecklaceSolved labels n table_2 1 (start + 1 ) ) ”
  &&  (IntArray.full heads n labels )
  **  (IntArray2.full energy 200 200 table_2 )
) \/
(
forall (labels: (@list Z)) (n: Z) (table: (@list (@list Z))) (start: Z)  `(Inhabited (@list Z)) (PreH1 : (start < (2 * n ))) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= start)) (PreH5 : (start <= (2 * n ))) (PreH6 : ((@Forall Z) (Z.le (1)) labels )) (PreH7 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH8 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH9 : (NecklaceSolved labels n table 1 start )),
  TT && emp 
|--
  “ (NecklaceSolved labels n ((@replace_Znth (@list Z)) (start) (((@replace_Znth Z) (start) (0) ((Znth start table inhabitant)))) (table)) 1 (start + 1 ) ) ”
  &&  emp
).

Definition max_necklace_energy_entail_wit_2_split_goal_1 :=
forall (labels: (@list Z)) (n: Z) (table: (@list (@list Z))) (start: Z)  `(Inhabited (@list Z)) (PreH1 : (start < (2 * n ))) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= start)) (PreH5 : (start <= (2 * n ))) (PreH6 : ((@Forall Z) (Z.le (1)) labels )) (PreH7 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH8 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH9 : (NecklaceSolved labels n table 1 start )),
  (NecklaceSolved labels n ((@replace_Znth (@list Z)) (start) (((@replace_Znth Z) (start) (0) ((Znth start table inhabitant)))) (table)) 1 (start + 1 ) )
.

Definition max_necklace_energy_entail_wit_3 :=
(
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (start: Z)  (PreH1 : (start >= (2 * n ))) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= start)) (PreH5 : (start <= (2 * n ))) (PreH6 : ((@Forall Z) (Z.le (1)) labels )) (PreH7 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH8 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH9 : (NecklaceSolved labels n table 1 start )),
  (IntArray.full heads n labels )
  **  (IntArray2.full energy 200 200 table )
|--
  EX (table_2: (@list (@list Z))) ,
  “ (4 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (2 <= 2) ”
  &&  “ (2 <= (n + 1 )) ”
  &&  “ ((@Forall Z) (Z.le (1)) labels ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) labels ) ”
  &&  “ forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000)) ”
  &&  “ (NecklaceSolved labels n table_2 2 0 ) ”
  &&  “ ((2 <= n) -> (0 = 0)) ”
  &&  “ ((2 = (n + 1 )) -> (NecklaceAnswer labels n 0 )) ”
  &&  (IntArray.full heads n labels )
  **  (IntArray2.full energy 200 200 table_2 )
) \/
(
forall (labels: (@list Z)) (n: Z) (table: (@list (@list Z))) (start: Z)  (PreH1 : (start >= (2 * n ))) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= start)) (PreH5 : (start <= (2 * n ))) (PreH6 : ((@Forall Z) (Z.le (1)) labels )) (PreH7 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH8 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH9 : (NecklaceSolved labels n table 1 start )),
  TT && emp 
|--
  “ (NecklaceSolved labels n table 2 0 ) ”
  &&  emp
).

Definition max_necklace_energy_entail_wit_3_split_goal_1 :=
forall (labels: (@list Z)) (n: Z) (table: (@list (@list Z))) (start: Z)  (PreH1 : (start >= (2 * n ))) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= start)) (PreH5 : (start <= (2 * n ))) (PreH6 : ((@Forall Z) (Z.le (1)) labels )) (PreH7 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH8 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH9 : (NecklaceSolved labels n table 1 start )),
  (NecklaceSolved labels n table 2 0 )
.

Definition max_necklace_energy_entail_wit_4 :=
(
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (length: Z) (answer: Z)  (PreH1 : (length <= n)) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (2 <= length)) (PreH5 : (length <= (n + 1 ))) (PreH6 : ((@Forall Z) (Z.le (1)) labels )) (PreH7 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH8 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH9 : (NecklaceSolved labels n table length 0 )) (PreH10 : ((length <= n) -> (answer = 0))) (PreH11 : ((length = (n + 1 )) -> (NecklaceAnswer labels n answer ))),
  (IntArray.full heads n labels )
  **  (IntArray2.full energy 200 200 table )
|--
  EX (table_2: (@list (@list Z))) ,
  “ (4 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (2 <= length) ”
  &&  “ (length <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ ((0 + length ) <= ((2 * n ) + 1 )) ”
  &&  “ ((@Forall Z) (Z.le (1)) labels ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) labels ) ”
  &&  “ forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000)) ”
  &&  “ (NecklaceSolved labels n table_2 length 0 ) ”
  &&  “ ((length < n) -> (answer = 0)) ”
  &&  “ ((length = n) -> (NecklaceRingPrefix labels n 0 answer )) ”
  &&  (IntArray.full heads n labels )
  **  (IntArray2.full energy 200 200 table_2 )
) \/
(
forall (labels: (@list Z)) (n: Z) (table: (@list (@list Z))) (length: Z) (answer: Z)  (PreH1 : (length <= n)) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (2 <= length)) (PreH5 : (length <= (n + 1 ))) (PreH6 : ((@Forall Z) (Z.le (1)) labels )) (PreH7 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH8 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH9 : (NecklaceSolved labels n table length 0 )) (PreH10 : ((length <= n) -> (answer = 0))) (PreH11 : ((length = (n + 1 )) -> (NecklaceAnswer labels n answer ))),
  TT && emp 
|--
  “ ((length = n) -> (NecklaceRingPrefix labels n 0 answer )) ”
  &&  emp
).

Definition max_necklace_energy_entail_wit_4_split_goal_1 :=
forall (labels: (@list Z)) (n: Z) (table: (@list (@list Z))) (length: Z) (answer: Z)  (PreH1 : (length <= n)) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (2 <= length)) (PreH5 : (length <= (n + 1 ))) (PreH6 : ((@Forall Z) (Z.le (1)) labels )) (PreH7 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH8 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH9 : (NecklaceSolved labels n table length 0 )) (PreH10 : ((length <= n) -> (answer = 0))) (PreH11 : ((length = (n + 1 )) -> (NecklaceAnswer labels n answer ))),
  ((length = n) -> (NecklaceRingPrefix labels n 0 answer ))
.

Definition max_necklace_energy_entail_wit_5 :=
(
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (answer: Z)  (PreH1 : ((start + length ) <= (2 * n ))) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (2 <= length)) (PreH5 : (length <= n)) (PreH6 : (0 <= start)) (PreH7 : ((start + length ) <= ((2 * n ) + 1 ))) (PreH8 : ((@Forall Z) (Z.le (1)) labels )) (PreH9 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH10 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH11 : (NecklaceSolved labels n table length start )) (PreH12 : ((length < n) -> (answer = 0))) (PreH13 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  (IntArray.full heads n labels )
  **  (IntArray2.full energy 200 200 table )
|--
  EX (table_2: (@list (@list Z))) ,
  “ (4 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (2 <= length) ”
  &&  “ (length <= n) ”
  &&  “ (0 <= start) ”
  &&  “ (((start + length ) - 1 ) = ((start + length ) - 1 )) ”
  &&  “ (((start + length ) - 1 ) < (2 * n )) ”
  &&  “ (start <= start) ”
  &&  “ (start <= ((start + length ) - 1 )) ”
  &&  “ (0 <= (start % ( n ) )) ”
  &&  “ ((start % ( n ) ) < n) ”
  &&  “ (0 <= ((start + 1 ) % ( n ) )) ”
  &&  “ (((start + 1 ) % ( n ) ) < n) ”
  &&  “ (0 <= ((((start + length ) - 1 ) + 1 ) % ( n ) )) ”
  &&  “ (((((start + length ) - 1 ) + 1 ) % ( n ) ) < n) ”
  &&  “ ((@Forall Z) (Z.le (1)) labels ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) labels ) ”
  &&  “ forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000)) ”
  &&  “ (NecklaceSolved labels n table_2 length start ) ”
  &&  “ (NecklaceSplitPrefix labels n start ((start + length ) - 1 ) start 0 ) ”
  &&  “ ((length < n) -> (answer = 0)) ”
  &&  “ ((length = n) -> (NecklaceRingPrefix labels n start answer )) ”
  &&  (IntArray.full heads n labels )
  **  (IntArray2.full energy 200 200 table_2 )
) \/
(
forall (labels: (@list Z)) (n: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (answer: Z)  (PreH1 : ((start + length ) <= (2 * n ))) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (2 <= length)) (PreH5 : (length <= n)) (PreH6 : (0 <= start)) (PreH7 : ((start + length ) <= ((2 * n ) + 1 ))) (PreH8 : ((@Forall Z) (Z.le (1)) labels )) (PreH9 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH10 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH11 : (NecklaceSolved labels n table length start )) (PreH12 : ((length < n) -> (answer = 0))) (PreH13 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  TT && emp 
|--
  “ (NecklaceSplitPrefix labels n start ((start + length ) - 1 ) start 0 ) ”
  &&  “ (((((start + length ) - 1 ) + 1 ) % ( n ) ) < n) ”
  &&  “ (0 <= ((((start + length ) - 1 ) + 1 ) % ( n ) )) ”
  &&  “ (((start + 1 ) % ( n ) ) < n) ”
  &&  “ (0 <= ((start + 1 ) % ( n ) )) ”
  &&  “ ((start % ( n ) ) < n) ”
  &&  “ (0 <= (start % ( n ) )) ”
  &&  emp
).

Definition max_necklace_energy_entail_wit_5_split_goal_1 :=
forall (labels: (@list Z)) (n: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (answer: Z)  (PreH1 : ((start + length ) <= (2 * n ))) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (2 <= length)) (PreH5 : (length <= n)) (PreH6 : (0 <= start)) (PreH7 : ((start + length ) <= ((2 * n ) + 1 ))) (PreH8 : ((@Forall Z) (Z.le (1)) labels )) (PreH9 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH10 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH11 : (NecklaceSolved labels n table length start )) (PreH12 : ((length < n) -> (answer = 0))) (PreH13 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  (NecklaceSplitPrefix labels n start ((start + length ) - 1 ) start 0 )
.

Definition max_necklace_energy_entail_wit_5_split_goal_2 :=
forall (labels: (@list Z)) (n: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (answer: Z)  (PreH1 : ((start + length ) <= (2 * n ))) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (2 <= length)) (PreH5 : (length <= n)) (PreH6 : (0 <= start)) (PreH7 : ((start + length ) <= ((2 * n ) + 1 ))) (PreH8 : ((@Forall Z) (Z.le (1)) labels )) (PreH9 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH10 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH11 : (NecklaceSolved labels n table length start )) (PreH12 : ((length < n) -> (answer = 0))) (PreH13 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  (((((start + length ) - 1 ) + 1 ) % ( n ) ) < n)
.

Definition max_necklace_energy_entail_wit_5_split_goal_3 :=
forall (labels: (@list Z)) (n: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (answer: Z)  (PreH1 : ((start + length ) <= (2 * n ))) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (2 <= length)) (PreH5 : (length <= n)) (PreH6 : (0 <= start)) (PreH7 : ((start + length ) <= ((2 * n ) + 1 ))) (PreH8 : ((@Forall Z) (Z.le (1)) labels )) (PreH9 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH10 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH11 : (NecklaceSolved labels n table length start )) (PreH12 : ((length < n) -> (answer = 0))) (PreH13 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  (0 <= ((((start + length ) - 1 ) + 1 ) % ( n ) ))
.

Definition max_necklace_energy_entail_wit_5_split_goal_4 :=
forall (labels: (@list Z)) (n: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (answer: Z)  (PreH1 : ((start + length ) <= (2 * n ))) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (2 <= length)) (PreH5 : (length <= n)) (PreH6 : (0 <= start)) (PreH7 : ((start + length ) <= ((2 * n ) + 1 ))) (PreH8 : ((@Forall Z) (Z.le (1)) labels )) (PreH9 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH10 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH11 : (NecklaceSolved labels n table length start )) (PreH12 : ((length < n) -> (answer = 0))) (PreH13 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  (((start + 1 ) % ( n ) ) < n)
.

Definition max_necklace_energy_entail_wit_5_split_goal_5 :=
forall (labels: (@list Z)) (n: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (answer: Z)  (PreH1 : ((start + length ) <= (2 * n ))) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (2 <= length)) (PreH5 : (length <= n)) (PreH6 : (0 <= start)) (PreH7 : ((start + length ) <= ((2 * n ) + 1 ))) (PreH8 : ((@Forall Z) (Z.le (1)) labels )) (PreH9 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH10 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH11 : (NecklaceSolved labels n table length start )) (PreH12 : ((length < n) -> (answer = 0))) (PreH13 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  (0 <= ((start + 1 ) % ( n ) ))
.

Definition max_necklace_energy_entail_wit_5_split_goal_6 :=
forall (labels: (@list Z)) (n: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (answer: Z)  (PreH1 : ((start + length ) <= (2 * n ))) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (2 <= length)) (PreH5 : (length <= n)) (PreH6 : (0 <= start)) (PreH7 : ((start + length ) <= ((2 * n ) + 1 ))) (PreH8 : ((@Forall Z) (Z.le (1)) labels )) (PreH9 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH10 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH11 : (NecklaceSolved labels n table length start )) (PreH12 : ((length < n) -> (answer = 0))) (PreH13 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  ((start % ( n ) ) < n)
.

Definition max_necklace_energy_entail_wit_5_split_goal_7 :=
forall (labels: (@list Z)) (n: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (answer: Z)  (PreH1 : ((start + length ) <= (2 * n ))) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (2 <= length)) (PreH5 : (length <= n)) (PreH6 : (0 <= start)) (PreH7 : ((start + length ) <= ((2 * n ) + 1 ))) (PreH8 : ((@Forall Z) (Z.le (1)) labels )) (PreH9 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH10 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH11 : (NecklaceSolved labels n table length start )) (PreH12 : ((length < n) -> (answer = 0))) (PreH13 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  (0 <= (start % ( n ) ))
.

Definition max_necklace_energy_entail_wit_6_1 :=
(
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (end_: Z) (split: Z) (best: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (((((@Znth Z) (split) ((Znth start table inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth (split + 1 ) table inhabitant)) (0)) ) + (((Znth (start % ( n ) ) labels 0) * (Znth ((split + 1 ) % ( n ) ) labels 0) ) * (Znth ((end_ + 1 ) % ( n ) ) labels 0) ) ) > best)) (PreH2 : (split < end_)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (2 <= length)) (PreH6 : (length <= n)) (PreH7 : (0 <= start)) (PreH8 : (end_ = ((start + length ) - 1 ))) (PreH9 : (end_ < (2 * n ))) (PreH10 : (start <= split)) (PreH11 : (split <= end_)) (PreH12 : (0 <= (start % ( n ) ))) (PreH13 : ((start % ( n ) ) < n)) (PreH14 : (0 <= ((split + 1 ) % ( n ) ))) (PreH15 : (((split + 1 ) % ( n ) ) < n)) (PreH16 : (0 <= ((end_ + 1 ) % ( n ) ))) (PreH17 : (((end_ + 1 ) % ( n ) ) < n)) (PreH18 : ((@Forall Z) (Z.le (1)) labels )) (PreH19 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH20 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH21 : (NecklaceSolved labels n table length start )) (PreH22 : (NecklaceSplitPrefix labels n start end_ split best )) (PreH23 : ((length < n) -> (answer = 0))) (PreH24 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  (IntArray2.full energy 200 200 table )
  **  (IntArray.full heads n labels )
|--
  EX (table_2: (@list (@list Z))) ,
  “ (4 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (2 <= length) ”
  &&  “ (length <= n) ”
  &&  “ (0 <= start) ”
  &&  “ (end_ = ((start + length ) - 1 )) ”
  &&  “ (end_ < (2 * n )) ”
  &&  “ (start <= (split + 1 )) ”
  &&  “ ((split + 1 ) <= end_) ”
  &&  “ (0 <= (start % ( n ) )) ”
  &&  “ ((start % ( n ) ) < n) ”
  &&  “ (0 <= (((split + 1 ) + 1 ) % ( n ) )) ”
  &&  “ ((((split + 1 ) + 1 ) % ( n ) ) < n) ”
  &&  “ (0 <= ((end_ + 1 ) % ( n ) )) ”
  &&  “ (((end_ + 1 ) % ( n ) ) < n) ”
  &&  “ ((@Forall Z) (Z.le (1)) labels ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) labels ) ”
  &&  “ forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000)) ”
  &&  “ (NecklaceSolved labels n table_2 length start ) ”
  &&  “ (NecklaceSplitPrefix labels n start end_ (split + 1 ) ((((@Znth Z) (split) ((Znth start table inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth (split + 1 ) table inhabitant)) (0)) ) + (((Znth (start % ( n ) ) labels 0) * (Znth ((split + 1 ) % ( n ) ) labels 0) ) * (Znth ((end_ + 1 ) % ( n ) ) labels 0) ) ) ) ”
  &&  “ ((length < n) -> (answer = 0)) ”
  &&  “ ((length = n) -> (NecklaceRingPrefix labels n start answer )) ”
  &&  (IntArray.full heads n labels )
  **  (IntArray2.full energy 200 200 table_2 )
) \/
(
forall (labels: (@list Z)) (n: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (end_: Z) (split: Z) (best: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (((((@Znth Z) (split) ((Znth start table inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth (split + 1 ) table inhabitant)) (0)) ) + (((Znth (start % ( n ) ) labels 0) * (Znth ((split + 1 ) % ( n ) ) labels 0) ) * (Znth ((end_ + 1 ) % ( n ) ) labels 0) ) ) > best)) (PreH2 : (split < end_)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (2 <= length)) (PreH6 : (length <= n)) (PreH7 : (0 <= start)) (PreH8 : (end_ = ((start + length ) - 1 ))) (PreH9 : (end_ < (2 * n ))) (PreH10 : (start <= split)) (PreH11 : (split <= end_)) (PreH12 : (0 <= (start % ( n ) ))) (PreH13 : ((start % ( n ) ) < n)) (PreH14 : (0 <= ((split + 1 ) % ( n ) ))) (PreH15 : (((split + 1 ) % ( n ) ) < n)) (PreH16 : (0 <= ((end_ + 1 ) % ( n ) ))) (PreH17 : (((end_ + 1 ) % ( n ) ) < n)) (PreH18 : ((@Forall Z) (Z.le (1)) labels )) (PreH19 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH20 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH21 : (NecklaceSolved labels n table length start )) (PreH22 : (NecklaceSplitPrefix labels n start end_ split best )) (PreH23 : ((length < n) -> (answer = 0))) (PreH24 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  TT && emp 
|--
  “ (NecklaceSplitPrefix labels n start ((start + length ) - 1 ) (split + 1 ) ((((@Znth Z) (split) ((Znth start table inhabitant)) (0)) + ((@Znth Z) (((start + length ) - 1 )) ((Znth (split + 1 ) table inhabitant)) (0)) ) + (((Znth (start % ( n ) ) labels 0) * (Znth ((split + 1 ) % ( n ) ) labels 0) ) * (Znth ((((start + length ) - 1 ) + 1 ) % ( n ) ) labels 0) ) ) ) ”
  &&  “ ((((split + 1 ) + 1 ) % ( n ) ) < n) ”
  &&  “ (0 <= (((split + 1 ) + 1 ) % ( n ) )) ”
  &&  emp
).

Definition max_necklace_energy_entail_wit_6_1_split_goal_1 :=
forall (labels: (@list Z)) (n: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (end_: Z) (split: Z) (best: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (((((@Znth Z) (split) ((Znth start table inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth (split + 1 ) table inhabitant)) (0)) ) + (((Znth (start % ( n ) ) labels 0) * (Znth ((split + 1 ) % ( n ) ) labels 0) ) * (Znth ((end_ + 1 ) % ( n ) ) labels 0) ) ) > best)) (PreH2 : (split < end_)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (2 <= length)) (PreH6 : (length <= n)) (PreH7 : (0 <= start)) (PreH8 : (end_ = ((start + length ) - 1 ))) (PreH9 : (end_ < (2 * n ))) (PreH10 : (start <= split)) (PreH11 : (split <= end_)) (PreH12 : (0 <= (start % ( n ) ))) (PreH13 : ((start % ( n ) ) < n)) (PreH14 : (0 <= ((split + 1 ) % ( n ) ))) (PreH15 : (((split + 1 ) % ( n ) ) < n)) (PreH16 : (0 <= ((end_ + 1 ) % ( n ) ))) (PreH17 : (((end_ + 1 ) % ( n ) ) < n)) (PreH18 : ((@Forall Z) (Z.le (1)) labels )) (PreH19 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH20 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH21 : (NecklaceSolved labels n table length start )) (PreH22 : (NecklaceSplitPrefix labels n start end_ split best )) (PreH23 : ((length < n) -> (answer = 0))) (PreH24 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  (NecklaceSplitPrefix labels n start ((start + length ) - 1 ) (split + 1 ) ((((@Znth Z) (split) ((Znth start table inhabitant)) (0)) + ((@Znth Z) (((start + length ) - 1 )) ((Znth (split + 1 ) table inhabitant)) (0)) ) + (((Znth (start % ( n ) ) labels 0) * (Znth ((split + 1 ) % ( n ) ) labels 0) ) * (Znth ((((start + length ) - 1 ) + 1 ) % ( n ) ) labels 0) ) ) )
.

Definition max_necklace_energy_entail_wit_6_1_split_goal_2 :=
forall (labels: (@list Z)) (n: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (end_: Z) (split: Z) (best: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (((((@Znth Z) (split) ((Znth start table inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth (split + 1 ) table inhabitant)) (0)) ) + (((Znth (start % ( n ) ) labels 0) * (Znth ((split + 1 ) % ( n ) ) labels 0) ) * (Znth ((end_ + 1 ) % ( n ) ) labels 0) ) ) > best)) (PreH2 : (split < end_)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (2 <= length)) (PreH6 : (length <= n)) (PreH7 : (0 <= start)) (PreH8 : (end_ = ((start + length ) - 1 ))) (PreH9 : (end_ < (2 * n ))) (PreH10 : (start <= split)) (PreH11 : (split <= end_)) (PreH12 : (0 <= (start % ( n ) ))) (PreH13 : ((start % ( n ) ) < n)) (PreH14 : (0 <= ((split + 1 ) % ( n ) ))) (PreH15 : (((split + 1 ) % ( n ) ) < n)) (PreH16 : (0 <= ((end_ + 1 ) % ( n ) ))) (PreH17 : (((end_ + 1 ) % ( n ) ) < n)) (PreH18 : ((@Forall Z) (Z.le (1)) labels )) (PreH19 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH20 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH21 : (NecklaceSolved labels n table length start )) (PreH22 : (NecklaceSplitPrefix labels n start end_ split best )) (PreH23 : ((length < n) -> (answer = 0))) (PreH24 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  ((((split + 1 ) + 1 ) % ( n ) ) < n)
.

Definition max_necklace_energy_entail_wit_6_1_split_goal_3 :=
forall (labels: (@list Z)) (n: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (end_: Z) (split: Z) (best: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (((((@Znth Z) (split) ((Znth start table inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth (split + 1 ) table inhabitant)) (0)) ) + (((Znth (start % ( n ) ) labels 0) * (Znth ((split + 1 ) % ( n ) ) labels 0) ) * (Znth ((end_ + 1 ) % ( n ) ) labels 0) ) ) > best)) (PreH2 : (split < end_)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (2 <= length)) (PreH6 : (length <= n)) (PreH7 : (0 <= start)) (PreH8 : (end_ = ((start + length ) - 1 ))) (PreH9 : (end_ < (2 * n ))) (PreH10 : (start <= split)) (PreH11 : (split <= end_)) (PreH12 : (0 <= (start % ( n ) ))) (PreH13 : ((start % ( n ) ) < n)) (PreH14 : (0 <= ((split + 1 ) % ( n ) ))) (PreH15 : (((split + 1 ) % ( n ) ) < n)) (PreH16 : (0 <= ((end_ + 1 ) % ( n ) ))) (PreH17 : (((end_ + 1 ) % ( n ) ) < n)) (PreH18 : ((@Forall Z) (Z.le (1)) labels )) (PreH19 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH20 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH21 : (NecklaceSolved labels n table length start )) (PreH22 : (NecklaceSplitPrefix labels n start end_ split best )) (PreH23 : ((length < n) -> (answer = 0))) (PreH24 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  (0 <= (((split + 1 ) + 1 ) % ( n ) ))
.

Definition max_necklace_energy_entail_wit_6_2 :=
(
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (end_: Z) (split: Z) (best: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (((((@Znth Z) (split) ((Znth start table inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth (split + 1 ) table inhabitant)) (0)) ) + (((Znth (start % ( n ) ) labels 0) * (Znth ((split + 1 ) % ( n ) ) labels 0) ) * (Znth ((end_ + 1 ) % ( n ) ) labels 0) ) ) <= best)) (PreH2 : (split < end_)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (2 <= length)) (PreH6 : (length <= n)) (PreH7 : (0 <= start)) (PreH8 : (end_ = ((start + length ) - 1 ))) (PreH9 : (end_ < (2 * n ))) (PreH10 : (start <= split)) (PreH11 : (split <= end_)) (PreH12 : (0 <= (start % ( n ) ))) (PreH13 : ((start % ( n ) ) < n)) (PreH14 : (0 <= ((split + 1 ) % ( n ) ))) (PreH15 : (((split + 1 ) % ( n ) ) < n)) (PreH16 : (0 <= ((end_ + 1 ) % ( n ) ))) (PreH17 : (((end_ + 1 ) % ( n ) ) < n)) (PreH18 : ((@Forall Z) (Z.le (1)) labels )) (PreH19 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH20 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH21 : (NecklaceSolved labels n table length start )) (PreH22 : (NecklaceSplitPrefix labels n start end_ split best )) (PreH23 : ((length < n) -> (answer = 0))) (PreH24 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  (IntArray2.full energy 200 200 table )
  **  (IntArray.full heads n labels )
|--
  EX (table_2: (@list (@list Z))) ,
  “ (4 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (2 <= length) ”
  &&  “ (length <= n) ”
  &&  “ (0 <= start) ”
  &&  “ (end_ = ((start + length ) - 1 )) ”
  &&  “ (end_ < (2 * n )) ”
  &&  “ (start <= (split + 1 )) ”
  &&  “ ((split + 1 ) <= end_) ”
  &&  “ (0 <= (start % ( n ) )) ”
  &&  “ ((start % ( n ) ) < n) ”
  &&  “ (0 <= (((split + 1 ) + 1 ) % ( n ) )) ”
  &&  “ ((((split + 1 ) + 1 ) % ( n ) ) < n) ”
  &&  “ (0 <= ((end_ + 1 ) % ( n ) )) ”
  &&  “ (((end_ + 1 ) % ( n ) ) < n) ”
  &&  “ ((@Forall Z) (Z.le (1)) labels ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) labels ) ”
  &&  “ forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000)) ”
  &&  “ (NecklaceSolved labels n table_2 length start ) ”
  &&  “ (NecklaceSplitPrefix labels n start end_ (split + 1 ) best ) ”
  &&  “ ((length < n) -> (answer = 0)) ”
  &&  “ ((length = n) -> (NecklaceRingPrefix labels n start answer )) ”
  &&  (IntArray.full heads n labels )
  **  (IntArray2.full energy 200 200 table_2 )
) \/
(
forall (labels: (@list Z)) (n: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (end_: Z) (split: Z) (best: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (((((@Znth Z) (split) ((Znth start table inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth (split + 1 ) table inhabitant)) (0)) ) + (((Znth (start % ( n ) ) labels 0) * (Znth ((split + 1 ) % ( n ) ) labels 0) ) * (Znth ((end_ + 1 ) % ( n ) ) labels 0) ) ) <= best)) (PreH2 : (split < end_)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (2 <= length)) (PreH6 : (length <= n)) (PreH7 : (0 <= start)) (PreH8 : (end_ = ((start + length ) - 1 ))) (PreH9 : (end_ < (2 * n ))) (PreH10 : (start <= split)) (PreH11 : (split <= end_)) (PreH12 : (0 <= (start % ( n ) ))) (PreH13 : ((start % ( n ) ) < n)) (PreH14 : (0 <= ((split + 1 ) % ( n ) ))) (PreH15 : (((split + 1 ) % ( n ) ) < n)) (PreH16 : (0 <= ((end_ + 1 ) % ( n ) ))) (PreH17 : (((end_ + 1 ) % ( n ) ) < n)) (PreH18 : ((@Forall Z) (Z.le (1)) labels )) (PreH19 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH20 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH21 : (NecklaceSolved labels n table length start )) (PreH22 : (NecklaceSplitPrefix labels n start end_ split best )) (PreH23 : ((length < n) -> (answer = 0))) (PreH24 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  TT && emp 
|--
  “ (NecklaceSplitPrefix labels n start ((start + length ) - 1 ) (split + 1 ) best ) ”
  &&  “ ((((split + 1 ) + 1 ) % ( n ) ) < n) ”
  &&  “ (0 <= (((split + 1 ) + 1 ) % ( n ) )) ”
  &&  emp
).

Definition max_necklace_energy_entail_wit_6_2_split_goal_1 :=
forall (labels: (@list Z)) (n: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (end_: Z) (split: Z) (best: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (((((@Znth Z) (split) ((Znth start table inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth (split + 1 ) table inhabitant)) (0)) ) + (((Znth (start % ( n ) ) labels 0) * (Znth ((split + 1 ) % ( n ) ) labels 0) ) * (Znth ((end_ + 1 ) % ( n ) ) labels 0) ) ) <= best)) (PreH2 : (split < end_)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (2 <= length)) (PreH6 : (length <= n)) (PreH7 : (0 <= start)) (PreH8 : (end_ = ((start + length ) - 1 ))) (PreH9 : (end_ < (2 * n ))) (PreH10 : (start <= split)) (PreH11 : (split <= end_)) (PreH12 : (0 <= (start % ( n ) ))) (PreH13 : ((start % ( n ) ) < n)) (PreH14 : (0 <= ((split + 1 ) % ( n ) ))) (PreH15 : (((split + 1 ) % ( n ) ) < n)) (PreH16 : (0 <= ((end_ + 1 ) % ( n ) ))) (PreH17 : (((end_ + 1 ) % ( n ) ) < n)) (PreH18 : ((@Forall Z) (Z.le (1)) labels )) (PreH19 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH20 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH21 : (NecklaceSolved labels n table length start )) (PreH22 : (NecklaceSplitPrefix labels n start end_ split best )) (PreH23 : ((length < n) -> (answer = 0))) (PreH24 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  (NecklaceSplitPrefix labels n start ((start + length ) - 1 ) (split + 1 ) best )
.

Definition max_necklace_energy_entail_wit_6_2_split_goal_2 :=
forall (labels: (@list Z)) (n: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (end_: Z) (split: Z) (best: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (((((@Znth Z) (split) ((Znth start table inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth (split + 1 ) table inhabitant)) (0)) ) + (((Znth (start % ( n ) ) labels 0) * (Znth ((split + 1 ) % ( n ) ) labels 0) ) * (Znth ((end_ + 1 ) % ( n ) ) labels 0) ) ) <= best)) (PreH2 : (split < end_)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (2 <= length)) (PreH6 : (length <= n)) (PreH7 : (0 <= start)) (PreH8 : (end_ = ((start + length ) - 1 ))) (PreH9 : (end_ < (2 * n ))) (PreH10 : (start <= split)) (PreH11 : (split <= end_)) (PreH12 : (0 <= (start % ( n ) ))) (PreH13 : ((start % ( n ) ) < n)) (PreH14 : (0 <= ((split + 1 ) % ( n ) ))) (PreH15 : (((split + 1 ) % ( n ) ) < n)) (PreH16 : (0 <= ((end_ + 1 ) % ( n ) ))) (PreH17 : (((end_ + 1 ) % ( n ) ) < n)) (PreH18 : ((@Forall Z) (Z.le (1)) labels )) (PreH19 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH20 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH21 : (NecklaceSolved labels n table length start )) (PreH22 : (NecklaceSplitPrefix labels n start end_ split best )) (PreH23 : ((length < n) -> (answer = 0))) (PreH24 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  ((((split + 1 ) + 1 ) % ( n ) ) < n)
.

Definition max_necklace_energy_entail_wit_6_2_split_goal_3 :=
forall (labels: (@list Z)) (n: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (end_: Z) (split: Z) (best: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (((((@Znth Z) (split) ((Znth start table inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth (split + 1 ) table inhabitant)) (0)) ) + (((Znth (start % ( n ) ) labels 0) * (Znth ((split + 1 ) % ( n ) ) labels 0) ) * (Znth ((end_ + 1 ) % ( n ) ) labels 0) ) ) <= best)) (PreH2 : (split < end_)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (2 <= length)) (PreH6 : (length <= n)) (PreH7 : (0 <= start)) (PreH8 : (end_ = ((start + length ) - 1 ))) (PreH9 : (end_ < (2 * n ))) (PreH10 : (start <= split)) (PreH11 : (split <= end_)) (PreH12 : (0 <= (start % ( n ) ))) (PreH13 : ((start % ( n ) ) < n)) (PreH14 : (0 <= ((split + 1 ) % ( n ) ))) (PreH15 : (((split + 1 ) % ( n ) ) < n)) (PreH16 : (0 <= ((end_ + 1 ) % ( n ) ))) (PreH17 : (((end_ + 1 ) % ( n ) ) < n)) (PreH18 : ((@Forall Z) (Z.le (1)) labels )) (PreH19 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH20 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH21 : (NecklaceSolved labels n table length start )) (PreH22 : (NecklaceSplitPrefix labels n start end_ split best )) (PreH23 : ((length < n) -> (answer = 0))) (PreH24 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  (0 <= (((split + 1 ) + 1 ) % ( n ) ))
.

Definition max_necklace_energy_entail_wit_7_1 :=
(
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (end_: Z) (split: Z) (best: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (best > answer)) (PreH2 : (length = n)) (PreH3 : (split >= end_)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (2 <= length)) (PreH7 : (length <= n)) (PreH8 : (0 <= start)) (PreH9 : (end_ = ((start + length ) - 1 ))) (PreH10 : (end_ < (2 * n ))) (PreH11 : (start <= split)) (PreH12 : (split <= end_)) (PreH13 : (0 <= (start % ( n ) ))) (PreH14 : ((start % ( n ) ) < n)) (PreH15 : (0 <= ((split + 1 ) % ( n ) ))) (PreH16 : (((split + 1 ) % ( n ) ) < n)) (PreH17 : (0 <= ((end_ + 1 ) % ( n ) ))) (PreH18 : (((end_ + 1 ) % ( n ) ) < n)) (PreH19 : ((@Forall Z) (Z.le (1)) labels )) (PreH20 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH21 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH22 : (NecklaceSolved labels n table length start )) (PreH23 : (NecklaceSplitPrefix labels n start end_ split best )) (PreH24 : ((length < n) -> (answer = 0))) (PreH25 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  (IntArray2.full energy 200 200 ((@replace_Znth (@list Z)) (start) (((@replace_Znth Z) (end_) (best) ((Znth start table inhabitant)))) (table)) )
  **  (IntArray.full heads n labels )
|--
  EX (table_2: (@list (@list Z))) ,
  “ (4 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (2 <= length) ”
  &&  “ (length <= n) ”
  &&  “ (0 <= (start + 1 )) ”
  &&  “ (((start + 1 ) + length ) <= ((2 * n ) + 1 )) ”
  &&  “ ((@Forall Z) (Z.le (1)) labels ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) labels ) ”
  &&  “ forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000)) ”
  &&  “ (NecklaceSolved labels n table_2 length (start + 1 ) ) ”
  &&  “ ((length < n) -> (best = 0)) ”
  &&  “ ((length = n) -> (NecklaceRingPrefix labels n (start + 1 ) best )) ”
  &&  (IntArray.full heads n labels )
  **  (IntArray2.full energy 200 200 table_2 )
) \/
(
forall (labels: (@list Z)) (n: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (end_: Z) (split: Z) (best: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (best > answer)) (PreH2 : (length = n)) (PreH3 : (split >= end_)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (2 <= length)) (PreH7 : (length <= n)) (PreH8 : (0 <= start)) (PreH9 : (end_ = ((start + length ) - 1 ))) (PreH10 : (end_ < (2 * n ))) (PreH11 : (start <= split)) (PreH12 : (split <= end_)) (PreH13 : (0 <= (start % ( n ) ))) (PreH14 : ((start % ( n ) ) < n)) (PreH15 : (0 <= ((split + 1 ) % ( n ) ))) (PreH16 : (((split + 1 ) % ( n ) ) < n)) (PreH17 : (0 <= ((end_ + 1 ) % ( n ) ))) (PreH18 : (((end_ + 1 ) % ( n ) ) < n)) (PreH19 : ((@Forall Z) (Z.le (1)) labels )) (PreH20 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH21 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH22 : (NecklaceSolved labels n table length start )) (PreH23 : (NecklaceSplitPrefix labels n start end_ split best )) (PreH24 : ((length < n) -> (answer = 0))) (PreH25 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  TT && emp 
|--
  “ ((n = n) -> (NecklaceRingPrefix labels n (start + 1 ) best )) ”
  &&  “ (NecklaceSolved labels n ((@replace_Znth (@list Z)) (start) (((@replace_Znth Z) (((start + length ) - 1 )) (best) ((Znth start table inhabitant)))) (table)) n (start + 1 ) ) ”
  &&  emp
).

Definition max_necklace_energy_entail_wit_7_1_split_goal_1 :=
forall (labels: (@list Z)) (n: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (end_: Z) (split: Z) (best: Z) (answer: Z)  (PreH1 : (best > answer)) (PreH2 : (length = n)) (PreH3 : (split >= end_)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (2 <= length)) (PreH7 : (length <= n)) (PreH8 : (0 <= start)) (PreH9 : (end_ = ((start + length ) - 1 ))) (PreH10 : (end_ < (2 * n ))) (PreH11 : (start <= split)) (PreH12 : (split <= end_)) (PreH13 : (0 <= (start % ( n ) ))) (PreH14 : ((start % ( n ) ) < n)) (PreH15 : (0 <= ((split + 1 ) % ( n ) ))) (PreH16 : (((split + 1 ) % ( n ) ) < n)) (PreH17 : (0 <= ((end_ + 1 ) % ( n ) ))) (PreH18 : (((end_ + 1 ) % ( n ) ) < n)) (PreH19 : ((@Forall Z) (Z.le (1)) labels )) (PreH20 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH21 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH22 : (NecklaceSolved labels n table length start )) (PreH23 : (NecklaceSplitPrefix labels n start end_ split best )) (PreH24 : ((length < n) -> (answer = 0))) (PreH25 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  ((n = n) -> (NecklaceRingPrefix labels n (start + 1 ) best ))
.

Definition max_necklace_energy_entail_wit_7_1_split_goal_2 :=
forall (labels: (@list Z)) (n: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (end_: Z) (split: Z) (best: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (best > answer)) (PreH2 : (length = n)) (PreH3 : (split >= end_)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (2 <= length)) (PreH7 : (length <= n)) (PreH8 : (0 <= start)) (PreH9 : (end_ = ((start + length ) - 1 ))) (PreH10 : (end_ < (2 * n ))) (PreH11 : (start <= split)) (PreH12 : (split <= end_)) (PreH13 : (0 <= (start % ( n ) ))) (PreH14 : ((start % ( n ) ) < n)) (PreH15 : (0 <= ((split + 1 ) % ( n ) ))) (PreH16 : (((split + 1 ) % ( n ) ) < n)) (PreH17 : (0 <= ((end_ + 1 ) % ( n ) ))) (PreH18 : (((end_ + 1 ) % ( n ) ) < n)) (PreH19 : ((@Forall Z) (Z.le (1)) labels )) (PreH20 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH21 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH22 : (NecklaceSolved labels n table length start )) (PreH23 : (NecklaceSplitPrefix labels n start end_ split best )) (PreH24 : ((length < n) -> (answer = 0))) (PreH25 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  (NecklaceSolved labels n ((@replace_Znth (@list Z)) (start) (((@replace_Znth Z) (((start + length ) - 1 )) (best) ((Znth start table inhabitant)))) (table)) n (start + 1 ) )
.

Definition max_necklace_energy_entail_wit_7_2 :=
(
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (end_: Z) (split: Z) (best: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (length <> n)) (PreH2 : (split >= end_)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (2 <= length)) (PreH6 : (length <= n)) (PreH7 : (0 <= start)) (PreH8 : (end_ = ((start + length ) - 1 ))) (PreH9 : (end_ < (2 * n ))) (PreH10 : (start <= split)) (PreH11 : (split <= end_)) (PreH12 : (0 <= (start % ( n ) ))) (PreH13 : ((start % ( n ) ) < n)) (PreH14 : (0 <= ((split + 1 ) % ( n ) ))) (PreH15 : (((split + 1 ) % ( n ) ) < n)) (PreH16 : (0 <= ((end_ + 1 ) % ( n ) ))) (PreH17 : (((end_ + 1 ) % ( n ) ) < n)) (PreH18 : ((@Forall Z) (Z.le (1)) labels )) (PreH19 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH20 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH21 : (NecklaceSolved labels n table length start )) (PreH22 : (NecklaceSplitPrefix labels n start end_ split best )) (PreH23 : ((length < n) -> (answer = 0))) (PreH24 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  (IntArray2.full energy 200 200 ((@replace_Znth (@list Z)) (start) (((@replace_Znth Z) (end_) (best) ((Znth start table inhabitant)))) (table)) )
  **  (IntArray.full heads n labels )
|--
  EX (table_2: (@list (@list Z))) ,
  “ (4 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (2 <= length) ”
  &&  “ (length <= n) ”
  &&  “ (0 <= (start + 1 )) ”
  &&  “ (((start + 1 ) + length ) <= ((2 * n ) + 1 )) ”
  &&  “ ((@Forall Z) (Z.le (1)) labels ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) labels ) ”
  &&  “ forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000)) ”
  &&  “ (NecklaceSolved labels n table_2 length (start + 1 ) ) ”
  &&  “ ((length < n) -> (answer = 0)) ”
  &&  “ ((length = n) -> (NecklaceRingPrefix labels n (start + 1 ) answer )) ”
  &&  (IntArray.full heads n labels )
  **  (IntArray2.full energy 200 200 table_2 )
) \/
(
forall (labels: (@list Z)) (n: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (end_: Z) (split: Z) (best: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (length <> n)) (PreH2 : (split >= end_)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (2 <= length)) (PreH6 : (length <= n)) (PreH7 : (0 <= start)) (PreH8 : (end_ = ((start + length ) - 1 ))) (PreH9 : (end_ < (2 * n ))) (PreH10 : (start <= split)) (PreH11 : (split <= end_)) (PreH12 : (0 <= (start % ( n ) ))) (PreH13 : ((start % ( n ) ) < n)) (PreH14 : (0 <= ((split + 1 ) % ( n ) ))) (PreH15 : (((split + 1 ) % ( n ) ) < n)) (PreH16 : (0 <= ((end_ + 1 ) % ( n ) ))) (PreH17 : (((end_ + 1 ) % ( n ) ) < n)) (PreH18 : ((@Forall Z) (Z.le (1)) labels )) (PreH19 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH20 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH21 : (NecklaceSolved labels n table length start )) (PreH22 : (NecklaceSplitPrefix labels n start end_ split best )) (PreH23 : ((length < n) -> (answer = 0))) (PreH24 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  TT && emp 
|--
  “ (NecklaceSolved labels n ((@replace_Znth (@list Z)) (start) (((@replace_Znth Z) (((start + length ) - 1 )) (best) ((Znth start table inhabitant)))) (table)) length (start + 1 ) ) ”
  &&  emp
).

Definition max_necklace_energy_entail_wit_7_2_split_goal_1 :=
forall (labels: (@list Z)) (n: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (end_: Z) (split: Z) (best: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (length <> n)) (PreH2 : (split >= end_)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (2 <= length)) (PreH6 : (length <= n)) (PreH7 : (0 <= start)) (PreH8 : (end_ = ((start + length ) - 1 ))) (PreH9 : (end_ < (2 * n ))) (PreH10 : (start <= split)) (PreH11 : (split <= end_)) (PreH12 : (0 <= (start % ( n ) ))) (PreH13 : ((start % ( n ) ) < n)) (PreH14 : (0 <= ((split + 1 ) % ( n ) ))) (PreH15 : (((split + 1 ) % ( n ) ) < n)) (PreH16 : (0 <= ((end_ + 1 ) % ( n ) ))) (PreH17 : (((end_ + 1 ) % ( n ) ) < n)) (PreH18 : ((@Forall Z) (Z.le (1)) labels )) (PreH19 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH20 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH21 : (NecklaceSolved labels n table length start )) (PreH22 : (NecklaceSplitPrefix labels n start end_ split best )) (PreH23 : ((length < n) -> (answer = 0))) (PreH24 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  (NecklaceSolved labels n ((@replace_Znth (@list Z)) (start) (((@replace_Znth Z) (((start + length ) - 1 )) (best) ((Znth start table inhabitant)))) (table)) length (start + 1 ) )
.

Definition max_necklace_energy_entail_wit_7_3 :=
(
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (end_: Z) (split: Z) (best: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (best <= answer)) (PreH2 : (length = n)) (PreH3 : (split >= end_)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (2 <= length)) (PreH7 : (length <= n)) (PreH8 : (0 <= start)) (PreH9 : (end_ = ((start + length ) - 1 ))) (PreH10 : (end_ < (2 * n ))) (PreH11 : (start <= split)) (PreH12 : (split <= end_)) (PreH13 : (0 <= (start % ( n ) ))) (PreH14 : ((start % ( n ) ) < n)) (PreH15 : (0 <= ((split + 1 ) % ( n ) ))) (PreH16 : (((split + 1 ) % ( n ) ) < n)) (PreH17 : (0 <= ((end_ + 1 ) % ( n ) ))) (PreH18 : (((end_ + 1 ) % ( n ) ) < n)) (PreH19 : ((@Forall Z) (Z.le (1)) labels )) (PreH20 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH21 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH22 : (NecklaceSolved labels n table length start )) (PreH23 : (NecklaceSplitPrefix labels n start end_ split best )) (PreH24 : ((length < n) -> (answer = 0))) (PreH25 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  (IntArray2.full energy 200 200 ((@replace_Znth (@list Z)) (start) (((@replace_Znth Z) (end_) (best) ((Znth start table inhabitant)))) (table)) )
  **  (IntArray.full heads n labels )
|--
  EX (table_2: (@list (@list Z))) ,
  “ (4 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (2 <= length) ”
  &&  “ (length <= n) ”
  &&  “ (0 <= (start + 1 )) ”
  &&  “ (((start + 1 ) + length ) <= ((2 * n ) + 1 )) ”
  &&  “ ((@Forall Z) (Z.le (1)) labels ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) labels ) ”
  &&  “ forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000)) ”
  &&  “ (NecklaceSolved labels n table_2 length (start + 1 ) ) ”
  &&  “ ((length < n) -> (answer = 0)) ”
  &&  “ ((length = n) -> (NecklaceRingPrefix labels n (start + 1 ) answer )) ”
  &&  (IntArray.full heads n labels )
  **  (IntArray2.full energy 200 200 table_2 )
) \/
(
forall (labels: (@list Z)) (n: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (end_: Z) (split: Z) (best: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (best <= answer)) (PreH2 : (length = n)) (PreH3 : (split >= end_)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (2 <= length)) (PreH7 : (length <= n)) (PreH8 : (0 <= start)) (PreH9 : (end_ = ((start + length ) - 1 ))) (PreH10 : (end_ < (2 * n ))) (PreH11 : (start <= split)) (PreH12 : (split <= end_)) (PreH13 : (0 <= (start % ( n ) ))) (PreH14 : ((start % ( n ) ) < n)) (PreH15 : (0 <= ((split + 1 ) % ( n ) ))) (PreH16 : (((split + 1 ) % ( n ) ) < n)) (PreH17 : (0 <= ((end_ + 1 ) % ( n ) ))) (PreH18 : (((end_ + 1 ) % ( n ) ) < n)) (PreH19 : ((@Forall Z) (Z.le (1)) labels )) (PreH20 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH21 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH22 : (NecklaceSolved labels n table length start )) (PreH23 : (NecklaceSplitPrefix labels n start end_ split best )) (PreH24 : ((length < n) -> (answer = 0))) (PreH25 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  TT && emp 
|--
  “ ((n = n) -> (NecklaceRingPrefix labels n (start + 1 ) answer )) ”
  &&  “ (NecklaceSolved labels n ((@replace_Znth (@list Z)) (start) (((@replace_Znth Z) (((start + length ) - 1 )) (best) ((Znth start table inhabitant)))) (table)) n (start + 1 ) ) ”
  &&  emp
).

Definition max_necklace_energy_entail_wit_7_3_split_goal_1 :=
forall (labels: (@list Z)) (n: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (end_: Z) (split: Z) (best: Z) (answer: Z)  (PreH1 : (best <= answer)) (PreH2 : (length = n)) (PreH3 : (split >= end_)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (2 <= length)) (PreH7 : (length <= n)) (PreH8 : (0 <= start)) (PreH9 : (end_ = ((start + length ) - 1 ))) (PreH10 : (end_ < (2 * n ))) (PreH11 : (start <= split)) (PreH12 : (split <= end_)) (PreH13 : (0 <= (start % ( n ) ))) (PreH14 : ((start % ( n ) ) < n)) (PreH15 : (0 <= ((split + 1 ) % ( n ) ))) (PreH16 : (((split + 1 ) % ( n ) ) < n)) (PreH17 : (0 <= ((end_ + 1 ) % ( n ) ))) (PreH18 : (((end_ + 1 ) % ( n ) ) < n)) (PreH19 : ((@Forall Z) (Z.le (1)) labels )) (PreH20 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH21 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH22 : (NecklaceSolved labels n table length start )) (PreH23 : (NecklaceSplitPrefix labels n start end_ split best )) (PreH24 : ((length < n) -> (answer = 0))) (PreH25 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  ((n = n) -> (NecklaceRingPrefix labels n (start + 1 ) answer ))
.

Definition max_necklace_energy_entail_wit_7_3_split_goal_2 :=
forall (labels: (@list Z)) (n: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (end_: Z) (split: Z) (best: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (best <= answer)) (PreH2 : (length = n)) (PreH3 : (split >= end_)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (2 <= length)) (PreH7 : (length <= n)) (PreH8 : (0 <= start)) (PreH9 : (end_ = ((start + length ) - 1 ))) (PreH10 : (end_ < (2 * n ))) (PreH11 : (start <= split)) (PreH12 : (split <= end_)) (PreH13 : (0 <= (start % ( n ) ))) (PreH14 : ((start % ( n ) ) < n)) (PreH15 : (0 <= ((split + 1 ) % ( n ) ))) (PreH16 : (((split + 1 ) % ( n ) ) < n)) (PreH17 : (0 <= ((end_ + 1 ) % ( n ) ))) (PreH18 : (((end_ + 1 ) % ( n ) ) < n)) (PreH19 : ((@Forall Z) (Z.le (1)) labels )) (PreH20 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH21 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH22 : (NecklaceSolved labels n table length start )) (PreH23 : (NecklaceSplitPrefix labels n start end_ split best )) (PreH24 : ((length < n) -> (answer = 0))) (PreH25 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  (NecklaceSolved labels n ((@replace_Znth (@list Z)) (start) (((@replace_Znth Z) (((start + length ) - 1 )) (best) ((Znth start table inhabitant)))) (table)) n (start + 1 ) )
.

Definition max_necklace_energy_entail_wit_8 :=
(
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (answer: Z)  (PreH1 : ((start + length ) > (2 * n ))) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (2 <= length)) (PreH5 : (length <= n)) (PreH6 : (0 <= start)) (PreH7 : ((start + length ) <= ((2 * n ) + 1 ))) (PreH8 : ((@Forall Z) (Z.le (1)) labels )) (PreH9 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH10 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH11 : (NecklaceSolved labels n table length start )) (PreH12 : ((length < n) -> (answer = 0))) (PreH13 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  (IntArray.full heads n labels )
  **  (IntArray2.full energy 200 200 table )
|--
  EX (table_2: (@list (@list Z))) ,
  “ (4 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (2 <= (length + 1 )) ”
  &&  “ ((length + 1 ) <= (n + 1 )) ”
  &&  “ ((@Forall Z) (Z.le (1)) labels ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) labels ) ”
  &&  “ forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000)) ”
  &&  “ (NecklaceSolved labels n table_2 (length + 1 ) 0 ) ”
  &&  “ (((length + 1 ) <= n) -> (answer = 0)) ”
  &&  “ (((length + 1 ) = (n + 1 )) -> (NecklaceAnswer labels n answer )) ”
  &&  (IntArray.full heads n labels )
  **  (IntArray2.full energy 200 200 table_2 )
) \/
(
forall (labels: (@list Z)) (n: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (answer: Z)  (PreH1 : ((start + length ) > (2 * n ))) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (2 <= length)) (PreH5 : (length <= n)) (PreH6 : (0 <= start)) (PreH7 : ((start + length ) <= ((2 * n ) + 1 ))) (PreH8 : ((@Forall Z) (Z.le (1)) labels )) (PreH9 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH10 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH11 : (NecklaceSolved labels n table length start )) (PreH12 : ((length < n) -> (answer = 0))) (PreH13 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  TT && emp 
|--
  “ (((length + 1 ) = (n + 1 )) -> (NecklaceAnswer labels n answer )) ”
  &&  “ (NecklaceSolved labels n table (length + 1 ) 0 ) ”
  &&  emp
).

Definition max_necklace_energy_entail_wit_8_split_goal_1 :=
forall (labels: (@list Z)) (n: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (answer: Z)  (PreH1 : ((start + length ) > (2 * n ))) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (2 <= length)) (PreH5 : (length <= n)) (PreH6 : (0 <= start)) (PreH7 : ((start + length ) <= ((2 * n ) + 1 ))) (PreH8 : ((@Forall Z) (Z.le (1)) labels )) (PreH9 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH10 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH11 : (NecklaceSolved labels n table length start )) (PreH12 : ((length < n) -> (answer = 0))) (PreH13 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  (((length + 1 ) = (n + 1 )) -> (NecklaceAnswer labels n answer ))
.

Definition max_necklace_energy_entail_wit_8_split_goal_2 :=
forall (labels: (@list Z)) (n: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (answer: Z)  (PreH1 : ((start + length ) > (2 * n ))) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (2 <= length)) (PreH5 : (length <= n)) (PreH6 : (0 <= start)) (PreH7 : ((start + length ) <= ((2 * n ) + 1 ))) (PreH8 : ((@Forall Z) (Z.le (1)) labels )) (PreH9 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH10 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH11 : (NecklaceSolved labels n table length start )) (PreH12 : ((length < n) -> (answer = 0))) (PreH13 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  (NecklaceSolved labels n table (length + 1 ) 0 )
.

Definition max_necklace_energy_return_wit_1 :=
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (length: Z) (answer: Z)  (PreH1 : (length > n)) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (2 <= length)) (PreH5 : (length <= (n + 1 ))) (PreH6 : ((@Forall Z) (Z.le (1)) labels )) (PreH7 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH8 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH9 : (NecklaceSolved labels n table length 0 )) (PreH10 : ((length <= n) -> (answer = 0))) (PreH11 : ((length = (n + 1 )) -> (NecklaceAnswer labels n answer ))),
  (IntArray.full heads n labels )
  **  (IntArray2.full energy 200 200 table )
|--
  EX (final: (@list (@list Z))) ,
  “ (NecklaceAnswer labels n answer ) ”
  &&  (IntArray.full heads n labels )
  **  (IntArray2.full energy 200 200 final )
.

Definition max_necklace_energy_partial_solve_wit_1 :=
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (start: Z)  `(Inhabited (@list Z)) (PreH1 : (start < (2 * n ))) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= start)) (PreH5 : (start <= (2 * n ))) (PreH6 : ((@Forall Z) (Z.le (1)) labels )) (PreH7 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH8 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH9 : (NecklaceSolved labels n table 1 start )),
  (IntArray.full heads n labels )
  **  (IntArray2.full energy 200 200 table )
|--
  “ (start < (2 * n )) ”
  &&  “ (4 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= start) ”
  &&  “ (start <= (2 * n )) ”
  &&  “ ((@Forall Z) (Z.le (1)) labels ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) labels ) ”
  &&  “ forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000)) ”
  &&  “ (NecklaceSolved labels n table 1 start ) ”
  &&  ((((energy + (start * (200 * sizeof(INT)))) + (start * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i (energy + (start * (200 * sizeof(INT)))) start 0 200 (Znth start table inhabitant) )
  **  (IntArray2.missing_i energy start 0 200 200 table )
  **  (IntArray.full heads n labels )
.

Definition max_necklace_energy_partial_solve_wit_2 :=
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (end_: Z) (split: Z) (best: Z) (answer: Z)  (PreH1 : (split < end_)) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (2 <= length)) (PreH5 : (length <= n)) (PreH6 : (0 <= start)) (PreH7 : (end_ = ((start + length ) - 1 ))) (PreH8 : (end_ < (2 * n ))) (PreH9 : (start <= split)) (PreH10 : (split <= end_)) (PreH11 : (0 <= (start % ( n ) ))) (PreH12 : ((start % ( n ) ) < n)) (PreH13 : (0 <= ((split + 1 ) % ( n ) ))) (PreH14 : (((split + 1 ) % ( n ) ) < n)) (PreH15 : (0 <= ((end_ + 1 ) % ( n ) ))) (PreH16 : (((end_ + 1 ) % ( n ) ) < n)) (PreH17 : ((@Forall Z) (Z.le (1)) labels )) (PreH18 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH19 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH20 : (NecklaceSolved labels n table length start )) (PreH21 : (NecklaceSplitPrefix labels n start end_ split best )) (PreH22 : ((length < n) -> (answer = 0))) (PreH23 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  (IntArray.full heads n labels )
  **  (IntArray2.full energy 200 200 table )
|--
  “ (split < end_) ”
  &&  “ (4 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (2 <= length) ”
  &&  “ (length <= n) ”
  &&  “ (0 <= start) ”
  &&  “ (end_ = ((start + length ) - 1 )) ”
  &&  “ (end_ < (2 * n )) ”
  &&  “ (start <= split) ”
  &&  “ (split <= end_) ”
  &&  “ (0 <= (start % ( n ) )) ”
  &&  “ ((start % ( n ) ) < n) ”
  &&  “ (0 <= ((split + 1 ) % ( n ) )) ”
  &&  “ (((split + 1 ) % ( n ) ) < n) ”
  &&  “ (0 <= ((end_ + 1 ) % ( n ) )) ”
  &&  “ (((end_ + 1 ) % ( n ) ) < n) ”
  &&  “ ((@Forall Z) (Z.le (1)) labels ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) labels ) ”
  &&  “ forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000)) ”
  &&  “ (NecklaceSolved labels n table length start ) ”
  &&  “ (NecklaceSplitPrefix labels n start end_ split best ) ”
  &&  “ ((length < n) -> (answer = 0)) ”
  &&  “ ((length = n) -> (NecklaceRingPrefix labels n start answer )) ”
  &&  (((heads + ((start % ( n ) ) * sizeof(INT)))) # Int  |-> (Znth (start % ( n ) ) labels 0))
  **  (IntArray.missing_i heads (start % ( n ) ) 0 n labels )
  **  (IntArray2.full energy 200 200 table )
.

Definition max_necklace_energy_partial_solve_wit_3 :=
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (end_: Z) (split: Z) (best: Z) (answer: Z)  (PreH1 : (split < end_)) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (2 <= length)) (PreH5 : (length <= n)) (PreH6 : (0 <= start)) (PreH7 : (end_ = ((start + length ) - 1 ))) (PreH8 : (end_ < (2 * n ))) (PreH9 : (start <= split)) (PreH10 : (split <= end_)) (PreH11 : (0 <= (start % ( n ) ))) (PreH12 : ((start % ( n ) ) < n)) (PreH13 : (0 <= ((split + 1 ) % ( n ) ))) (PreH14 : (((split + 1 ) % ( n ) ) < n)) (PreH15 : (0 <= ((end_ + 1 ) % ( n ) ))) (PreH16 : (((end_ + 1 ) % ( n ) ) < n)) (PreH17 : ((@Forall Z) (Z.le (1)) labels )) (PreH18 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH19 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH20 : (NecklaceSolved labels n table length start )) (PreH21 : (NecklaceSplitPrefix labels n start end_ split best )) (PreH22 : ((length < n) -> (answer = 0))) (PreH23 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  (IntArray.full heads n labels )
  **  (IntArray2.full energy 200 200 table )
|--
  “ (split < end_) ”
  &&  “ (4 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (2 <= length) ”
  &&  “ (length <= n) ”
  &&  “ (0 <= start) ”
  &&  “ (end_ = ((start + length ) - 1 )) ”
  &&  “ (end_ < (2 * n )) ”
  &&  “ (start <= split) ”
  &&  “ (split <= end_) ”
  &&  “ (0 <= (start % ( n ) )) ”
  &&  “ ((start % ( n ) ) < n) ”
  &&  “ (0 <= ((split + 1 ) % ( n ) )) ”
  &&  “ (((split + 1 ) % ( n ) ) < n) ”
  &&  “ (0 <= ((end_ + 1 ) % ( n ) )) ”
  &&  “ (((end_ + 1 ) % ( n ) ) < n) ”
  &&  “ ((@Forall Z) (Z.le (1)) labels ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) labels ) ”
  &&  “ forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000)) ”
  &&  “ (NecklaceSolved labels n table length start ) ”
  &&  “ (NecklaceSplitPrefix labels n start end_ split best ) ”
  &&  “ ((length < n) -> (answer = 0)) ”
  &&  “ ((length = n) -> (NecklaceRingPrefix labels n start answer )) ”
  &&  (((heads + (((split + 1 ) % ( n ) ) * sizeof(INT)))) # Int  |-> (Znth ((split + 1 ) % ( n ) ) labels 0))
  **  (IntArray.missing_i heads ((split + 1 ) % ( n ) ) 0 n labels )
  **  (IntArray2.full energy 200 200 table )
.

Definition max_necklace_energy_partial_solve_wit_4 :=
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (end_: Z) (split: Z) (best: Z) (answer: Z)  (PreH1 : (split < end_)) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (2 <= length)) (PreH5 : (length <= n)) (PreH6 : (0 <= start)) (PreH7 : (end_ = ((start + length ) - 1 ))) (PreH8 : (end_ < (2 * n ))) (PreH9 : (start <= split)) (PreH10 : (split <= end_)) (PreH11 : (0 <= (start % ( n ) ))) (PreH12 : ((start % ( n ) ) < n)) (PreH13 : (0 <= ((split + 1 ) % ( n ) ))) (PreH14 : (((split + 1 ) % ( n ) ) < n)) (PreH15 : (0 <= ((end_ + 1 ) % ( n ) ))) (PreH16 : (((end_ + 1 ) % ( n ) ) < n)) (PreH17 : ((@Forall Z) (Z.le (1)) labels )) (PreH18 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH19 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH20 : (NecklaceSolved labels n table length start )) (PreH21 : (NecklaceSplitPrefix labels n start end_ split best )) (PreH22 : ((length < n) -> (answer = 0))) (PreH23 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  (IntArray.full heads n labels )
  **  (IntArray2.full energy 200 200 table )
|--
  “ (split < end_) ”
  &&  “ (4 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (2 <= length) ”
  &&  “ (length <= n) ”
  &&  “ (0 <= start) ”
  &&  “ (end_ = ((start + length ) - 1 )) ”
  &&  “ (end_ < (2 * n )) ”
  &&  “ (start <= split) ”
  &&  “ (split <= end_) ”
  &&  “ (0 <= (start % ( n ) )) ”
  &&  “ ((start % ( n ) ) < n) ”
  &&  “ (0 <= ((split + 1 ) % ( n ) )) ”
  &&  “ (((split + 1 ) % ( n ) ) < n) ”
  &&  “ (0 <= ((end_ + 1 ) % ( n ) )) ”
  &&  “ (((end_ + 1 ) % ( n ) ) < n) ”
  &&  “ ((@Forall Z) (Z.le (1)) labels ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) labels ) ”
  &&  “ forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000)) ”
  &&  “ (NecklaceSolved labels n table length start ) ”
  &&  “ (NecklaceSplitPrefix labels n start end_ split best ) ”
  &&  “ ((length < n) -> (answer = 0)) ”
  &&  “ ((length = n) -> (NecklaceRingPrefix labels n start answer )) ”
  &&  (((heads + (((end_ + 1 ) % ( n ) ) * sizeof(INT)))) # Int  |-> (Znth ((end_ + 1 ) % ( n ) ) labels 0))
  **  (IntArray.missing_i heads ((end_ + 1 ) % ( n ) ) 0 n labels )
  **  (IntArray2.full energy 200 200 table )
.

Definition max_necklace_energy_partial_solve_wit_5 :=
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (end_: Z) (split: Z) (best: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (split < end_)) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (2 <= length)) (PreH5 : (length <= n)) (PreH6 : (0 <= start)) (PreH7 : (end_ = ((start + length ) - 1 ))) (PreH8 : (end_ < (2 * n ))) (PreH9 : (start <= split)) (PreH10 : (split <= end_)) (PreH11 : (0 <= (start % ( n ) ))) (PreH12 : ((start % ( n ) ) < n)) (PreH13 : (0 <= ((split + 1 ) % ( n ) ))) (PreH14 : (((split + 1 ) % ( n ) ) < n)) (PreH15 : (0 <= ((end_ + 1 ) % ( n ) ))) (PreH16 : (((end_ + 1 ) % ( n ) ) < n)) (PreH17 : ((@Forall Z) (Z.le (1)) labels )) (PreH18 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH19 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH20 : (NecklaceSolved labels n table length start )) (PreH21 : (NecklaceSplitPrefix labels n start end_ split best )) (PreH22 : ((length < n) -> (answer = 0))) (PreH23 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  (IntArray.full heads n labels )
  **  (IntArray2.full energy 200 200 table )
|--
  “ (split < end_) ”
  &&  “ (4 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (2 <= length) ”
  &&  “ (length <= n) ”
  &&  “ (0 <= start) ”
  &&  “ (end_ = ((start + length ) - 1 )) ”
  &&  “ (end_ < (2 * n )) ”
  &&  “ (start <= split) ”
  &&  “ (split <= end_) ”
  &&  “ (0 <= (start % ( n ) )) ”
  &&  “ ((start % ( n ) ) < n) ”
  &&  “ (0 <= ((split + 1 ) % ( n ) )) ”
  &&  “ (((split + 1 ) % ( n ) ) < n) ”
  &&  “ (0 <= ((end_ + 1 ) % ( n ) )) ”
  &&  “ (((end_ + 1 ) % ( n ) ) < n) ”
  &&  “ ((@Forall Z) (Z.le (1)) labels ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) labels ) ”
  &&  “ forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000)) ”
  &&  “ (NecklaceSolved labels n table length start ) ”
  &&  “ (NecklaceSplitPrefix labels n start end_ split best ) ”
  &&  “ ((length < n) -> (answer = 0)) ”
  &&  “ ((length = n) -> (NecklaceRingPrefix labels n start answer )) ”
  &&  ((((energy + (start * (200 * sizeof(INT)))) + (split * sizeof(INT)))) # Int  |-> ((@Znth Z) (split) ((Znth start table inhabitant)) (0)))
  **  (IntArray.missing_i (energy + (start * (200 * sizeof(INT)))) split 0 200 (Znth start table inhabitant) )
  **  (IntArray2.missing_i energy start 0 200 200 table )
  **  (IntArray.full heads n labels )
.

Definition max_necklace_energy_partial_solve_wit_6 :=
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (end_: Z) (split: Z) (best: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (split < end_)) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (2 <= length)) (PreH5 : (length <= n)) (PreH6 : (0 <= start)) (PreH7 : (end_ = ((start + length ) - 1 ))) (PreH8 : (end_ < (2 * n ))) (PreH9 : (start <= split)) (PreH10 : (split <= end_)) (PreH11 : (0 <= (start % ( n ) ))) (PreH12 : ((start % ( n ) ) < n)) (PreH13 : (0 <= ((split + 1 ) % ( n ) ))) (PreH14 : (((split + 1 ) % ( n ) ) < n)) (PreH15 : (0 <= ((end_ + 1 ) % ( n ) ))) (PreH16 : (((end_ + 1 ) % ( n ) ) < n)) (PreH17 : ((@Forall Z) (Z.le (1)) labels )) (PreH18 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH19 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH20 : (NecklaceSolved labels n table length start )) (PreH21 : (NecklaceSplitPrefix labels n start end_ split best )) (PreH22 : ((length < n) -> (answer = 0))) (PreH23 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  (IntArray2.full energy 200 200 table )
  **  (IntArray.full heads n labels )
|--
  “ (split < end_) ”
  &&  “ (4 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (2 <= length) ”
  &&  “ (length <= n) ”
  &&  “ (0 <= start) ”
  &&  “ (end_ = ((start + length ) - 1 )) ”
  &&  “ (end_ < (2 * n )) ”
  &&  “ (start <= split) ”
  &&  “ (split <= end_) ”
  &&  “ (0 <= (start % ( n ) )) ”
  &&  “ ((start % ( n ) ) < n) ”
  &&  “ (0 <= ((split + 1 ) % ( n ) )) ”
  &&  “ (((split + 1 ) % ( n ) ) < n) ”
  &&  “ (0 <= ((end_ + 1 ) % ( n ) )) ”
  &&  “ (((end_ + 1 ) % ( n ) ) < n) ”
  &&  “ ((@Forall Z) (Z.le (1)) labels ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) labels ) ”
  &&  “ forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000)) ”
  &&  “ (NecklaceSolved labels n table length start ) ”
  &&  “ (NecklaceSplitPrefix labels n start end_ split best ) ”
  &&  “ ((length < n) -> (answer = 0)) ”
  &&  “ ((length = n) -> (NecklaceRingPrefix labels n start answer )) ”
  &&  ((((energy + ((split + 1 ) * (200 * sizeof(INT)))) + (end_ * sizeof(INT)))) # Int  |-> ((@Znth Z) (end_) ((Znth (split + 1 ) table inhabitant)) (0)))
  **  (IntArray.missing_i (energy + ((split + 1 ) * (200 * sizeof(INT)))) end_ 0 200 (Znth (split + 1 ) table inhabitant) )
  **  (IntArray2.missing_i energy (split + 1 ) 0 200 200 table )
  **  (IntArray.full heads n labels )
.

Definition max_necklace_energy_partial_solve_wit_7 :=
forall (labels: (@list Z)) (n: Z) (heads: Z) (energy: Z) (table: (@list (@list Z))) (length: Z) (start: Z) (end_: Z) (split: Z) (best: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (split >= end_)) (PreH2 : (4 <= n)) (PreH3 : (n <= 100)) (PreH4 : (2 <= length)) (PreH5 : (length <= n)) (PreH6 : (0 <= start)) (PreH7 : (end_ = ((start + length ) - 1 ))) (PreH8 : (end_ < (2 * n ))) (PreH9 : (start <= split)) (PreH10 : (split <= end_)) (PreH11 : (0 <= (start % ( n ) ))) (PreH12 : ((start % ( n ) ) < n)) (PreH13 : (0 <= ((split + 1 ) % ( n ) ))) (PreH14 : (((split + 1 ) % ( n ) ) < n)) (PreH15 : (0 <= ((end_ + 1 ) % ( n ) ))) (PreH16 : (((end_ + 1 ) % ( n ) ) < n)) (PreH17 : ((@Forall Z) (Z.le (1)) labels )) (PreH18 : ((@Forall Z) (Z.ge (1000)) labels )) (PreH19 : forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000))) (PreH20 : (NecklaceSolved labels n table length start )) (PreH21 : (NecklaceSplitPrefix labels n start end_ split best )) (PreH22 : ((length < n) -> (answer = 0))) (PreH23 : ((length = n) -> (NecklaceRingPrefix labels n start answer ))),
  (IntArray.full heads n labels )
  **  (IntArray2.full energy 200 200 table )
|--
  “ (split >= end_) ”
  &&  “ (4 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (2 <= length) ”
  &&  “ (length <= n) ”
  &&  “ (0 <= start) ”
  &&  “ (end_ = ((start + length ) - 1 )) ”
  &&  “ (end_ < (2 * n )) ”
  &&  “ (start <= split) ”
  &&  “ (split <= end_) ”
  &&  “ (0 <= (start % ( n ) )) ”
  &&  “ ((start % ( n ) ) < n) ”
  &&  “ (0 <= ((split + 1 ) % ( n ) )) ”
  &&  “ (((split + 1 ) % ( n ) ) < n) ”
  &&  “ (0 <= ((end_ + 1 ) % ( n ) )) ”
  &&  “ (((end_ + 1 ) % ( n ) ) < n) ”
  &&  “ ((@Forall Z) (Z.le (1)) labels ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) labels ) ”
  &&  “ forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000)) ”
  &&  “ (NecklaceSolved labels n table length start ) ”
  &&  “ (NecklaceSplitPrefix labels n start end_ split best ) ”
  &&  “ ((length < n) -> (answer = 0)) ”
  &&  “ ((length = n) -> (NecklaceRingPrefix labels n start answer )) ”
  &&  ((((energy + (start * (200 * sizeof(INT)))) + (end_ * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i (energy + (start * (200 * sizeof(INT)))) end_ 0 200 (Znth start table inhabitant) )
  **  (IntArray2.missing_i energy start 0 200 200 table )
  **  (IntArray.full heads n labels )
.

Module Type VC_Correct.

Include array2_Strategy_Correct.

Axiom proof_of_max_necklace_energy_safety_wit_1 : max_necklace_energy_safety_wit_1.
Axiom proof_of_max_necklace_energy_safety_wit_2 : max_necklace_energy_safety_wit_2.
Axiom proof_of_max_necklace_energy_safety_wit_3 : max_necklace_energy_safety_wit_3.
Axiom proof_of_max_necklace_energy_safety_wit_4 : max_necklace_energy_safety_wit_4.
Axiom proof_of_max_necklace_energy_safety_wit_5 : max_necklace_energy_safety_wit_5.
Axiom proof_of_max_necklace_energy_safety_wit_6 : max_necklace_energy_safety_wit_6.
Axiom proof_of_max_necklace_energy_safety_wit_7 : max_necklace_energy_safety_wit_7.
Axiom proof_of_max_necklace_energy_safety_wit_8 : max_necklace_energy_safety_wit_8.
Axiom proof_of_max_necklace_energy_safety_wit_9 : max_necklace_energy_safety_wit_9.
Axiom proof_of_max_necklace_energy_safety_wit_10 : max_necklace_energy_safety_wit_10.
Axiom proof_of_max_necklace_energy_safety_wit_11 : max_necklace_energy_safety_wit_11.
Axiom proof_of_max_necklace_energy_safety_wit_12 : max_necklace_energy_safety_wit_12.
Axiom proof_of_max_necklace_energy_safety_wit_13 : max_necklace_energy_safety_wit_13.
Axiom proof_of_max_necklace_energy_safety_wit_14 : max_necklace_energy_safety_wit_14.
Axiom proof_of_max_necklace_energy_safety_wit_15 : max_necklace_energy_safety_wit_15.
Axiom proof_of_max_necklace_energy_safety_wit_16 : max_necklace_energy_safety_wit_16.
Axiom proof_of_max_necklace_energy_safety_wit_17 : max_necklace_energy_safety_wit_17.
Axiom proof_of_max_necklace_energy_safety_wit_18 : max_necklace_energy_safety_wit_18.
Axiom proof_of_max_necklace_energy_safety_wit_19 : max_necklace_energy_safety_wit_19.
Axiom proof_of_max_necklace_energy_safety_wit_20 : max_necklace_energy_safety_wit_20.
Axiom proof_of_max_necklace_energy_safety_wit_21 : max_necklace_energy_safety_wit_21.
Axiom proof_of_max_necklace_energy_safety_wit_22 : max_necklace_energy_safety_wit_22.
Axiom proof_of_max_necklace_energy_safety_wit_23 : max_necklace_energy_safety_wit_23.
Axiom proof_of_max_necklace_energy_safety_wit_24 : max_necklace_energy_safety_wit_24.
Axiom proof_of_max_necklace_energy_safety_wit_25 : max_necklace_energy_safety_wit_25.
Axiom proof_of_max_necklace_energy_safety_wit_26 : max_necklace_energy_safety_wit_26.
Axiom proof_of_max_necklace_energy_safety_wit_27 : max_necklace_energy_safety_wit_27.
Axiom proof_of_max_necklace_energy_safety_wit_28 : max_necklace_energy_safety_wit_28.
Axiom proof_of_max_necklace_energy_safety_wit_29 : max_necklace_energy_safety_wit_29.
Axiom proof_of_max_necklace_energy_safety_wit_30 : max_necklace_energy_safety_wit_30.
Axiom proof_of_max_necklace_energy_safety_wit_31 : max_necklace_energy_safety_wit_31.
Axiom proof_of_max_necklace_energy_safety_wit_32 : max_necklace_energy_safety_wit_32.
Axiom proof_of_max_necklace_energy_safety_wit_33 : max_necklace_energy_safety_wit_33.
Axiom proof_of_max_necklace_energy_safety_wit_34 : max_necklace_energy_safety_wit_34.
Axiom proof_of_max_necklace_energy_safety_wit_35 : max_necklace_energy_safety_wit_35.
Axiom proof_of_max_necklace_energy_safety_wit_36 : max_necklace_energy_safety_wit_36.
Axiom proof_of_max_necklace_energy_safety_wit_37 : max_necklace_energy_safety_wit_37.
Axiom proof_of_max_necklace_energy_safety_wit_38 : max_necklace_energy_safety_wit_38.
Axiom proof_of_max_necklace_energy_safety_wit_39 : max_necklace_energy_safety_wit_39.
Axiom proof_of_max_necklace_energy_safety_wit_40 : max_necklace_energy_safety_wit_40.
Axiom proof_of_max_necklace_energy_safety_wit_41 : max_necklace_energy_safety_wit_41.
Axiom proof_of_max_necklace_energy_entail_wit_1 : max_necklace_energy_entail_wit_1.
Axiom proof_of_max_necklace_energy_entail_wit_2 : max_necklace_energy_entail_wit_2.
Axiom proof_of_max_necklace_energy_entail_wit_3 : max_necklace_energy_entail_wit_3.
Axiom proof_of_max_necklace_energy_entail_wit_4 : max_necklace_energy_entail_wit_4.
Axiom proof_of_max_necklace_energy_entail_wit_5 : max_necklace_energy_entail_wit_5.
Axiom proof_of_max_necklace_energy_entail_wit_6_1 : max_necklace_energy_entail_wit_6_1.
Axiom proof_of_max_necklace_energy_entail_wit_6_2 : max_necklace_energy_entail_wit_6_2.
Axiom proof_of_max_necklace_energy_entail_wit_7_1 : max_necklace_energy_entail_wit_7_1.
Axiom proof_of_max_necklace_energy_entail_wit_7_2 : max_necklace_energy_entail_wit_7_2.
Axiom proof_of_max_necklace_energy_entail_wit_7_3 : max_necklace_energy_entail_wit_7_3.
Axiom proof_of_max_necklace_energy_entail_wit_8 : max_necklace_energy_entail_wit_8.
Axiom proof_of_max_necklace_energy_return_wit_1 : max_necklace_energy_return_wit_1.
Axiom proof_of_max_necklace_energy_partial_solve_wit_1 : max_necklace_energy_partial_solve_wit_1.
Axiom proof_of_max_necklace_energy_partial_solve_wit_2 : max_necklace_energy_partial_solve_wit_2.
Axiom proof_of_max_necklace_energy_partial_solve_wit_3 : max_necklace_energy_partial_solve_wit_3.
Axiom proof_of_max_necklace_energy_partial_solve_wit_4 : max_necklace_energy_partial_solve_wit_4.
Axiom proof_of_max_necklace_energy_partial_solve_wit_5 : max_necklace_energy_partial_solve_wit_5.
Axiom proof_of_max_necklace_energy_partial_solve_wit_6 : max_necklace_energy_partial_solve_wit_6.
Axiom proof_of_max_necklace_energy_partial_solve_wit_7 : max_necklace_energy_partial_solve_wit_7.

End VC_Correct.
