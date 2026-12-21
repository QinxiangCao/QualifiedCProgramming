From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2006.P1064 Require Import P1064_c_program.
From SimpleC.Verification Require Import array2_strategy_goal.
From SimpleC.Verification Require Import array2_strategy_proof.
From SimpleC.EE.LLM_bench.NOIP.y2006.P1064 Require Import P1064_c_program_spec.
Import P1064_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2006.P1064.P1064_lib.
Local Open Scope sac_scope.

(*----- Function maximize_shopping_value -----*)

Definition maximize_shopping_value_safety_wit_1 :=
forall (data: (@list (@list Z))) (table: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= budget)) (PreH2 : (budget <= 32000)) (PreH3 : (1 <= item_count)) (PreH4 : (item_count <= 60)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH6 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))),
  ((( &( "capacity" ) )) # Int  |->_)
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ ((budget <> (INT_MIN)) \/ (10 <> (-1))) ”
  &&  “ (10 <> 0) ”
.

Definition maximize_shopping_value_safety_wit_2 :=
forall (data: (@list (@list Z))) (table: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= budget)) (PreH2 : (budget <= 32000)) (PreH3 : (1 <= item_count)) (PreH4 : (item_count <= 60)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH6 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))),
  ((( &( "capacity" ) )) # Int  |->_)
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (10 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10) ”
.

Definition maximize_shopping_value_safety_wit_3 :=
forall (data: (@list (@list Z))) (table: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= budget)) (PreH2 : (budget <= 32000)) (PreH3 : (1 <= item_count)) (PreH4 : (item_count <= 60)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH6 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))),
  ((( &( "money" ) )) # Int  |->_)
  **  ((( &( "capacity" ) )) # Int  |-> (budget ÷ 10 ))
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maximize_shopping_value_safety_wit_4 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (money: Z)  `(Inhabited (@list Z)) (PreH1 : (money <= capacity)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= money)) (PreH12 : (money <= (capacity + 1 ))) (PreH13 : (ShoppingTable data table item_count capacity 0 money )) (PreH14 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= 0)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < 0) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maximize_shopping_value_safety_wit_5 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (money: Z)  `(Inhabited (@list Z)) (PreH1 : (money <= capacity)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= money)) (PreH12 : (money <= (capacity + 1 ))) (PreH13 : (ShoppingTable data table item_count capacity 0 money )) (PreH14 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= 0)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < 0) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maximize_shopping_value_safety_wit_6 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (money: Z)  `(Inhabited (@list Z)) (PreH1 : (money <= capacity)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= money)) (PreH12 : (money <= (capacity + 1 ))) (PreH13 : (ShoppingTable data table item_count capacity 0 money )) (PreH14 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= 0)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < 0) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full dp 61 3201 ((@replace_Znth (@list Z)) (0) (((@replace_Znth Z) (money) (0) ((Znth 0 table inhabitant)))) (table)) )
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  (IntArray2.full items 60 3 data )
|--
  “ ((money + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (money + 1 )) ”
.

Definition maximize_shopping_value_safety_wit_7 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (money: Z)  `(Inhabited (@list Z)) (PreH1 : (money <= capacity)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= money)) (PreH12 : (money <= (capacity + 1 ))) (PreH13 : (ShoppingTable data table item_count capacity 0 money )) (PreH14 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= 0)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < 0) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full dp 61 3201 ((@replace_Znth (@list Z)) (0) (((@replace_Znth Z) (money) (0) ((Znth 0 table inhabitant)))) (table)) )
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  (IntArray2.full items 60 3 data )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maximize_shopping_value_safety_wit_8 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (money: Z)  `(Inhabited (@list Z)) (PreH1 : (money > capacity)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= money)) (PreH12 : (money <= (capacity + 1 ))) (PreH13 : (ShoppingTable data table item_count capacity 0 money )) (PreH14 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= 0)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < 0) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  ((( &( "item" ) )) # Int  |->_)
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maximize_shopping_value_safety_wit_9 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z)  `(Inhabited (@list Z)) (PreH1 : (item < item_count)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item <= item_count)) (PreH13 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH14 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full items 60 3 data )
  **  ((( &( "main_cost" ) )) # Int  |->_)
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  (IntArray2.full dp 61 3201 table )
|--
  “ ((((@Znth Z) (0) ((Znth item data inhabitant)) (0)) <> (INT_MIN)) \/ (10 <> (-1))) ”
  &&  “ (10 <> 0) ”
.

Definition maximize_shopping_value_safety_wit_10 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z)  `(Inhabited (@list Z)) (PreH1 : (item < item_count)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item <= item_count)) (PreH13 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH14 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  ((( &( "main_cost" ) )) # Int  |->_)
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maximize_shopping_value_safety_wit_11 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z)  `(Inhabited (@list Z)) (PreH1 : (item < item_count)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item <= item_count)) (PreH13 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH14 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full items 60 3 data )
  **  ((( &( "main_cost" ) )) # Int  |->_)
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (10 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10) ”
.

Definition maximize_shopping_value_safety_wit_12 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z)  `(Inhabited (@list Z)) (PreH1 : (item < item_count)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item <= item_count)) (PreH13 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH14 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full items 60 3 data )
  **  ((( &( "main_value" ) )) # Int  |->_)
  **  ((( &( "main_cost" ) )) # Int  |-> (((@Znth Z) (0) ((Znth item data inhabitant)) (0)) ÷ 10 ))
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  (IntArray2.full dp 61 3201 table )
|--
  “ ((((@Znth Z) (0) ((Znth item data inhabitant)) (0)) * ((@Znth Z) (1) ((Znth item data inhabitant)) (0)) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((@Znth Z) (0) ((Znth item data inhabitant)) (0)) * ((@Znth Z) (1) ((Znth item data inhabitant)) (0)) )) ”
.

Definition maximize_shopping_value_safety_wit_13 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z)  `(Inhabited (@list Z)) (PreH1 : (item < item_count)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item <= item_count)) (PreH13 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH14 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  ((( &( "main_value" ) )) # Int  |->_)
  **  (IntArray2.full items 60 3 data )
  **  ((( &( "main_cost" ) )) # Int  |-> (((@Znth Z) (0) ((Znth item data inhabitant)) (0)) ÷ 10 ))
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maximize_shopping_value_safety_wit_14 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z)  `(Inhabited (@list Z)) (PreH1 : (item < item_count)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item <= item_count)) (PreH13 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH14 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full items 60 3 data )
  **  ((( &( "main_value" ) )) # Int  |->_)
  **  ((( &( "main_cost" ) )) # Int  |-> (((@Znth Z) (0) ((Znth item data inhabitant)) (0)) ÷ 10 ))
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maximize_shopping_value_safety_wit_15 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z)  `(Inhabited (@list Z)) (PreH1 : (item < item_count)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item <= item_count)) (PreH13 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH14 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  ((( &( "first_cost" ) )) # Int  |->_)
  **  (IntArray2.full items 60 3 data )
  **  ((( &( "main_value" ) )) # Int  |-> (((@Znth Z) (0) ((Znth item data inhabitant)) (0)) * ((@Znth Z) (1) ((Znth item data inhabitant)) (0)) ))
  **  ((( &( "main_cost" ) )) # Int  |-> (((@Znth Z) (0) ((Znth item data inhabitant)) (0)) ÷ 10 ))
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (3201 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3201) ”
.

Definition maximize_shopping_value_safety_wit_16 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z)  `(Inhabited (@list Z)) (PreH1 : (item < item_count)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item <= item_count)) (PreH13 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH14 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  ((( &( "first_value" ) )) # Int  |->_)
  **  ((( &( "first_cost" ) )) # Int  |-> 3201)
  **  (IntArray2.full items 60 3 data )
  **  ((( &( "main_value" ) )) # Int  |-> (((@Znth Z) (0) ((Znth item data inhabitant)) (0)) * ((@Znth Z) (1) ((Znth item data inhabitant)) (0)) ))
  **  ((( &( "main_cost" ) )) # Int  |-> (((@Znth Z) (0) ((Znth item data inhabitant)) (0)) ÷ 10 ))
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maximize_shopping_value_safety_wit_17 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z)  `(Inhabited (@list Z)) (PreH1 : (item < item_count)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item <= item_count)) (PreH13 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH14 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  ((( &( "second_cost" ) )) # Int  |->_)
  **  ((( &( "first_value" ) )) # Int  |-> 0)
  **  ((( &( "first_cost" ) )) # Int  |-> 3201)
  **  (IntArray2.full items 60 3 data )
  **  ((( &( "main_value" ) )) # Int  |-> (((@Znth Z) (0) ((Znth item data inhabitant)) (0)) * ((@Znth Z) (1) ((Znth item data inhabitant)) (0)) ))
  **  ((( &( "main_cost" ) )) # Int  |-> (((@Znth Z) (0) ((Znth item data inhabitant)) (0)) ÷ 10 ))
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (3201 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3201) ”
.

Definition maximize_shopping_value_safety_wit_18 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z)  `(Inhabited (@list Z)) (PreH1 : (item < item_count)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item <= item_count)) (PreH13 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH14 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  ((( &( "second_value" ) )) # Int  |->_)
  **  ((( &( "second_cost" ) )) # Int  |-> 3201)
  **  ((( &( "first_value" ) )) # Int  |-> 0)
  **  ((( &( "first_cost" ) )) # Int  |-> 3201)
  **  (IntArray2.full items 60 3 data )
  **  ((( &( "main_value" ) )) # Int  |-> (((@Znth Z) (0) ((Znth item data inhabitant)) (0)) * ((@Znth Z) (1) ((Znth item data inhabitant)) (0)) ))
  **  ((( &( "main_cost" ) )) # Int  |-> (((@Znth Z) (0) ((Znth item data inhabitant)) (0)) ÷ 10 ))
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maximize_shopping_value_safety_wit_19 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z)  `(Inhabited (@list Z)) (PreH1 : (item < item_count)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item <= item_count)) (PreH13 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH14 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  ((( &( "has_main" ) )) # Int  |->_)
  **  ((( &( "second_value" ) )) # Int  |-> 0)
  **  ((( &( "second_cost" ) )) # Int  |-> 3201)
  **  ((( &( "first_value" ) )) # Int  |-> 0)
  **  ((( &( "first_cost" ) )) # Int  |-> 3201)
  **  (IntArray2.full items 60 3 data )
  **  ((( &( "main_value" ) )) # Int  |-> (((@Znth Z) (0) ((Znth item data inhabitant)) (0)) * ((@Znth Z) (1) ((Znth item data inhabitant)) (0)) ))
  **  ((( &( "main_cost" ) )) # Int  |-> (((@Znth Z) (0) ((Znth item data inhabitant)) (0)) ÷ 10 ))
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition maximize_shopping_value_safety_wit_20 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z)  `(Inhabited (@list Z)) (PreH1 : (item < item_count)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item <= item_count)) (PreH13 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH14 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full items 60 3 data )
  **  ((( &( "has_main" ) )) # Int  |->_)
  **  ((( &( "second_value" ) )) # Int  |-> 0)
  **  ((( &( "second_cost" ) )) # Int  |-> 3201)
  **  ((( &( "first_value" ) )) # Int  |-> 0)
  **  ((( &( "first_cost" ) )) # Int  |-> 3201)
  **  ((( &( "main_value" ) )) # Int  |-> (((@Znth Z) (0) ((Znth item data inhabitant)) (0)) * ((@Znth Z) (1) ((Znth item data inhabitant)) (0)) ))
  **  ((( &( "main_cost" ) )) # Int  |-> (((@Znth Z) (0) ((Znth item data inhabitant)) (0)) ÷ 10 ))
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maximize_shopping_value_safety_wit_21 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (2) ((Znth item data inhabitant)) (0)) = 0)) (PreH2 : (item < item_count)) (PreH3 : (1 <= budget)) (PreH4 : (budget <= 32000)) (PreH5 : (1 <= item_count)) (PreH6 : (item_count <= 60)) (PreH7 : (capacity = (budget ÷ 10 ))) (PreH8 : (0 <= capacity)) (PreH9 : (capacity <= 3200)) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH11 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH12 : (0 <= item)) (PreH13 : (item <= item_count)) (PreH14 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH15 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  ((( &( "attachment" ) )) # Int  |->_)
  **  (IntArray2.full items 60 3 data )
  **  ((( &( "has_main" ) )) # Int  |-> 1)
  **  ((( &( "second_value" ) )) # Int  |-> 0)
  **  ((( &( "second_cost" ) )) # Int  |-> 3201)
  **  ((( &( "first_value" ) )) # Int  |-> 0)
  **  ((( &( "first_cost" ) )) # Int  |-> 3201)
  **  ((( &( "main_value" ) )) # Int  |-> (((@Znth Z) (0) ((Znth item data inhabitant)) (0)) * ((@Znth Z) (1) ((Znth item data inhabitant)) (0)) ))
  **  ((( &( "main_cost" ) )) # Int  |-> (((@Znth Z) (0) ((Znth item data inhabitant)) (0)) ÷ 10 ))
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maximize_shopping_value_safety_wit_22 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (attachment: Z) (has_main: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z)  `(Inhabited (@list Z)) (PreH1 : (attachment < item_count)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item < item_count)) (PreH13 : (0 <= attachment)) (PreH14 : (attachment <= item_count)) (PreH15 : (has_main = 1)) (PreH16 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH17 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH18 : (0 <= main_cost)) (PreH19 : (main_cost <= 1000)) (PreH20 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH21 : (0 <= main_value)) (PreH22 : (main_value <= 50000)) (PreH23 : (0 <= first_cost)) (PreH24 : (first_cost <= 3201)) (PreH25 : (0 <= second_cost)) (PreH26 : (second_cost <= 3201)) (PreH27 : (0 <= first_value)) (PreH28 : (first_value <= 50000)) (PreH29 : (0 <= second_value)) (PreH30 : (second_value <= 50000)) (PreH31 : (ShoppingAttachments data item attachment first_cost first_value second_cost second_value )) (PreH32 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH33 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full items 60 3 data )
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "attachment" ) )) # Int  |-> attachment)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  (IntArray2.full dp 61 3201 table )
|--
  “ ((item + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (item + 1 )) ”
.

Definition maximize_shopping_value_safety_wit_23 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (attachment: Z) (has_main: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z)  `(Inhabited (@list Z)) (PreH1 : (attachment < item_count)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item < item_count)) (PreH13 : (0 <= attachment)) (PreH14 : (attachment <= item_count)) (PreH15 : (has_main = 1)) (PreH16 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH17 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH18 : (0 <= main_cost)) (PreH19 : (main_cost <= 1000)) (PreH20 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH21 : (0 <= main_value)) (PreH22 : (main_value <= 50000)) (PreH23 : (0 <= first_cost)) (PreH24 : (first_cost <= 3201)) (PreH25 : (0 <= second_cost)) (PreH26 : (second_cost <= 3201)) (PreH27 : (0 <= first_value)) (PreH28 : (first_value <= 50000)) (PreH29 : (0 <= second_value)) (PreH30 : (second_value <= 50000)) (PreH31 : (ShoppingAttachments data item attachment first_cost first_value second_cost second_value )) (PreH32 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH33 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "attachment" ) )) # Int  |-> attachment)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition maximize_shopping_value_safety_wit_24 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (attachment: Z) (has_main: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z)  `(Inhabited (@list Z)) (PreH1 : (attachment < item_count)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item < item_count)) (PreH13 : (0 <= attachment)) (PreH14 : (attachment <= item_count)) (PreH15 : (has_main = 1)) (PreH16 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH17 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH18 : (0 <= main_cost)) (PreH19 : (main_cost <= 1000)) (PreH20 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH21 : (0 <= main_value)) (PreH22 : (main_value <= 50000)) (PreH23 : (0 <= first_cost)) (PreH24 : (first_cost <= 3201)) (PreH25 : (0 <= second_cost)) (PreH26 : (second_cost <= 3201)) (PreH27 : (0 <= first_value)) (PreH28 : (first_value <= 50000)) (PreH29 : (0 <= second_value)) (PreH30 : (second_value <= 50000)) (PreH31 : (ShoppingAttachments data item attachment first_cost first_value second_cost second_value )) (PreH32 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH33 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full items 60 3 data )
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "attachment" ) )) # Int  |-> attachment)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maximize_shopping_value_safety_wit_25 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (attachment: Z) (has_main: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (2) ((Znth attachment data inhabitant)) (0)) = (item + 1 ))) (PreH2 : (attachment < item_count)) (PreH3 : (1 <= budget)) (PreH4 : (budget <= 32000)) (PreH5 : (1 <= item_count)) (PreH6 : (item_count <= 60)) (PreH7 : (capacity = (budget ÷ 10 ))) (PreH8 : (0 <= capacity)) (PreH9 : (capacity <= 3200)) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH11 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH12 : (0 <= item)) (PreH13 : (item < item_count)) (PreH14 : (0 <= attachment)) (PreH15 : (attachment <= item_count)) (PreH16 : (has_main = 1)) (PreH17 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH18 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH19 : (0 <= main_cost)) (PreH20 : (main_cost <= 1000)) (PreH21 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH22 : (0 <= main_value)) (PreH23 : (main_value <= 50000)) (PreH24 : (0 <= first_cost)) (PreH25 : (first_cost <= 3201)) (PreH26 : (0 <= second_cost)) (PreH27 : (second_cost <= 3201)) (PreH28 : (0 <= first_value)) (PreH29 : (first_value <= 50000)) (PreH30 : (0 <= second_value)) (PreH31 : (second_value <= 50000)) (PreH32 : (ShoppingAttachments data item attachment first_cost first_value second_cost second_value )) (PreH33 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH34 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full items 60 3 data )
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "attachment" ) )) # Int  |-> attachment)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (3201 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3201) ”
.

Definition maximize_shopping_value_safety_wit_26 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (attachment: Z) (has_main: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z)  `(Inhabited (@list Z)) (PreH1 : (first_cost = 3201)) (PreH2 : (((@Znth Z) (2) ((Znth attachment data inhabitant)) (0)) = (item + 1 ))) (PreH3 : (attachment < item_count)) (PreH4 : (1 <= budget)) (PreH5 : (budget <= 32000)) (PreH6 : (1 <= item_count)) (PreH7 : (item_count <= 60)) (PreH8 : (capacity = (budget ÷ 10 ))) (PreH9 : (0 <= capacity)) (PreH10 : (capacity <= 3200)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH12 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH13 : (0 <= item)) (PreH14 : (item < item_count)) (PreH15 : (0 <= attachment)) (PreH16 : (attachment <= item_count)) (PreH17 : (has_main = 1)) (PreH18 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH19 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH20 : (0 <= main_cost)) (PreH21 : (main_cost <= 1000)) (PreH22 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH23 : (0 <= main_value)) (PreH24 : (main_value <= 50000)) (PreH25 : (0 <= first_cost)) (PreH26 : (first_cost <= 3201)) (PreH27 : (0 <= second_cost)) (PreH28 : (second_cost <= 3201)) (PreH29 : (0 <= first_value)) (PreH30 : (first_value <= 50000)) (PreH31 : (0 <= second_value)) (PreH32 : (second_value <= 50000)) (PreH33 : (ShoppingAttachments data item attachment first_cost first_value second_cost second_value )) (PreH34 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH35 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full items 60 3 data )
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "attachment" ) )) # Int  |-> attachment)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  (IntArray2.full dp 61 3201 table )
|--
  “ ((((@Znth Z) (0) ((Znth attachment data inhabitant)) (0)) <> (INT_MIN)) \/ (10 <> (-1))) ”
  &&  “ (10 <> 0) ”
.

Definition maximize_shopping_value_safety_wit_27 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (attachment: Z) (has_main: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z)  `(Inhabited (@list Z)) (PreH1 : (first_cost = 3201)) (PreH2 : (((@Znth Z) (2) ((Znth attachment data inhabitant)) (0)) = (item + 1 ))) (PreH3 : (attachment < item_count)) (PreH4 : (1 <= budget)) (PreH5 : (budget <= 32000)) (PreH6 : (1 <= item_count)) (PreH7 : (item_count <= 60)) (PreH8 : (capacity = (budget ÷ 10 ))) (PreH9 : (0 <= capacity)) (PreH10 : (capacity <= 3200)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH12 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH13 : (0 <= item)) (PreH14 : (item < item_count)) (PreH15 : (0 <= attachment)) (PreH16 : (attachment <= item_count)) (PreH17 : (has_main = 1)) (PreH18 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH19 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH20 : (0 <= main_cost)) (PreH21 : (main_cost <= 1000)) (PreH22 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH23 : (0 <= main_value)) (PreH24 : (main_value <= 50000)) (PreH25 : (0 <= first_cost)) (PreH26 : (first_cost <= 3201)) (PreH27 : (0 <= second_cost)) (PreH28 : (second_cost <= 3201)) (PreH29 : (0 <= first_value)) (PreH30 : (first_value <= 50000)) (PreH31 : (0 <= second_value)) (PreH32 : (second_value <= 50000)) (PreH33 : (ShoppingAttachments data item attachment first_cost first_value second_cost second_value )) (PreH34 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH35 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full items 60 3 data )
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "attachment" ) )) # Int  |-> attachment)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maximize_shopping_value_safety_wit_28 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (attachment: Z) (has_main: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z)  `(Inhabited (@list Z)) (PreH1 : (first_cost = 3201)) (PreH2 : (((@Znth Z) (2) ((Znth attachment data inhabitant)) (0)) = (item + 1 ))) (PreH3 : (attachment < item_count)) (PreH4 : (1 <= budget)) (PreH5 : (budget <= 32000)) (PreH6 : (1 <= item_count)) (PreH7 : (item_count <= 60)) (PreH8 : (capacity = (budget ÷ 10 ))) (PreH9 : (0 <= capacity)) (PreH10 : (capacity <= 3200)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH12 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH13 : (0 <= item)) (PreH14 : (item < item_count)) (PreH15 : (0 <= attachment)) (PreH16 : (attachment <= item_count)) (PreH17 : (has_main = 1)) (PreH18 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH19 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH20 : (0 <= main_cost)) (PreH21 : (main_cost <= 1000)) (PreH22 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH23 : (0 <= main_value)) (PreH24 : (main_value <= 50000)) (PreH25 : (0 <= first_cost)) (PreH26 : (first_cost <= 3201)) (PreH27 : (0 <= second_cost)) (PreH28 : (second_cost <= 3201)) (PreH29 : (0 <= first_value)) (PreH30 : (first_value <= 50000)) (PreH31 : (0 <= second_value)) (PreH32 : (second_value <= 50000)) (PreH33 : (ShoppingAttachments data item attachment first_cost first_value second_cost second_value )) (PreH34 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH35 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full items 60 3 data )
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "attachment" ) )) # Int  |-> attachment)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (10 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10) ”
.

Definition maximize_shopping_value_safety_wit_29 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (attachment: Z) (has_main: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z)  `(Inhabited (@list Z)) (PreH1 : (first_cost = 3201)) (PreH2 : (((@Znth Z) (2) ((Znth attachment data inhabitant)) (0)) = (item + 1 ))) (PreH3 : (attachment < item_count)) (PreH4 : (1 <= budget)) (PreH5 : (budget <= 32000)) (PreH6 : (1 <= item_count)) (PreH7 : (item_count <= 60)) (PreH8 : (capacity = (budget ÷ 10 ))) (PreH9 : (0 <= capacity)) (PreH10 : (capacity <= 3200)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH12 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH13 : (0 <= item)) (PreH14 : (item < item_count)) (PreH15 : (0 <= attachment)) (PreH16 : (attachment <= item_count)) (PreH17 : (has_main = 1)) (PreH18 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH19 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH20 : (0 <= main_cost)) (PreH21 : (main_cost <= 1000)) (PreH22 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH23 : (0 <= main_value)) (PreH24 : (main_value <= 50000)) (PreH25 : (0 <= first_cost)) (PreH26 : (first_cost <= 3201)) (PreH27 : (0 <= second_cost)) (PreH28 : (second_cost <= 3201)) (PreH29 : (0 <= first_value)) (PreH30 : (first_value <= 50000)) (PreH31 : (0 <= second_value)) (PreH32 : (second_value <= 50000)) (PreH33 : (ShoppingAttachments data item attachment first_cost first_value second_cost second_value )) (PreH34 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH35 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full items 60 3 data )
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "attachment" ) )) # Int  |-> attachment)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> (((@Znth Z) (0) ((Znth attachment data inhabitant)) (0)) ÷ 10 ))
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  (IntArray2.full dp 61 3201 table )
|--
  “ ((((@Znth Z) (0) ((Znth attachment data inhabitant)) (0)) * ((@Znth Z) (1) ((Znth attachment data inhabitant)) (0)) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((@Znth Z) (0) ((Znth attachment data inhabitant)) (0)) * ((@Znth Z) (1) ((Znth attachment data inhabitant)) (0)) )) ”
.

Definition maximize_shopping_value_safety_wit_30 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (attachment: Z) (has_main: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z)  `(Inhabited (@list Z)) (PreH1 : (first_cost = 3201)) (PreH2 : (((@Znth Z) (2) ((Znth attachment data inhabitant)) (0)) = (item + 1 ))) (PreH3 : (attachment < item_count)) (PreH4 : (1 <= budget)) (PreH5 : (budget <= 32000)) (PreH6 : (1 <= item_count)) (PreH7 : (item_count <= 60)) (PreH8 : (capacity = (budget ÷ 10 ))) (PreH9 : (0 <= capacity)) (PreH10 : (capacity <= 3200)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH12 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH13 : (0 <= item)) (PreH14 : (item < item_count)) (PreH15 : (0 <= attachment)) (PreH16 : (attachment <= item_count)) (PreH17 : (has_main = 1)) (PreH18 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH19 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH20 : (0 <= main_cost)) (PreH21 : (main_cost <= 1000)) (PreH22 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH23 : (0 <= main_value)) (PreH24 : (main_value <= 50000)) (PreH25 : (0 <= first_cost)) (PreH26 : (first_cost <= 3201)) (PreH27 : (0 <= second_cost)) (PreH28 : (second_cost <= 3201)) (PreH29 : (0 <= first_value)) (PreH30 : (first_value <= 50000)) (PreH31 : (0 <= second_value)) (PreH32 : (second_value <= 50000)) (PreH33 : (ShoppingAttachments data item attachment first_cost first_value second_cost second_value )) (PreH34 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH35 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full items 60 3 data )
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "attachment" ) )) # Int  |-> attachment)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> (((@Znth Z) (0) ((Znth attachment data inhabitant)) (0)) ÷ 10 ))
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maximize_shopping_value_safety_wit_31 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (attachment: Z) (has_main: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z)  `(Inhabited (@list Z)) (PreH1 : (first_cost = 3201)) (PreH2 : (((@Znth Z) (2) ((Znth attachment data inhabitant)) (0)) = (item + 1 ))) (PreH3 : (attachment < item_count)) (PreH4 : (1 <= budget)) (PreH5 : (budget <= 32000)) (PreH6 : (1 <= item_count)) (PreH7 : (item_count <= 60)) (PreH8 : (capacity = (budget ÷ 10 ))) (PreH9 : (0 <= capacity)) (PreH10 : (capacity <= 3200)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH12 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH13 : (0 <= item)) (PreH14 : (item < item_count)) (PreH15 : (0 <= attachment)) (PreH16 : (attachment <= item_count)) (PreH17 : (has_main = 1)) (PreH18 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH19 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH20 : (0 <= main_cost)) (PreH21 : (main_cost <= 1000)) (PreH22 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH23 : (0 <= main_value)) (PreH24 : (main_value <= 50000)) (PreH25 : (0 <= first_cost)) (PreH26 : (first_cost <= 3201)) (PreH27 : (0 <= second_cost)) (PreH28 : (second_cost <= 3201)) (PreH29 : (0 <= first_value)) (PreH30 : (first_value <= 50000)) (PreH31 : (0 <= second_value)) (PreH32 : (second_value <= 50000)) (PreH33 : (ShoppingAttachments data item attachment first_cost first_value second_cost second_value )) (PreH34 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH35 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full items 60 3 data )
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "attachment" ) )) # Int  |-> attachment)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> (((@Znth Z) (0) ((Znth attachment data inhabitant)) (0)) ÷ 10 ))
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maximize_shopping_value_safety_wit_32 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (attachment: Z) (has_main: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z)  `(Inhabited (@list Z)) (PreH1 : (first_cost <> 3201)) (PreH2 : (((@Znth Z) (2) ((Znth attachment data inhabitant)) (0)) = (item + 1 ))) (PreH3 : (attachment < item_count)) (PreH4 : (1 <= budget)) (PreH5 : (budget <= 32000)) (PreH6 : (1 <= item_count)) (PreH7 : (item_count <= 60)) (PreH8 : (capacity = (budget ÷ 10 ))) (PreH9 : (0 <= capacity)) (PreH10 : (capacity <= 3200)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH12 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH13 : (0 <= item)) (PreH14 : (item < item_count)) (PreH15 : (0 <= attachment)) (PreH16 : (attachment <= item_count)) (PreH17 : (has_main = 1)) (PreH18 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH19 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH20 : (0 <= main_cost)) (PreH21 : (main_cost <= 1000)) (PreH22 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH23 : (0 <= main_value)) (PreH24 : (main_value <= 50000)) (PreH25 : (0 <= first_cost)) (PreH26 : (first_cost <= 3201)) (PreH27 : (0 <= second_cost)) (PreH28 : (second_cost <= 3201)) (PreH29 : (0 <= first_value)) (PreH30 : (first_value <= 50000)) (PreH31 : (0 <= second_value)) (PreH32 : (second_value <= 50000)) (PreH33 : (ShoppingAttachments data item attachment first_cost first_value second_cost second_value )) (PreH34 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH35 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full items 60 3 data )
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "attachment" ) )) # Int  |-> attachment)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  (IntArray2.full dp 61 3201 table )
|--
  “ ((((@Znth Z) (0) ((Znth attachment data inhabitant)) (0)) <> (INT_MIN)) \/ (10 <> (-1))) ”
  &&  “ (10 <> 0) ”
.

Definition maximize_shopping_value_safety_wit_33 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (attachment: Z) (has_main: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z)  `(Inhabited (@list Z)) (PreH1 : (first_cost <> 3201)) (PreH2 : (((@Znth Z) (2) ((Znth attachment data inhabitant)) (0)) = (item + 1 ))) (PreH3 : (attachment < item_count)) (PreH4 : (1 <= budget)) (PreH5 : (budget <= 32000)) (PreH6 : (1 <= item_count)) (PreH7 : (item_count <= 60)) (PreH8 : (capacity = (budget ÷ 10 ))) (PreH9 : (0 <= capacity)) (PreH10 : (capacity <= 3200)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH12 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH13 : (0 <= item)) (PreH14 : (item < item_count)) (PreH15 : (0 <= attachment)) (PreH16 : (attachment <= item_count)) (PreH17 : (has_main = 1)) (PreH18 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH19 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH20 : (0 <= main_cost)) (PreH21 : (main_cost <= 1000)) (PreH22 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH23 : (0 <= main_value)) (PreH24 : (main_value <= 50000)) (PreH25 : (0 <= first_cost)) (PreH26 : (first_cost <= 3201)) (PreH27 : (0 <= second_cost)) (PreH28 : (second_cost <= 3201)) (PreH29 : (0 <= first_value)) (PreH30 : (first_value <= 50000)) (PreH31 : (0 <= second_value)) (PreH32 : (second_value <= 50000)) (PreH33 : (ShoppingAttachments data item attachment first_cost first_value second_cost second_value )) (PreH34 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH35 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full items 60 3 data )
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "attachment" ) )) # Int  |-> attachment)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maximize_shopping_value_safety_wit_34 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (attachment: Z) (has_main: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z)  `(Inhabited (@list Z)) (PreH1 : (first_cost <> 3201)) (PreH2 : (((@Znth Z) (2) ((Znth attachment data inhabitant)) (0)) = (item + 1 ))) (PreH3 : (attachment < item_count)) (PreH4 : (1 <= budget)) (PreH5 : (budget <= 32000)) (PreH6 : (1 <= item_count)) (PreH7 : (item_count <= 60)) (PreH8 : (capacity = (budget ÷ 10 ))) (PreH9 : (0 <= capacity)) (PreH10 : (capacity <= 3200)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH12 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH13 : (0 <= item)) (PreH14 : (item < item_count)) (PreH15 : (0 <= attachment)) (PreH16 : (attachment <= item_count)) (PreH17 : (has_main = 1)) (PreH18 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH19 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH20 : (0 <= main_cost)) (PreH21 : (main_cost <= 1000)) (PreH22 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH23 : (0 <= main_value)) (PreH24 : (main_value <= 50000)) (PreH25 : (0 <= first_cost)) (PreH26 : (first_cost <= 3201)) (PreH27 : (0 <= second_cost)) (PreH28 : (second_cost <= 3201)) (PreH29 : (0 <= first_value)) (PreH30 : (first_value <= 50000)) (PreH31 : (0 <= second_value)) (PreH32 : (second_value <= 50000)) (PreH33 : (ShoppingAttachments data item attachment first_cost first_value second_cost second_value )) (PreH34 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH35 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full items 60 3 data )
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "attachment" ) )) # Int  |-> attachment)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (10 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10) ”
.

Definition maximize_shopping_value_safety_wit_35 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (attachment: Z) (has_main: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z)  `(Inhabited (@list Z)) (PreH1 : (first_cost <> 3201)) (PreH2 : (((@Znth Z) (2) ((Znth attachment data inhabitant)) (0)) = (item + 1 ))) (PreH3 : (attachment < item_count)) (PreH4 : (1 <= budget)) (PreH5 : (budget <= 32000)) (PreH6 : (1 <= item_count)) (PreH7 : (item_count <= 60)) (PreH8 : (capacity = (budget ÷ 10 ))) (PreH9 : (0 <= capacity)) (PreH10 : (capacity <= 3200)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH12 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH13 : (0 <= item)) (PreH14 : (item < item_count)) (PreH15 : (0 <= attachment)) (PreH16 : (attachment <= item_count)) (PreH17 : (has_main = 1)) (PreH18 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH19 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH20 : (0 <= main_cost)) (PreH21 : (main_cost <= 1000)) (PreH22 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH23 : (0 <= main_value)) (PreH24 : (main_value <= 50000)) (PreH25 : (0 <= first_cost)) (PreH26 : (first_cost <= 3201)) (PreH27 : (0 <= second_cost)) (PreH28 : (second_cost <= 3201)) (PreH29 : (0 <= first_value)) (PreH30 : (first_value <= 50000)) (PreH31 : (0 <= second_value)) (PreH32 : (second_value <= 50000)) (PreH33 : (ShoppingAttachments data item attachment first_cost first_value second_cost second_value )) (PreH34 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH35 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full items 60 3 data )
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "attachment" ) )) # Int  |-> attachment)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> (((@Znth Z) (0) ((Znth attachment data inhabitant)) (0)) ÷ 10 ))
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  (IntArray2.full dp 61 3201 table )
|--
  “ ((((@Znth Z) (0) ((Znth attachment data inhabitant)) (0)) * ((@Znth Z) (1) ((Znth attachment data inhabitant)) (0)) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((@Znth Z) (0) ((Znth attachment data inhabitant)) (0)) * ((@Znth Z) (1) ((Znth attachment data inhabitant)) (0)) )) ”
.

Definition maximize_shopping_value_safety_wit_36 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (attachment: Z) (has_main: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z)  `(Inhabited (@list Z)) (PreH1 : (first_cost <> 3201)) (PreH2 : (((@Znth Z) (2) ((Znth attachment data inhabitant)) (0)) = (item + 1 ))) (PreH3 : (attachment < item_count)) (PreH4 : (1 <= budget)) (PreH5 : (budget <= 32000)) (PreH6 : (1 <= item_count)) (PreH7 : (item_count <= 60)) (PreH8 : (capacity = (budget ÷ 10 ))) (PreH9 : (0 <= capacity)) (PreH10 : (capacity <= 3200)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH12 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH13 : (0 <= item)) (PreH14 : (item < item_count)) (PreH15 : (0 <= attachment)) (PreH16 : (attachment <= item_count)) (PreH17 : (has_main = 1)) (PreH18 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH19 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH20 : (0 <= main_cost)) (PreH21 : (main_cost <= 1000)) (PreH22 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH23 : (0 <= main_value)) (PreH24 : (main_value <= 50000)) (PreH25 : (0 <= first_cost)) (PreH26 : (first_cost <= 3201)) (PreH27 : (0 <= second_cost)) (PreH28 : (second_cost <= 3201)) (PreH29 : (0 <= first_value)) (PreH30 : (first_value <= 50000)) (PreH31 : (0 <= second_value)) (PreH32 : (second_value <= 50000)) (PreH33 : (ShoppingAttachments data item attachment first_cost first_value second_cost second_value )) (PreH34 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH35 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full items 60 3 data )
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "attachment" ) )) # Int  |-> attachment)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> (((@Znth Z) (0) ((Znth attachment data inhabitant)) (0)) ÷ 10 ))
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maximize_shopping_value_safety_wit_37 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (attachment: Z) (has_main: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z)  `(Inhabited (@list Z)) (PreH1 : (first_cost <> 3201)) (PreH2 : (((@Znth Z) (2) ((Znth attachment data inhabitant)) (0)) = (item + 1 ))) (PreH3 : (attachment < item_count)) (PreH4 : (1 <= budget)) (PreH5 : (budget <= 32000)) (PreH6 : (1 <= item_count)) (PreH7 : (item_count <= 60)) (PreH8 : (capacity = (budget ÷ 10 ))) (PreH9 : (0 <= capacity)) (PreH10 : (capacity <= 3200)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH12 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH13 : (0 <= item)) (PreH14 : (item < item_count)) (PreH15 : (0 <= attachment)) (PreH16 : (attachment <= item_count)) (PreH17 : (has_main = 1)) (PreH18 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH19 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH20 : (0 <= main_cost)) (PreH21 : (main_cost <= 1000)) (PreH22 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH23 : (0 <= main_value)) (PreH24 : (main_value <= 50000)) (PreH25 : (0 <= first_cost)) (PreH26 : (first_cost <= 3201)) (PreH27 : (0 <= second_cost)) (PreH28 : (second_cost <= 3201)) (PreH29 : (0 <= first_value)) (PreH30 : (first_value <= 50000)) (PreH31 : (0 <= second_value)) (PreH32 : (second_value <= 50000)) (PreH33 : (ShoppingAttachments data item attachment first_cost first_value second_cost second_value )) (PreH34 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH35 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full items 60 3 data )
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "attachment" ) )) # Int  |-> attachment)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> (((@Znth Z) (0) ((Znth attachment data inhabitant)) (0)) ÷ 10 ))
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maximize_shopping_value_safety_wit_38 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (attachment: Z) (has_main: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z)  `(Inhabited (@list Z)) (PreH1 : (first_cost = 3201)) (PreH2 : (((@Znth Z) (2) ((Znth attachment data inhabitant)) (0)) = (item + 1 ))) (PreH3 : (attachment < item_count)) (PreH4 : (1 <= budget)) (PreH5 : (budget <= 32000)) (PreH6 : (1 <= item_count)) (PreH7 : (item_count <= 60)) (PreH8 : (capacity = (budget ÷ 10 ))) (PreH9 : (0 <= capacity)) (PreH10 : (capacity <= 3200)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH12 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH13 : (0 <= item)) (PreH14 : (item < item_count)) (PreH15 : (0 <= attachment)) (PreH16 : (attachment <= item_count)) (PreH17 : (has_main = 1)) (PreH18 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH19 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH20 : (0 <= main_cost)) (PreH21 : (main_cost <= 1000)) (PreH22 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH23 : (0 <= main_value)) (PreH24 : (main_value <= 50000)) (PreH25 : (0 <= first_cost)) (PreH26 : (first_cost <= 3201)) (PreH27 : (0 <= second_cost)) (PreH28 : (second_cost <= 3201)) (PreH29 : (0 <= first_value)) (PreH30 : (first_value <= 50000)) (PreH31 : (0 <= second_value)) (PreH32 : (second_value <= 50000)) (PreH33 : (ShoppingAttachments data item attachment first_cost first_value second_cost second_value )) (PreH34 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH35 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full items 60 3 data )
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "attachment" ) )) # Int  |-> attachment)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> (((@Znth Z) (0) ((Znth attachment data inhabitant)) (0)) ÷ 10 ))
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> (((@Znth Z) (0) ((Znth attachment data inhabitant)) (0)) * ((@Znth Z) (1) ((Znth attachment data inhabitant)) (0)) ))
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  (IntArray2.full dp 61 3201 table )
|--
  “ ((attachment + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (attachment + 1 )) ”
.

Definition maximize_shopping_value_safety_wit_39 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (attachment: Z) (has_main: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z)  `(Inhabited (@list Z)) (PreH1 : (first_cost = 3201)) (PreH2 : (((@Znth Z) (2) ((Znth attachment data inhabitant)) (0)) = (item + 1 ))) (PreH3 : (attachment < item_count)) (PreH4 : (1 <= budget)) (PreH5 : (budget <= 32000)) (PreH6 : (1 <= item_count)) (PreH7 : (item_count <= 60)) (PreH8 : (capacity = (budget ÷ 10 ))) (PreH9 : (0 <= capacity)) (PreH10 : (capacity <= 3200)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH12 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH13 : (0 <= item)) (PreH14 : (item < item_count)) (PreH15 : (0 <= attachment)) (PreH16 : (attachment <= item_count)) (PreH17 : (has_main = 1)) (PreH18 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH19 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH20 : (0 <= main_cost)) (PreH21 : (main_cost <= 1000)) (PreH22 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH23 : (0 <= main_value)) (PreH24 : (main_value <= 50000)) (PreH25 : (0 <= first_cost)) (PreH26 : (first_cost <= 3201)) (PreH27 : (0 <= second_cost)) (PreH28 : (second_cost <= 3201)) (PreH29 : (0 <= first_value)) (PreH30 : (first_value <= 50000)) (PreH31 : (0 <= second_value)) (PreH32 : (second_value <= 50000)) (PreH33 : (ShoppingAttachments data item attachment first_cost first_value second_cost second_value )) (PreH34 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH35 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full items 60 3 data )
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "attachment" ) )) # Int  |-> attachment)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> (((@Znth Z) (0) ((Znth attachment data inhabitant)) (0)) ÷ 10 ))
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> (((@Znth Z) (0) ((Znth attachment data inhabitant)) (0)) * ((@Znth Z) (1) ((Znth attachment data inhabitant)) (0)) ))
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maximize_shopping_value_safety_wit_40 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (attachment: Z) (has_main: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z)  `(Inhabited (@list Z)) (PreH1 : (first_cost <> 3201)) (PreH2 : (((@Znth Z) (2) ((Znth attachment data inhabitant)) (0)) = (item + 1 ))) (PreH3 : (attachment < item_count)) (PreH4 : (1 <= budget)) (PreH5 : (budget <= 32000)) (PreH6 : (1 <= item_count)) (PreH7 : (item_count <= 60)) (PreH8 : (capacity = (budget ÷ 10 ))) (PreH9 : (0 <= capacity)) (PreH10 : (capacity <= 3200)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH12 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH13 : (0 <= item)) (PreH14 : (item < item_count)) (PreH15 : (0 <= attachment)) (PreH16 : (attachment <= item_count)) (PreH17 : (has_main = 1)) (PreH18 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH19 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH20 : (0 <= main_cost)) (PreH21 : (main_cost <= 1000)) (PreH22 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH23 : (0 <= main_value)) (PreH24 : (main_value <= 50000)) (PreH25 : (0 <= first_cost)) (PreH26 : (first_cost <= 3201)) (PreH27 : (0 <= second_cost)) (PreH28 : (second_cost <= 3201)) (PreH29 : (0 <= first_value)) (PreH30 : (first_value <= 50000)) (PreH31 : (0 <= second_value)) (PreH32 : (second_value <= 50000)) (PreH33 : (ShoppingAttachments data item attachment first_cost first_value second_cost second_value )) (PreH34 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH35 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full items 60 3 data )
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "attachment" ) )) # Int  |-> attachment)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> (((@Znth Z) (0) ((Znth attachment data inhabitant)) (0)) ÷ 10 ))
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> (((@Znth Z) (0) ((Znth attachment data inhabitant)) (0)) * ((@Znth Z) (1) ((Znth attachment data inhabitant)) (0)) ))
  **  (IntArray2.full dp 61 3201 table )
|--
  “ ((attachment + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (attachment + 1 )) ”
.

Definition maximize_shopping_value_safety_wit_41 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (attachment: Z) (has_main: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z)  `(Inhabited (@list Z)) (PreH1 : (first_cost <> 3201)) (PreH2 : (((@Znth Z) (2) ((Znth attachment data inhabitant)) (0)) = (item + 1 ))) (PreH3 : (attachment < item_count)) (PreH4 : (1 <= budget)) (PreH5 : (budget <= 32000)) (PreH6 : (1 <= item_count)) (PreH7 : (item_count <= 60)) (PreH8 : (capacity = (budget ÷ 10 ))) (PreH9 : (0 <= capacity)) (PreH10 : (capacity <= 3200)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH12 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH13 : (0 <= item)) (PreH14 : (item < item_count)) (PreH15 : (0 <= attachment)) (PreH16 : (attachment <= item_count)) (PreH17 : (has_main = 1)) (PreH18 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH19 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH20 : (0 <= main_cost)) (PreH21 : (main_cost <= 1000)) (PreH22 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH23 : (0 <= main_value)) (PreH24 : (main_value <= 50000)) (PreH25 : (0 <= first_cost)) (PreH26 : (first_cost <= 3201)) (PreH27 : (0 <= second_cost)) (PreH28 : (second_cost <= 3201)) (PreH29 : (0 <= first_value)) (PreH30 : (first_value <= 50000)) (PreH31 : (0 <= second_value)) (PreH32 : (second_value <= 50000)) (PreH33 : (ShoppingAttachments data item attachment first_cost first_value second_cost second_value )) (PreH34 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH35 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full items 60 3 data )
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "attachment" ) )) # Int  |-> attachment)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> (((@Znth Z) (0) ((Znth attachment data inhabitant)) (0)) ÷ 10 ))
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> (((@Znth Z) (0) ((Znth attachment data inhabitant)) (0)) * ((@Znth Z) (1) ((Znth attachment data inhabitant)) (0)) ))
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maximize_shopping_value_safety_wit_42 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (attachment: Z) (has_main: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (2) ((Znth attachment data inhabitant)) (0)) <> (item + 1 ))) (PreH2 : (attachment < item_count)) (PreH3 : (1 <= budget)) (PreH4 : (budget <= 32000)) (PreH5 : (1 <= item_count)) (PreH6 : (item_count <= 60)) (PreH7 : (capacity = (budget ÷ 10 ))) (PreH8 : (0 <= capacity)) (PreH9 : (capacity <= 3200)) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH11 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH12 : (0 <= item)) (PreH13 : (item < item_count)) (PreH14 : (0 <= attachment)) (PreH15 : (attachment <= item_count)) (PreH16 : (has_main = 1)) (PreH17 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH18 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH19 : (0 <= main_cost)) (PreH20 : (main_cost <= 1000)) (PreH21 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH22 : (0 <= main_value)) (PreH23 : (main_value <= 50000)) (PreH24 : (0 <= first_cost)) (PreH25 : (first_cost <= 3201)) (PreH26 : (0 <= second_cost)) (PreH27 : (second_cost <= 3201)) (PreH28 : (0 <= first_value)) (PreH29 : (first_value <= 50000)) (PreH30 : (0 <= second_value)) (PreH31 : (second_value <= 50000)) (PreH32 : (ShoppingAttachments data item attachment first_cost first_value second_cost second_value )) (PreH33 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH34 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full items 60 3 data )
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "attachment" ) )) # Int  |-> attachment)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  (IntArray2.full dp 61 3201 table )
|--
  “ ((attachment + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (attachment + 1 )) ”
.

Definition maximize_shopping_value_safety_wit_43 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (attachment: Z) (has_main: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (2) ((Znth attachment data inhabitant)) (0)) <> (item + 1 ))) (PreH2 : (attachment < item_count)) (PreH3 : (1 <= budget)) (PreH4 : (budget <= 32000)) (PreH5 : (1 <= item_count)) (PreH6 : (item_count <= 60)) (PreH7 : (capacity = (budget ÷ 10 ))) (PreH8 : (0 <= capacity)) (PreH9 : (capacity <= 3200)) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH11 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH12 : (0 <= item)) (PreH13 : (item < item_count)) (PreH14 : (0 <= attachment)) (PreH15 : (attachment <= item_count)) (PreH16 : (has_main = 1)) (PreH17 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH18 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH19 : (0 <= main_cost)) (PreH20 : (main_cost <= 1000)) (PreH21 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH22 : (0 <= main_value)) (PreH23 : (main_value <= 50000)) (PreH24 : (0 <= first_cost)) (PreH25 : (first_cost <= 3201)) (PreH26 : (0 <= second_cost)) (PreH27 : (second_cost <= 3201)) (PreH28 : (0 <= first_value)) (PreH29 : (first_value <= 50000)) (PreH30 : (0 <= second_value)) (PreH31 : (second_value <= 50000)) (PreH32 : (ShoppingAttachments data item attachment first_cost first_value second_cost second_value )) (PreH33 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH34 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full items 60 3 data )
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "attachment" ) )) # Int  |-> attachment)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maximize_shopping_value_safety_wit_44 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (attachment: Z) (has_main: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z)  `(Inhabited (@list Z)) (PreH1 : (attachment >= item_count)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item < item_count)) (PreH13 : (0 <= attachment)) (PreH14 : (attachment <= item_count)) (PreH15 : (has_main = 1)) (PreH16 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH17 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH18 : (0 <= main_cost)) (PreH19 : (main_cost <= 1000)) (PreH20 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH21 : (0 <= main_value)) (PreH22 : (main_value <= 50000)) (PreH23 : (0 <= first_cost)) (PreH24 : (first_cost <= 3201)) (PreH25 : (0 <= second_cost)) (PreH26 : (second_cost <= 3201)) (PreH27 : (0 <= first_value)) (PreH28 : (first_value <= 50000)) (PreH29 : (0 <= second_value)) (PreH30 : (second_value <= 50000)) (PreH31 : (ShoppingAttachments data item attachment first_cost first_value second_cost second_value )) (PreH32 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH33 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  ((( &( "money" ) )) # Int  |->_)
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maximize_shopping_value_safety_wit_45 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (2) ((Znth item data inhabitant)) (0)) <> 0)) (PreH2 : (item < item_count)) (PreH3 : (1 <= budget)) (PreH4 : (budget <= 32000)) (PreH5 : (1 <= item_count)) (PreH6 : (item_count <= 60)) (PreH7 : (capacity = (budget ÷ 10 ))) (PreH8 : (0 <= capacity)) (PreH9 : (capacity <= 3200)) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH11 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH12 : (0 <= item)) (PreH13 : (item <= item_count)) (PreH14 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH15 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  ((( &( "money" ) )) # Int  |->_)
  **  (IntArray2.full items 60 3 data )
  **  ((( &( "has_main" ) )) # Int  |-> 0)
  **  ((( &( "second_value" ) )) # Int  |-> 0)
  **  ((( &( "second_cost" ) )) # Int  |-> 3201)
  **  ((( &( "first_value" ) )) # Int  |-> 0)
  **  ((( &( "first_cost" ) )) # Int  |-> 3201)
  **  ((( &( "main_value" ) )) # Int  |-> (((@Znth Z) (0) ((Znth item data inhabitant)) (0)) * ((@Znth Z) (1) ((Znth item data inhabitant)) (0)) ))
  **  ((( &( "main_cost" ) )) # Int  |-> (((@Znth Z) (0) ((Znth item data inhabitant)) (0)) ÷ 10 ))
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maximize_shopping_value_safety_wit_46 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (money <= capacity)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item < item_count)) (PreH13 : (0 <= money)) (PreH14 : (money <= (capacity + 1 ))) (PreH15 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH16 : (0 <= main_cost)) (PreH17 : (main_cost <= 1000)) (PreH18 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH19 : (0 <= main_value)) (PreH20 : (main_value <= 50000)) (PreH21 : (0 <= first_cost)) (PreH22 : (first_cost <= 3201)) (PreH23 : (0 <= second_cost)) (PreH24 : (second_cost <= 3201)) (PreH25 : (0 <= first_value)) (PreH26 : (first_value <= 50000)) (PreH27 : (0 <= second_value)) (PreH28 : (second_value <= 50000)) (PreH29 : (has_main = 1)) (PreH30 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH31 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH32 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH33 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))) (PreH34 : (has_main = 0)),
  (IntArray2.full dp 61 3201 table )
  **  ((( &( "best" ) )) # Int  |-> ((@Znth Z) (money) ((Znth item table inhabitant)) (0)))
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
|--
  “ False ”
.

Definition maximize_shopping_value_safety_wit_47 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (money <= capacity)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item < item_count)) (PreH13 : (0 <= money)) (PreH14 : (money <= (capacity + 1 ))) (PreH15 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH16 : (0 <= main_cost)) (PreH17 : (main_cost <= 1000)) (PreH18 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH19 : (0 <= main_value)) (PreH20 : (main_value <= 50000)) (PreH21 : (0 <= first_cost)) (PreH22 : (first_cost <= 3201)) (PreH23 : (0 <= second_cost)) (PreH24 : (second_cost <= 3201)) (PreH25 : (0 <= first_value)) (PreH26 : (first_value <= 50000)) (PreH27 : (0 <= second_value)) (PreH28 : (second_value <= 50000)) (PreH29 : (has_main = 0)) (PreH30 : ((Znth 2 (Znth item data inhabitant) 0) <> 0)) (PreH31 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH32 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))) (PreH33 : (has_main <> 0)),
  (IntArray2.full dp 61 3201 table )
  **  ((( &( "best" ) )) # Int  |-> ((@Znth Z) (money) ((Znth item table inhabitant)) (0)))
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
|--
  “ False ”
.

Definition maximize_shopping_value_safety_wit_48 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (money <= capacity)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item < item_count)) (PreH13 : (0 <= money)) (PreH14 : (money <= (capacity + 1 ))) (PreH15 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH16 : (0 <= main_cost)) (PreH17 : (main_cost <= 1000)) (PreH18 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH19 : (0 <= main_value)) (PreH20 : (main_value <= 50000)) (PreH21 : (0 <= first_cost)) (PreH22 : (first_cost <= 3201)) (PreH23 : (0 <= second_cost)) (PreH24 : (second_cost <= 3201)) (PreH25 : (0 <= first_value)) (PreH26 : (first_value <= 50000)) (PreH27 : (0 <= second_value)) (PreH28 : (second_value <= 50000)) (PreH29 : (has_main = 1)) (PreH30 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH31 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH32 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH33 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))) (PreH34 : (has_main <> 0)),
  ((( &( "option" ) )) # Int  |->_)
  **  (IntArray2.full dp 61 3201 table )
  **  ((( &( "best" ) )) # Int  |-> ((@Znth Z) (money) ((Znth item table inhabitant)) (0)))
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maximize_shopping_value_safety_wit_49 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= budget)) (PreH2 : (budget <= 32000)) (PreH3 : (1 <= item_count)) (PreH4 : (item_count <= 60)) (PreH5 : (capacity = (budget ÷ 10 ))) (PreH6 : (0 <= capacity)) (PreH7 : (capacity <= 3200)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH9 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH10 : (0 <= item)) (PreH11 : (item < item_count)) (PreH12 : (0 <= money)) (PreH13 : (money <= capacity)) (PreH14 : (0 <= option_2)) (PreH15 : (option_2 <= 4)) (PreH16 : (0 <= best)) (PreH17 : (best <= (150000 * (item + 1 ) ))) (PreH18 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH19 : (0 <= main_cost)) (PreH20 : (main_cost <= 1000)) (PreH21 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH22 : (0 <= main_value)) (PreH23 : (main_value <= 50000)) (PreH24 : (0 <= first_cost)) (PreH25 : (first_cost <= 3201)) (PreH26 : (0 <= second_cost)) (PreH27 : (second_cost <= 3201)) (PreH28 : (0 <= first_value)) (PreH29 : (first_value <= 50000)) (PreH30 : (0 <= second_value)) (PreH31 : (second_value <= 50000)) (PreH32 : (has_main = 1)) (PreH33 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH34 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH35 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH36 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH37 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "option" ) )) # Int  |-> option_2)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition maximize_shopping_value_safety_wit_50 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (option_2 < 4)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item < item_count)) (PreH13 : (0 <= money)) (PreH14 : (money <= capacity)) (PreH15 : (0 <= option_2)) (PreH16 : (option_2 <= 4)) (PreH17 : (0 <= best)) (PreH18 : (best <= (150000 * (item + 1 ) ))) (PreH19 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH20 : (0 <= main_cost)) (PreH21 : (main_cost <= 1000)) (PreH22 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH23 : (0 <= main_value)) (PreH24 : (main_value <= 50000)) (PreH25 : (0 <= first_cost)) (PreH26 : (first_cost <= 3201)) (PreH27 : (0 <= second_cost)) (PreH28 : (second_cost <= 3201)) (PreH29 : (0 <= first_value)) (PreH30 : (first_value <= 50000)) (PreH31 : (0 <= second_value)) (PreH32 : (second_value <= 50000)) (PreH33 : (has_main = 1)) (PreH34 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH35 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH36 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH37 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH38 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  ((( &( "value" ) )) # Int  |-> main_value)
  **  ((( &( "cost" ) )) # Int  |-> main_cost)
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "option" ) )) # Int  |-> option_2)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maximize_shopping_value_safety_wit_51 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (option_2 <> 1)) (PreH2 : (option_2 < 4)) (PreH3 : (1 <= budget)) (PreH4 : (budget <= 32000)) (PreH5 : (1 <= item_count)) (PreH6 : (item_count <= 60)) (PreH7 : (capacity = (budget ÷ 10 ))) (PreH8 : (0 <= capacity)) (PreH9 : (capacity <= 3200)) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH11 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH12 : (0 <= item)) (PreH13 : (item < item_count)) (PreH14 : (0 <= money)) (PreH15 : (money <= capacity)) (PreH16 : (0 <= option_2)) (PreH17 : (option_2 <= 4)) (PreH18 : (0 <= best)) (PreH19 : (best <= (150000 * (item + 1 ) ))) (PreH20 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH21 : (0 <= main_cost)) (PreH22 : (main_cost <= 1000)) (PreH23 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH24 : (0 <= main_value)) (PreH25 : (main_value <= 50000)) (PreH26 : (0 <= first_cost)) (PreH27 : (first_cost <= 3201)) (PreH28 : (0 <= second_cost)) (PreH29 : (second_cost <= 3201)) (PreH30 : (0 <= first_value)) (PreH31 : (first_value <= 50000)) (PreH32 : (0 <= second_value)) (PreH33 : (second_value <= 50000)) (PreH34 : (has_main = 1)) (PreH35 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH36 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH37 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH38 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH39 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  ((( &( "value" ) )) # Int  |-> main_value)
  **  ((( &( "cost" ) )) # Int  |-> main_cost)
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "option" ) )) # Int  |-> option_2)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition maximize_shopping_value_safety_wit_52 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (option_2 = 1)) (PreH2 : (option_2 < 4)) (PreH3 : (1 <= budget)) (PreH4 : (budget <= 32000)) (PreH5 : (1 <= item_count)) (PreH6 : (item_count <= 60)) (PreH7 : (capacity = (budget ÷ 10 ))) (PreH8 : (0 <= capacity)) (PreH9 : (capacity <= 3200)) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH11 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH12 : (0 <= item)) (PreH13 : (item < item_count)) (PreH14 : (0 <= money)) (PreH15 : (money <= capacity)) (PreH16 : (0 <= option_2)) (PreH17 : (option_2 <= 4)) (PreH18 : (0 <= best)) (PreH19 : (best <= (150000 * (item + 1 ) ))) (PreH20 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH21 : (0 <= main_cost)) (PreH22 : (main_cost <= 1000)) (PreH23 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH24 : (0 <= main_value)) (PreH25 : (main_value <= 50000)) (PreH26 : (0 <= first_cost)) (PreH27 : (first_cost <= 3201)) (PreH28 : (0 <= second_cost)) (PreH29 : (second_cost <= 3201)) (PreH30 : (0 <= first_value)) (PreH31 : (first_value <= 50000)) (PreH32 : (0 <= second_value)) (PreH33 : (second_value <= 50000)) (PreH34 : (has_main = 1)) (PreH35 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH36 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH37 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH38 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH39 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  ((( &( "value" ) )) # Int  |-> main_value)
  **  ((( &( "cost" ) )) # Int  |-> main_cost)
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "option" ) )) # Int  |-> option_2)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ ((main_cost + first_cost ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (main_cost + first_cost )) ”
.

Definition maximize_shopping_value_safety_wit_53 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (option_2 = 3)) (PreH2 : (option_2 <> 1)) (PreH3 : (option_2 < 4)) (PreH4 : (1 <= budget)) (PreH5 : (budget <= 32000)) (PreH6 : (1 <= item_count)) (PreH7 : (item_count <= 60)) (PreH8 : (capacity = (budget ÷ 10 ))) (PreH9 : (0 <= capacity)) (PreH10 : (capacity <= 3200)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH12 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH13 : (0 <= item)) (PreH14 : (item < item_count)) (PreH15 : (0 <= money)) (PreH16 : (money <= capacity)) (PreH17 : (0 <= option_2)) (PreH18 : (option_2 <= 4)) (PreH19 : (0 <= best)) (PreH20 : (best <= (150000 * (item + 1 ) ))) (PreH21 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH22 : (0 <= main_cost)) (PreH23 : (main_cost <= 1000)) (PreH24 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH25 : (0 <= main_value)) (PreH26 : (main_value <= 50000)) (PreH27 : (0 <= first_cost)) (PreH28 : (first_cost <= 3201)) (PreH29 : (0 <= second_cost)) (PreH30 : (second_cost <= 3201)) (PreH31 : (0 <= first_value)) (PreH32 : (first_value <= 50000)) (PreH33 : (0 <= second_value)) (PreH34 : (second_value <= 50000)) (PreH35 : (has_main = 1)) (PreH36 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH37 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH38 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH39 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH40 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  ((( &( "value" ) )) # Int  |-> main_value)
  **  ((( &( "cost" ) )) # Int  |-> main_cost)
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "option" ) )) # Int  |-> option_2)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ ((main_cost + first_cost ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (main_cost + first_cost )) ”
.

Definition maximize_shopping_value_safety_wit_54 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (option_2 = 1)) (PreH2 : (option_2 < 4)) (PreH3 : (1 <= budget)) (PreH4 : (budget <= 32000)) (PreH5 : (1 <= item_count)) (PreH6 : (item_count <= 60)) (PreH7 : (capacity = (budget ÷ 10 ))) (PreH8 : (0 <= capacity)) (PreH9 : (capacity <= 3200)) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH11 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH12 : (0 <= item)) (PreH13 : (item < item_count)) (PreH14 : (0 <= money)) (PreH15 : (money <= capacity)) (PreH16 : (0 <= option_2)) (PreH17 : (option_2 <= 4)) (PreH18 : (0 <= best)) (PreH19 : (best <= (150000 * (item + 1 ) ))) (PreH20 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH21 : (0 <= main_cost)) (PreH22 : (main_cost <= 1000)) (PreH23 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH24 : (0 <= main_value)) (PreH25 : (main_value <= 50000)) (PreH26 : (0 <= first_cost)) (PreH27 : (first_cost <= 3201)) (PreH28 : (0 <= second_cost)) (PreH29 : (second_cost <= 3201)) (PreH30 : (0 <= first_value)) (PreH31 : (first_value <= 50000)) (PreH32 : (0 <= second_value)) (PreH33 : (second_value <= 50000)) (PreH34 : (has_main = 1)) (PreH35 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH36 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH37 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH38 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH39 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  ((( &( "value" ) )) # Int  |-> main_value)
  **  ((( &( "cost" ) )) # Int  |-> (main_cost + first_cost ))
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "option" ) )) # Int  |-> option_2)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ ((main_value + first_value ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (main_value + first_value )) ”
.

Definition maximize_shopping_value_safety_wit_55 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (option_2 = 3)) (PreH2 : (option_2 <> 1)) (PreH3 : (option_2 < 4)) (PreH4 : (1 <= budget)) (PreH5 : (budget <= 32000)) (PreH6 : (1 <= item_count)) (PreH7 : (item_count <= 60)) (PreH8 : (capacity = (budget ÷ 10 ))) (PreH9 : (0 <= capacity)) (PreH10 : (capacity <= 3200)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH12 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH13 : (0 <= item)) (PreH14 : (item < item_count)) (PreH15 : (0 <= money)) (PreH16 : (money <= capacity)) (PreH17 : (0 <= option_2)) (PreH18 : (option_2 <= 4)) (PreH19 : (0 <= best)) (PreH20 : (best <= (150000 * (item + 1 ) ))) (PreH21 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH22 : (0 <= main_cost)) (PreH23 : (main_cost <= 1000)) (PreH24 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH25 : (0 <= main_value)) (PreH26 : (main_value <= 50000)) (PreH27 : (0 <= first_cost)) (PreH28 : (first_cost <= 3201)) (PreH29 : (0 <= second_cost)) (PreH30 : (second_cost <= 3201)) (PreH31 : (0 <= first_value)) (PreH32 : (first_value <= 50000)) (PreH33 : (0 <= second_value)) (PreH34 : (second_value <= 50000)) (PreH35 : (has_main = 1)) (PreH36 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH37 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH38 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH39 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH40 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  ((( &( "value" ) )) # Int  |-> main_value)
  **  ((( &( "cost" ) )) # Int  |-> (main_cost + first_cost ))
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "option" ) )) # Int  |-> option_2)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ ((main_value + first_value ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (main_value + first_value )) ”
.

Definition maximize_shopping_value_safety_wit_56 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (option_2 = 1)) (PreH2 : (option_2 < 4)) (PreH3 : (1 <= budget)) (PreH4 : (budget <= 32000)) (PreH5 : (1 <= item_count)) (PreH6 : (item_count <= 60)) (PreH7 : (capacity = (budget ÷ 10 ))) (PreH8 : (0 <= capacity)) (PreH9 : (capacity <= 3200)) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH11 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH12 : (0 <= item)) (PreH13 : (item < item_count)) (PreH14 : (0 <= money)) (PreH15 : (money <= capacity)) (PreH16 : (0 <= option_2)) (PreH17 : (option_2 <= 4)) (PreH18 : (0 <= best)) (PreH19 : (best <= (150000 * (item + 1 ) ))) (PreH20 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH21 : (0 <= main_cost)) (PreH22 : (main_cost <= 1000)) (PreH23 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH24 : (0 <= main_value)) (PreH25 : (main_value <= 50000)) (PreH26 : (0 <= first_cost)) (PreH27 : (first_cost <= 3201)) (PreH28 : (0 <= second_cost)) (PreH29 : (second_cost <= 3201)) (PreH30 : (0 <= first_value)) (PreH31 : (first_value <= 50000)) (PreH32 : (0 <= second_value)) (PreH33 : (second_value <= 50000)) (PreH34 : (has_main = 1)) (PreH35 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH36 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH37 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH38 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH39 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  ((( &( "value" ) )) # Int  |-> (main_value + first_value ))
  **  ((( &( "cost" ) )) # Int  |-> (main_cost + first_cost ))
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "option" ) )) # Int  |-> option_2)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition maximize_shopping_value_safety_wit_57 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (option_2 = 3)) (PreH2 : (option_2 <> 1)) (PreH3 : (option_2 < 4)) (PreH4 : (1 <= budget)) (PreH5 : (budget <= 32000)) (PreH6 : (1 <= item_count)) (PreH7 : (item_count <= 60)) (PreH8 : (capacity = (budget ÷ 10 ))) (PreH9 : (0 <= capacity)) (PreH10 : (capacity <= 3200)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH12 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH13 : (0 <= item)) (PreH14 : (item < item_count)) (PreH15 : (0 <= money)) (PreH16 : (money <= capacity)) (PreH17 : (0 <= option_2)) (PreH18 : (option_2 <= 4)) (PreH19 : (0 <= best)) (PreH20 : (best <= (150000 * (item + 1 ) ))) (PreH21 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH22 : (0 <= main_cost)) (PreH23 : (main_cost <= 1000)) (PreH24 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH25 : (0 <= main_value)) (PreH26 : (main_value <= 50000)) (PreH27 : (0 <= first_cost)) (PreH28 : (first_cost <= 3201)) (PreH29 : (0 <= second_cost)) (PreH30 : (second_cost <= 3201)) (PreH31 : (0 <= first_value)) (PreH32 : (first_value <= 50000)) (PreH33 : (0 <= second_value)) (PreH34 : (second_value <= 50000)) (PreH35 : (has_main = 1)) (PreH36 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH37 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH38 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH39 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH40 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  ((( &( "value" ) )) # Int  |-> (main_value + first_value ))
  **  ((( &( "cost" ) )) # Int  |-> (main_cost + first_cost ))
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "option" ) )) # Int  |-> option_2)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition maximize_shopping_value_safety_wit_58 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (option_2 <> 3)) (PreH2 : (option_2 <> 1)) (PreH3 : (option_2 < 4)) (PreH4 : (1 <= budget)) (PreH5 : (budget <= 32000)) (PreH6 : (1 <= item_count)) (PreH7 : (item_count <= 60)) (PreH8 : (capacity = (budget ÷ 10 ))) (PreH9 : (0 <= capacity)) (PreH10 : (capacity <= 3200)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH12 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH13 : (0 <= item)) (PreH14 : (item < item_count)) (PreH15 : (0 <= money)) (PreH16 : (money <= capacity)) (PreH17 : (0 <= option_2)) (PreH18 : (option_2 <= 4)) (PreH19 : (0 <= best)) (PreH20 : (best <= (150000 * (item + 1 ) ))) (PreH21 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH22 : (0 <= main_cost)) (PreH23 : (main_cost <= 1000)) (PreH24 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH25 : (0 <= main_value)) (PreH26 : (main_value <= 50000)) (PreH27 : (0 <= first_cost)) (PreH28 : (first_cost <= 3201)) (PreH29 : (0 <= second_cost)) (PreH30 : (second_cost <= 3201)) (PreH31 : (0 <= first_value)) (PreH32 : (first_value <= 50000)) (PreH33 : (0 <= second_value)) (PreH34 : (second_value <= 50000)) (PreH35 : (has_main = 1)) (PreH36 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH37 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH38 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH39 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH40 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  ((( &( "value" ) )) # Int  |-> main_value)
  **  ((( &( "cost" ) )) # Int  |-> main_cost)
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "option" ) )) # Int  |-> option_2)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition maximize_shopping_value_safety_wit_59 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (option_2 = 2)) (PreH2 : (option_2 = 1)) (PreH3 : (option_2 < 4)) (PreH4 : (1 <= budget)) (PreH5 : (budget <= 32000)) (PreH6 : (1 <= item_count)) (PreH7 : (item_count <= 60)) (PreH8 : (capacity = (budget ÷ 10 ))) (PreH9 : (0 <= capacity)) (PreH10 : (capacity <= 3200)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH12 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH13 : (0 <= item)) (PreH14 : (item < item_count)) (PreH15 : (0 <= money)) (PreH16 : (money <= capacity)) (PreH17 : (0 <= option_2)) (PreH18 : (option_2 <= 4)) (PreH19 : (0 <= best)) (PreH20 : (best <= (150000 * (item + 1 ) ))) (PreH21 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH22 : (0 <= main_cost)) (PreH23 : (main_cost <= 1000)) (PreH24 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH25 : (0 <= main_value)) (PreH26 : (main_value <= 50000)) (PreH27 : (0 <= first_cost)) (PreH28 : (first_cost <= 3201)) (PreH29 : (0 <= second_cost)) (PreH30 : (second_cost <= 3201)) (PreH31 : (0 <= first_value)) (PreH32 : (first_value <= 50000)) (PreH33 : (0 <= second_value)) (PreH34 : (second_value <= 50000)) (PreH35 : (has_main = 1)) (PreH36 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH37 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH38 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH39 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH40 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  ((( &( "value" ) )) # Int  |-> (main_value + first_value ))
  **  ((( &( "cost" ) )) # Int  |-> (main_cost + first_cost ))
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "option" ) )) # Int  |-> option_2)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ False ”
.

Definition maximize_shopping_value_safety_wit_60 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (option_2 = 2)) (PreH2 : (option_2 = 3)) (PreH3 : (option_2 <> 1)) (PreH4 : (option_2 < 4)) (PreH5 : (1 <= budget)) (PreH6 : (budget <= 32000)) (PreH7 : (1 <= item_count)) (PreH8 : (item_count <= 60)) (PreH9 : (capacity = (budget ÷ 10 ))) (PreH10 : (0 <= capacity)) (PreH11 : (capacity <= 3200)) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH13 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH14 : (0 <= item)) (PreH15 : (item < item_count)) (PreH16 : (0 <= money)) (PreH17 : (money <= capacity)) (PreH18 : (0 <= option_2)) (PreH19 : (option_2 <= 4)) (PreH20 : (0 <= best)) (PreH21 : (best <= (150000 * (item + 1 ) ))) (PreH22 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH23 : (0 <= main_cost)) (PreH24 : (main_cost <= 1000)) (PreH25 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH26 : (0 <= main_value)) (PreH27 : (main_value <= 50000)) (PreH28 : (0 <= first_cost)) (PreH29 : (first_cost <= 3201)) (PreH30 : (0 <= second_cost)) (PreH31 : (second_cost <= 3201)) (PreH32 : (0 <= first_value)) (PreH33 : (first_value <= 50000)) (PreH34 : (0 <= second_value)) (PreH35 : (second_value <= 50000)) (PreH36 : (has_main = 1)) (PreH37 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH38 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH39 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH40 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH41 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  ((( &( "value" ) )) # Int  |-> (main_value + first_value ))
  **  ((( &( "cost" ) )) # Int  |-> (main_cost + first_cost ))
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "option" ) )) # Int  |-> option_2)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ False ”
.

Definition maximize_shopping_value_safety_wit_61 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (option_2 <> 2)) (PreH2 : (option_2 <> 3)) (PreH3 : (option_2 <> 1)) (PreH4 : (option_2 < 4)) (PreH5 : (1 <= budget)) (PreH6 : (budget <= 32000)) (PreH7 : (1 <= item_count)) (PreH8 : (item_count <= 60)) (PreH9 : (capacity = (budget ÷ 10 ))) (PreH10 : (0 <= capacity)) (PreH11 : (capacity <= 3200)) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH13 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH14 : (0 <= item)) (PreH15 : (item < item_count)) (PreH16 : (0 <= money)) (PreH17 : (money <= capacity)) (PreH18 : (0 <= option_2)) (PreH19 : (option_2 <= 4)) (PreH20 : (0 <= best)) (PreH21 : (best <= (150000 * (item + 1 ) ))) (PreH22 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH23 : (0 <= main_cost)) (PreH24 : (main_cost <= 1000)) (PreH25 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH26 : (0 <= main_value)) (PreH27 : (main_value <= 50000)) (PreH28 : (0 <= first_cost)) (PreH29 : (first_cost <= 3201)) (PreH30 : (0 <= second_cost)) (PreH31 : (second_cost <= 3201)) (PreH32 : (0 <= first_value)) (PreH33 : (first_value <= 50000)) (PreH34 : (0 <= second_value)) (PreH35 : (second_value <= 50000)) (PreH36 : (has_main = 1)) (PreH37 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH38 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH39 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH40 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH41 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  ((( &( "value" ) )) # Int  |-> main_value)
  **  ((( &( "cost" ) )) # Int  |-> main_cost)
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "option" ) )) # Int  |-> option_2)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition maximize_shopping_value_safety_wit_62 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (option_2 <> 2)) (PreH2 : (option_2 = 3)) (PreH3 : (option_2 <> 1)) (PreH4 : (option_2 < 4)) (PreH5 : (1 <= budget)) (PreH6 : (budget <= 32000)) (PreH7 : (1 <= item_count)) (PreH8 : (item_count <= 60)) (PreH9 : (capacity = (budget ÷ 10 ))) (PreH10 : (0 <= capacity)) (PreH11 : (capacity <= 3200)) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH13 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH14 : (0 <= item)) (PreH15 : (item < item_count)) (PreH16 : (0 <= money)) (PreH17 : (money <= capacity)) (PreH18 : (0 <= option_2)) (PreH19 : (option_2 <= 4)) (PreH20 : (0 <= best)) (PreH21 : (best <= (150000 * (item + 1 ) ))) (PreH22 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH23 : (0 <= main_cost)) (PreH24 : (main_cost <= 1000)) (PreH25 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH26 : (0 <= main_value)) (PreH27 : (main_value <= 50000)) (PreH28 : (0 <= first_cost)) (PreH29 : (first_cost <= 3201)) (PreH30 : (0 <= second_cost)) (PreH31 : (second_cost <= 3201)) (PreH32 : (0 <= first_value)) (PreH33 : (first_value <= 50000)) (PreH34 : (0 <= second_value)) (PreH35 : (second_value <= 50000)) (PreH36 : (has_main = 1)) (PreH37 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH38 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH39 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH40 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH41 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  ((( &( "value" ) )) # Int  |-> (main_value + first_value ))
  **  ((( &( "cost" ) )) # Int  |-> (main_cost + first_cost ))
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "option" ) )) # Int  |-> option_2)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition maximize_shopping_value_safety_wit_63 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (option_2 <> 2)) (PreH2 : (option_2 = 1)) (PreH3 : (option_2 < 4)) (PreH4 : (1 <= budget)) (PreH5 : (budget <= 32000)) (PreH6 : (1 <= item_count)) (PreH7 : (item_count <= 60)) (PreH8 : (capacity = (budget ÷ 10 ))) (PreH9 : (0 <= capacity)) (PreH10 : (capacity <= 3200)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH12 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH13 : (0 <= item)) (PreH14 : (item < item_count)) (PreH15 : (0 <= money)) (PreH16 : (money <= capacity)) (PreH17 : (0 <= option_2)) (PreH18 : (option_2 <= 4)) (PreH19 : (0 <= best)) (PreH20 : (best <= (150000 * (item + 1 ) ))) (PreH21 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH22 : (0 <= main_cost)) (PreH23 : (main_cost <= 1000)) (PreH24 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH25 : (0 <= main_value)) (PreH26 : (main_value <= 50000)) (PreH27 : (0 <= first_cost)) (PreH28 : (first_cost <= 3201)) (PreH29 : (0 <= second_cost)) (PreH30 : (second_cost <= 3201)) (PreH31 : (0 <= first_value)) (PreH32 : (first_value <= 50000)) (PreH33 : (0 <= second_value)) (PreH34 : (second_value <= 50000)) (PreH35 : (has_main = 1)) (PreH36 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH37 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH38 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH39 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH40 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  ((( &( "value" ) )) # Int  |-> (main_value + first_value ))
  **  ((( &( "cost" ) )) # Int  |-> (main_cost + first_cost ))
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "option" ) )) # Int  |-> option_2)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition maximize_shopping_value_safety_wit_64 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (option_2 = 3)) (PreH2 : (option_2 <> 2)) (PreH3 : (option_2 <> 3)) (PreH4 : (option_2 <> 1)) (PreH5 : (option_2 < 4)) (PreH6 : (1 <= budget)) (PreH7 : (budget <= 32000)) (PreH8 : (1 <= item_count)) (PreH9 : (item_count <= 60)) (PreH10 : (capacity = (budget ÷ 10 ))) (PreH11 : (0 <= capacity)) (PreH12 : (capacity <= 3200)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH14 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH15 : (0 <= item)) (PreH16 : (item < item_count)) (PreH17 : (0 <= money)) (PreH18 : (money <= capacity)) (PreH19 : (0 <= option_2)) (PreH20 : (option_2 <= 4)) (PreH21 : (0 <= best)) (PreH22 : (best <= (150000 * (item + 1 ) ))) (PreH23 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH24 : (0 <= main_cost)) (PreH25 : (main_cost <= 1000)) (PreH26 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH27 : (0 <= main_value)) (PreH28 : (main_value <= 50000)) (PreH29 : (0 <= first_cost)) (PreH30 : (first_cost <= 3201)) (PreH31 : (0 <= second_cost)) (PreH32 : (second_cost <= 3201)) (PreH33 : (0 <= first_value)) (PreH34 : (first_value <= 50000)) (PreH35 : (0 <= second_value)) (PreH36 : (second_value <= 50000)) (PreH37 : (has_main = 1)) (PreH38 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH39 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH40 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH41 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH42 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  ((( &( "value" ) )) # Int  |-> main_value)
  **  ((( &( "cost" ) )) # Int  |-> main_cost)
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "option" ) )) # Int  |-> option_2)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ False ”
.

Definition maximize_shopping_value_safety_wit_65 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (option_2 <> 3)) (PreH2 : (option_2 <> 2)) (PreH3 : (option_2 = 3)) (PreH4 : (option_2 <> 1)) (PreH5 : (option_2 < 4)) (PreH6 : (1 <= budget)) (PreH7 : (budget <= 32000)) (PreH8 : (1 <= item_count)) (PreH9 : (item_count <= 60)) (PreH10 : (capacity = (budget ÷ 10 ))) (PreH11 : (0 <= capacity)) (PreH12 : (capacity <= 3200)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH14 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH15 : (0 <= item)) (PreH16 : (item < item_count)) (PreH17 : (0 <= money)) (PreH18 : (money <= capacity)) (PreH19 : (0 <= option_2)) (PreH20 : (option_2 <= 4)) (PreH21 : (0 <= best)) (PreH22 : (best <= (150000 * (item + 1 ) ))) (PreH23 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH24 : (0 <= main_cost)) (PreH25 : (main_cost <= 1000)) (PreH26 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH27 : (0 <= main_value)) (PreH28 : (main_value <= 50000)) (PreH29 : (0 <= first_cost)) (PreH30 : (first_cost <= 3201)) (PreH31 : (0 <= second_cost)) (PreH32 : (second_cost <= 3201)) (PreH33 : (0 <= first_value)) (PreH34 : (first_value <= 50000)) (PreH35 : (0 <= second_value)) (PreH36 : (second_value <= 50000)) (PreH37 : (has_main = 1)) (PreH38 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH39 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH40 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH41 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH42 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  ((( &( "value" ) )) # Int  |-> (main_value + first_value ))
  **  ((( &( "cost" ) )) # Int  |-> (main_cost + first_cost ))
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "option" ) )) # Int  |-> option_2)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ False ”
.

Definition maximize_shopping_value_safety_wit_66 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (option_2 = 3)) (PreH2 : (option_2 <> 2)) (PreH3 : (option_2 = 1)) (PreH4 : (option_2 < 4)) (PreH5 : (1 <= budget)) (PreH6 : (budget <= 32000)) (PreH7 : (1 <= item_count)) (PreH8 : (item_count <= 60)) (PreH9 : (capacity = (budget ÷ 10 ))) (PreH10 : (0 <= capacity)) (PreH11 : (capacity <= 3200)) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH13 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH14 : (0 <= item)) (PreH15 : (item < item_count)) (PreH16 : (0 <= money)) (PreH17 : (money <= capacity)) (PreH18 : (0 <= option_2)) (PreH19 : (option_2 <= 4)) (PreH20 : (0 <= best)) (PreH21 : (best <= (150000 * (item + 1 ) ))) (PreH22 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH23 : (0 <= main_cost)) (PreH24 : (main_cost <= 1000)) (PreH25 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH26 : (0 <= main_value)) (PreH27 : (main_value <= 50000)) (PreH28 : (0 <= first_cost)) (PreH29 : (first_cost <= 3201)) (PreH30 : (0 <= second_cost)) (PreH31 : (second_cost <= 3201)) (PreH32 : (0 <= first_value)) (PreH33 : (first_value <= 50000)) (PreH34 : (0 <= second_value)) (PreH35 : (second_value <= 50000)) (PreH36 : (has_main = 1)) (PreH37 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH38 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH39 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH40 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH41 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  ((( &( "value" ) )) # Int  |-> (main_value + first_value ))
  **  ((( &( "cost" ) )) # Int  |-> (main_cost + first_cost ))
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "option" ) )) # Int  |-> option_2)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ False ”
.

Definition maximize_shopping_value_safety_wit_67 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (option_2 = 2)) (PreH2 : (option_2 <> 3)) (PreH3 : (option_2 <> 1)) (PreH4 : (option_2 < 4)) (PreH5 : (1 <= budget)) (PreH6 : (budget <= 32000)) (PreH7 : (1 <= item_count)) (PreH8 : (item_count <= 60)) (PreH9 : (capacity = (budget ÷ 10 ))) (PreH10 : (0 <= capacity)) (PreH11 : (capacity <= 3200)) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH13 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH14 : (0 <= item)) (PreH15 : (item < item_count)) (PreH16 : (0 <= money)) (PreH17 : (money <= capacity)) (PreH18 : (0 <= option_2)) (PreH19 : (option_2 <= 4)) (PreH20 : (0 <= best)) (PreH21 : (best <= (150000 * (item + 1 ) ))) (PreH22 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH23 : (0 <= main_cost)) (PreH24 : (main_cost <= 1000)) (PreH25 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH26 : (0 <= main_value)) (PreH27 : (main_value <= 50000)) (PreH28 : (0 <= first_cost)) (PreH29 : (first_cost <= 3201)) (PreH30 : (0 <= second_cost)) (PreH31 : (second_cost <= 3201)) (PreH32 : (0 <= first_value)) (PreH33 : (first_value <= 50000)) (PreH34 : (0 <= second_value)) (PreH35 : (second_value <= 50000)) (PreH36 : (has_main = 1)) (PreH37 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH38 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH39 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH40 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH41 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  ((( &( "value" ) )) # Int  |-> main_value)
  **  ((( &( "cost" ) )) # Int  |-> main_cost)
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "option" ) )) # Int  |-> option_2)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ ((main_cost + second_cost ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (main_cost + second_cost )) ”
.

Definition maximize_shopping_value_safety_wit_68 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (option_2 = 3)) (PreH2 : (option_2 <> 2)) (PreH3 : (option_2 = 3)) (PreH4 : (option_2 <> 1)) (PreH5 : (option_2 < 4)) (PreH6 : (1 <= budget)) (PreH7 : (budget <= 32000)) (PreH8 : (1 <= item_count)) (PreH9 : (item_count <= 60)) (PreH10 : (capacity = (budget ÷ 10 ))) (PreH11 : (0 <= capacity)) (PreH12 : (capacity <= 3200)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH14 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH15 : (0 <= item)) (PreH16 : (item < item_count)) (PreH17 : (0 <= money)) (PreH18 : (money <= capacity)) (PreH19 : (0 <= option_2)) (PreH20 : (option_2 <= 4)) (PreH21 : (0 <= best)) (PreH22 : (best <= (150000 * (item + 1 ) ))) (PreH23 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH24 : (0 <= main_cost)) (PreH25 : (main_cost <= 1000)) (PreH26 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH27 : (0 <= main_value)) (PreH28 : (main_value <= 50000)) (PreH29 : (0 <= first_cost)) (PreH30 : (first_cost <= 3201)) (PreH31 : (0 <= second_cost)) (PreH32 : (second_cost <= 3201)) (PreH33 : (0 <= first_value)) (PreH34 : (first_value <= 50000)) (PreH35 : (0 <= second_value)) (PreH36 : (second_value <= 50000)) (PreH37 : (has_main = 1)) (PreH38 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH39 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH40 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH41 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH42 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  ((( &( "value" ) )) # Int  |-> (main_value + first_value ))
  **  ((( &( "cost" ) )) # Int  |-> (main_cost + first_cost ))
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "option" ) )) # Int  |-> option_2)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (((main_cost + first_cost ) + second_cost ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((main_cost + first_cost ) + second_cost )) ”
.

Definition maximize_shopping_value_safety_wit_69 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (option_2 = 2)) (PreH2 : (option_2 <> 3)) (PreH3 : (option_2 <> 1)) (PreH4 : (option_2 < 4)) (PreH5 : (1 <= budget)) (PreH6 : (budget <= 32000)) (PreH7 : (1 <= item_count)) (PreH8 : (item_count <= 60)) (PreH9 : (capacity = (budget ÷ 10 ))) (PreH10 : (0 <= capacity)) (PreH11 : (capacity <= 3200)) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH13 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH14 : (0 <= item)) (PreH15 : (item < item_count)) (PreH16 : (0 <= money)) (PreH17 : (money <= capacity)) (PreH18 : (0 <= option_2)) (PreH19 : (option_2 <= 4)) (PreH20 : (0 <= best)) (PreH21 : (best <= (150000 * (item + 1 ) ))) (PreH22 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH23 : (0 <= main_cost)) (PreH24 : (main_cost <= 1000)) (PreH25 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH26 : (0 <= main_value)) (PreH27 : (main_value <= 50000)) (PreH28 : (0 <= first_cost)) (PreH29 : (first_cost <= 3201)) (PreH30 : (0 <= second_cost)) (PreH31 : (second_cost <= 3201)) (PreH32 : (0 <= first_value)) (PreH33 : (first_value <= 50000)) (PreH34 : (0 <= second_value)) (PreH35 : (second_value <= 50000)) (PreH36 : (has_main = 1)) (PreH37 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH38 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH39 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH40 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH41 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  ((( &( "value" ) )) # Int  |-> main_value)
  **  ((( &( "cost" ) )) # Int  |-> (main_cost + second_cost ))
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "option" ) )) # Int  |-> option_2)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ ((main_value + second_value ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (main_value + second_value )) ”
.

Definition maximize_shopping_value_safety_wit_70 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (option_2 = 3)) (PreH2 : (option_2 <> 2)) (PreH3 : (option_2 = 3)) (PreH4 : (option_2 <> 1)) (PreH5 : (option_2 < 4)) (PreH6 : (1 <= budget)) (PreH7 : (budget <= 32000)) (PreH8 : (1 <= item_count)) (PreH9 : (item_count <= 60)) (PreH10 : (capacity = (budget ÷ 10 ))) (PreH11 : (0 <= capacity)) (PreH12 : (capacity <= 3200)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH14 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH15 : (0 <= item)) (PreH16 : (item < item_count)) (PreH17 : (0 <= money)) (PreH18 : (money <= capacity)) (PreH19 : (0 <= option_2)) (PreH20 : (option_2 <= 4)) (PreH21 : (0 <= best)) (PreH22 : (best <= (150000 * (item + 1 ) ))) (PreH23 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH24 : (0 <= main_cost)) (PreH25 : (main_cost <= 1000)) (PreH26 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH27 : (0 <= main_value)) (PreH28 : (main_value <= 50000)) (PreH29 : (0 <= first_cost)) (PreH30 : (first_cost <= 3201)) (PreH31 : (0 <= second_cost)) (PreH32 : (second_cost <= 3201)) (PreH33 : (0 <= first_value)) (PreH34 : (first_value <= 50000)) (PreH35 : (0 <= second_value)) (PreH36 : (second_value <= 50000)) (PreH37 : (has_main = 1)) (PreH38 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH39 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH40 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH41 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH42 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  ((( &( "value" ) )) # Int  |-> (main_value + first_value ))
  **  ((( &( "cost" ) )) # Int  |-> ((main_cost + first_cost ) + second_cost ))
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "option" ) )) # Int  |-> option_2)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (((main_value + first_value ) + second_value ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((main_value + first_value ) + second_value )) ”
.

Definition maximize_shopping_value_safety_wit_71 :=
(
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : ((main_cost + second_cost ) <= money)) (PreH2 : (option_2 = 2)) (PreH3 : (option_2 <> 3)) (PreH4 : (option_2 <> 1)) (PreH5 : (option_2 < 4)) (PreH6 : (1 <= budget)) (PreH7 : (budget <= 32000)) (PreH8 : (1 <= item_count)) (PreH9 : (item_count <= 60)) (PreH10 : (capacity = (budget ÷ 10 ))) (PreH11 : (0 <= capacity)) (PreH12 : (capacity <= 3200)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH14 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH15 : (0 <= item)) (PreH16 : (item < item_count)) (PreH17 : (0 <= money)) (PreH18 : (money <= capacity)) (PreH19 : (0 <= option_2)) (PreH20 : (option_2 <= 4)) (PreH21 : (0 <= best)) (PreH22 : (best <= (150000 * (item + 1 ) ))) (PreH23 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH24 : (0 <= main_cost)) (PreH25 : (main_cost <= 1000)) (PreH26 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH27 : (0 <= main_value)) (PreH28 : (main_value <= 50000)) (PreH29 : (0 <= first_cost)) (PreH30 : (first_cost <= 3201)) (PreH31 : (0 <= second_cost)) (PreH32 : (second_cost <= 3201)) (PreH33 : (0 <= first_value)) (PreH34 : (first_value <= 50000)) (PreH35 : (0 <= second_value)) (PreH36 : (second_value <= 50000)) (PreH37 : (has_main = 1)) (PreH38 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH39 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH40 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH41 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH42 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full dp 61 3201 table )
  **  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "value" ) )) # Int  |-> (main_value + second_value ))
  **  ((( &( "cost" ) )) # Int  |-> (main_cost + second_cost ))
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "option" ) )) # Int  |-> option_2)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
|--
  “ (((main_value + second_value ) + ((@Znth Z) ((money - (main_cost + second_cost ) )) ((Znth item table inhabitant)) (0)) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((main_value + second_value ) + ((@Znth Z) ((money - (main_cost + second_cost ) )) ((Znth item table inhabitant)) (0)) )) ”
) \/
(
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : ((main_cost + second_cost ) <= money)) (PreH2 : (option_2 = 2)) (PreH3 : (option_2 <> 3)) (PreH4 : (option_2 <> 1)) (PreH5 : (option_2 < 4)) (PreH6 : (1 <= budget)) (PreH7 : (budget <= 32000)) (PreH8 : (1 <= item_count)) (PreH9 : (item_count <= 60)) (PreH10 : (capacity = (budget ÷ 10 ))) (PreH11 : (0 <= capacity)) (PreH12 : (capacity <= 3200)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH14 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH15 : (0 <= item)) (PreH16 : (item < item_count)) (PreH17 : (0 <= money)) (PreH18 : (money <= capacity)) (PreH19 : (0 <= option_2)) (PreH20 : (option_2 <= 4)) (PreH21 : (0 <= best)) (PreH22 : (best <= (150000 * (item + 1 ) ))) (PreH23 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH24 : (0 <= main_cost)) (PreH25 : (main_cost <= 1000)) (PreH26 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH27 : (0 <= main_value)) (PreH28 : (main_value <= 50000)) (PreH29 : (0 <= first_cost)) (PreH30 : (first_cost <= 3201)) (PreH31 : (0 <= second_cost)) (PreH32 : (second_cost <= 3201)) (PreH33 : (0 <= first_value)) (PreH34 : (first_value <= 50000)) (PreH35 : (0 <= second_value)) (PreH36 : (second_value <= 50000)) (PreH37 : (has_main = 1)) (PreH38 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH39 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH40 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH41 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH42 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full dp 61 3201 table )
  **  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "value" ) )) # Int  |-> (main_value + second_value ))
  **  ((( &( "cost" ) )) # Int  |-> (main_cost + second_cost ))
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "option" ) )) # Int  |-> option_2)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
|--
  “ (((main_value + second_value ) + ((@Znth Z) ((money - (main_cost + second_cost ) )) ((Znth item table inhabitant)) (0)) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((main_value + second_value ) + ((@Znth Z) ((money - (main_cost + second_cost ) )) ((Znth item table inhabitant)) (0)) )) ”
).

Definition maximize_shopping_value_safety_wit_71_split_goal_1 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : ((main_cost + second_cost ) <= money)) (PreH2 : (option_2 = 2)) (PreH3 : (option_2 <> 3)) (PreH4 : (option_2 <> 1)) (PreH5 : (option_2 < 4)) (PreH6 : (1 <= budget)) (PreH7 : (budget <= 32000)) (PreH8 : (1 <= item_count)) (PreH9 : (item_count <= 60)) (PreH10 : (capacity = (budget ÷ 10 ))) (PreH11 : (0 <= capacity)) (PreH12 : (capacity <= 3200)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH14 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH15 : (0 <= item)) (PreH16 : (item < item_count)) (PreH17 : (0 <= money)) (PreH18 : (money <= capacity)) (PreH19 : (0 <= option_2)) (PreH20 : (option_2 <= 4)) (PreH21 : (0 <= best)) (PreH22 : (best <= (150000 * (item + 1 ) ))) (PreH23 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH24 : (0 <= main_cost)) (PreH25 : (main_cost <= 1000)) (PreH26 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH27 : (0 <= main_value)) (PreH28 : (main_value <= 50000)) (PreH29 : (0 <= first_cost)) (PreH30 : (first_cost <= 3201)) (PreH31 : (0 <= second_cost)) (PreH32 : (second_cost <= 3201)) (PreH33 : (0 <= first_value)) (PreH34 : (first_value <= 50000)) (PreH35 : (0 <= second_value)) (PreH36 : (second_value <= 50000)) (PreH37 : (has_main = 1)) (PreH38 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH39 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH40 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH41 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH42 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full dp 61 3201 table )
  **  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "value" ) )) # Int  |-> (main_value + second_value ))
  **  ((( &( "cost" ) )) # Int  |-> (main_cost + second_cost ))
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "option" ) )) # Int  |-> option_2)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
|--
  “ (((main_value + second_value ) + ((@Znth Z) ((money - (main_cost + second_cost ) )) ((Znth item table inhabitant)) (0)) ) <= INT_MAX) ”
.

Definition maximize_shopping_value_safety_wit_71_split_goal_2 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : ((main_cost + second_cost ) <= money)) (PreH2 : (option_2 = 2)) (PreH3 : (option_2 <> 3)) (PreH4 : (option_2 <> 1)) (PreH5 : (option_2 < 4)) (PreH6 : (1 <= budget)) (PreH7 : (budget <= 32000)) (PreH8 : (1 <= item_count)) (PreH9 : (item_count <= 60)) (PreH10 : (capacity = (budget ÷ 10 ))) (PreH11 : (0 <= capacity)) (PreH12 : (capacity <= 3200)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH14 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH15 : (0 <= item)) (PreH16 : (item < item_count)) (PreH17 : (0 <= money)) (PreH18 : (money <= capacity)) (PreH19 : (0 <= option_2)) (PreH20 : (option_2 <= 4)) (PreH21 : (0 <= best)) (PreH22 : (best <= (150000 * (item + 1 ) ))) (PreH23 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH24 : (0 <= main_cost)) (PreH25 : (main_cost <= 1000)) (PreH26 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH27 : (0 <= main_value)) (PreH28 : (main_value <= 50000)) (PreH29 : (0 <= first_cost)) (PreH30 : (first_cost <= 3201)) (PreH31 : (0 <= second_cost)) (PreH32 : (second_cost <= 3201)) (PreH33 : (0 <= first_value)) (PreH34 : (first_value <= 50000)) (PreH35 : (0 <= second_value)) (PreH36 : (second_value <= 50000)) (PreH37 : (has_main = 1)) (PreH38 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH39 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH40 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH41 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH42 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full dp 61 3201 table )
  **  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "value" ) )) # Int  |-> (main_value + second_value ))
  **  ((( &( "cost" ) )) # Int  |-> (main_cost + second_cost ))
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "option" ) )) # Int  |-> option_2)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
|--
  “ ((INT_MIN) <= ((main_value + second_value ) + ((@Znth Z) ((money - (main_cost + second_cost ) )) ((Znth item table inhabitant)) (0)) )) ”
.

Definition maximize_shopping_value_safety_wit_72 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : ((main_cost + second_cost ) <= money)) (PreH2 : (option_2 = 2)) (PreH3 : (option_2 <> 3)) (PreH4 : (option_2 <> 1)) (PreH5 : (option_2 < 4)) (PreH6 : (1 <= budget)) (PreH7 : (budget <= 32000)) (PreH8 : (1 <= item_count)) (PreH9 : (item_count <= 60)) (PreH10 : (capacity = (budget ÷ 10 ))) (PreH11 : (0 <= capacity)) (PreH12 : (capacity <= 3200)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH14 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH15 : (0 <= item)) (PreH16 : (item < item_count)) (PreH17 : (0 <= money)) (PreH18 : (money <= capacity)) (PreH19 : (0 <= option_2)) (PreH20 : (option_2 <= 4)) (PreH21 : (0 <= best)) (PreH22 : (best <= (150000 * (item + 1 ) ))) (PreH23 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH24 : (0 <= main_cost)) (PreH25 : (main_cost <= 1000)) (PreH26 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH27 : (0 <= main_value)) (PreH28 : (main_value <= 50000)) (PreH29 : (0 <= first_cost)) (PreH30 : (first_cost <= 3201)) (PreH31 : (0 <= second_cost)) (PreH32 : (second_cost <= 3201)) (PreH33 : (0 <= first_value)) (PreH34 : (first_value <= 50000)) (PreH35 : (0 <= second_value)) (PreH36 : (second_value <= 50000)) (PreH37 : (has_main = 1)) (PreH38 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH39 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH40 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH41 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH42 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "value" ) )) # Int  |-> (main_value + second_value ))
  **  ((( &( "cost" ) )) # Int  |-> (main_cost + second_cost ))
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "option" ) )) # Int  |-> option_2)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ ((money - (main_cost + second_cost ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (money - (main_cost + second_cost ) )) ”
.

Definition maximize_shopping_value_safety_wit_73 :=
(
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (((main_cost + first_cost ) + second_cost ) <= money)) (PreH2 : (option_2 = 3)) (PreH3 : (option_2 <> 2)) (PreH4 : (option_2 = 3)) (PreH5 : (option_2 <> 1)) (PreH6 : (option_2 < 4)) (PreH7 : (1 <= budget)) (PreH8 : (budget <= 32000)) (PreH9 : (1 <= item_count)) (PreH10 : (item_count <= 60)) (PreH11 : (capacity = (budget ÷ 10 ))) (PreH12 : (0 <= capacity)) (PreH13 : (capacity <= 3200)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH15 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH16 : (0 <= item)) (PreH17 : (item < item_count)) (PreH18 : (0 <= money)) (PreH19 : (money <= capacity)) (PreH20 : (0 <= option_2)) (PreH21 : (option_2 <= 4)) (PreH22 : (0 <= best)) (PreH23 : (best <= (150000 * (item + 1 ) ))) (PreH24 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH25 : (0 <= main_cost)) (PreH26 : (main_cost <= 1000)) (PreH27 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH28 : (0 <= main_value)) (PreH29 : (main_value <= 50000)) (PreH30 : (0 <= first_cost)) (PreH31 : (first_cost <= 3201)) (PreH32 : (0 <= second_cost)) (PreH33 : (second_cost <= 3201)) (PreH34 : (0 <= first_value)) (PreH35 : (first_value <= 50000)) (PreH36 : (0 <= second_value)) (PreH37 : (second_value <= 50000)) (PreH38 : (has_main = 1)) (PreH39 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH40 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH41 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH42 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH43 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full dp 61 3201 table )
  **  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "value" ) )) # Int  |-> ((main_value + first_value ) + second_value ))
  **  ((( &( "cost" ) )) # Int  |-> ((main_cost + first_cost ) + second_cost ))
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "option" ) )) # Int  |-> option_2)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
|--
  “ ((((main_value + first_value ) + second_value ) + ((@Znth Z) ((money - ((main_cost + first_cost ) + second_cost ) )) ((Znth item table inhabitant)) (0)) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((main_value + first_value ) + second_value ) + ((@Znth Z) ((money - ((main_cost + first_cost ) + second_cost ) )) ((Znth item table inhabitant)) (0)) )) ”
) \/
(
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (((main_cost + first_cost ) + second_cost ) <= money)) (PreH2 : (option_2 = 3)) (PreH3 : (option_2 <> 2)) (PreH4 : (option_2 = 3)) (PreH5 : (option_2 <> 1)) (PreH6 : (option_2 < 4)) (PreH7 : (1 <= budget)) (PreH8 : (budget <= 32000)) (PreH9 : (1 <= item_count)) (PreH10 : (item_count <= 60)) (PreH11 : (capacity = (budget ÷ 10 ))) (PreH12 : (0 <= capacity)) (PreH13 : (capacity <= 3200)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH15 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH16 : (0 <= item)) (PreH17 : (item < item_count)) (PreH18 : (0 <= money)) (PreH19 : (money <= capacity)) (PreH20 : (0 <= option_2)) (PreH21 : (option_2 <= 4)) (PreH22 : (0 <= best)) (PreH23 : (best <= (150000 * (item + 1 ) ))) (PreH24 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH25 : (0 <= main_cost)) (PreH26 : (main_cost <= 1000)) (PreH27 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH28 : (0 <= main_value)) (PreH29 : (main_value <= 50000)) (PreH30 : (0 <= first_cost)) (PreH31 : (first_cost <= 3201)) (PreH32 : (0 <= second_cost)) (PreH33 : (second_cost <= 3201)) (PreH34 : (0 <= first_value)) (PreH35 : (first_value <= 50000)) (PreH36 : (0 <= second_value)) (PreH37 : (second_value <= 50000)) (PreH38 : (has_main = 1)) (PreH39 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH40 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH41 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH42 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH43 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full dp 61 3201 table )
  **  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "value" ) )) # Int  |-> ((main_value + first_value ) + second_value ))
  **  ((( &( "cost" ) )) # Int  |-> ((main_cost + first_cost ) + second_cost ))
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "option" ) )) # Int  |-> option_2)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
|--
  “ ((((main_value + first_value ) + second_value ) + ((@Znth Z) ((money - ((main_cost + first_cost ) + second_cost ) )) ((Znth item table inhabitant)) (0)) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((main_value + first_value ) + second_value ) + ((@Znth Z) ((money - ((main_cost + first_cost ) + second_cost ) )) ((Znth item table inhabitant)) (0)) )) ”
).

Definition maximize_shopping_value_safety_wit_73_split_goal_1 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (((main_cost + first_cost ) + second_cost ) <= money)) (PreH2 : (option_2 = 3)) (PreH3 : (option_2 <> 2)) (PreH4 : (option_2 = 3)) (PreH5 : (option_2 <> 1)) (PreH6 : (option_2 < 4)) (PreH7 : (1 <= budget)) (PreH8 : (budget <= 32000)) (PreH9 : (1 <= item_count)) (PreH10 : (item_count <= 60)) (PreH11 : (capacity = (budget ÷ 10 ))) (PreH12 : (0 <= capacity)) (PreH13 : (capacity <= 3200)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH15 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH16 : (0 <= item)) (PreH17 : (item < item_count)) (PreH18 : (0 <= money)) (PreH19 : (money <= capacity)) (PreH20 : (0 <= option_2)) (PreH21 : (option_2 <= 4)) (PreH22 : (0 <= best)) (PreH23 : (best <= (150000 * (item + 1 ) ))) (PreH24 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH25 : (0 <= main_cost)) (PreH26 : (main_cost <= 1000)) (PreH27 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH28 : (0 <= main_value)) (PreH29 : (main_value <= 50000)) (PreH30 : (0 <= first_cost)) (PreH31 : (first_cost <= 3201)) (PreH32 : (0 <= second_cost)) (PreH33 : (second_cost <= 3201)) (PreH34 : (0 <= first_value)) (PreH35 : (first_value <= 50000)) (PreH36 : (0 <= second_value)) (PreH37 : (second_value <= 50000)) (PreH38 : (has_main = 1)) (PreH39 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH40 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH41 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH42 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH43 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full dp 61 3201 table )
  **  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "value" ) )) # Int  |-> ((main_value + first_value ) + second_value ))
  **  ((( &( "cost" ) )) # Int  |-> ((main_cost + first_cost ) + second_cost ))
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "option" ) )) # Int  |-> option_2)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
|--
  “ ((((main_value + first_value ) + second_value ) + ((@Znth Z) ((money - ((main_cost + first_cost ) + second_cost ) )) ((Znth item table inhabitant)) (0)) ) <= INT_MAX) ”
.

Definition maximize_shopping_value_safety_wit_73_split_goal_2 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (((main_cost + first_cost ) + second_cost ) <= money)) (PreH2 : (option_2 = 3)) (PreH3 : (option_2 <> 2)) (PreH4 : (option_2 = 3)) (PreH5 : (option_2 <> 1)) (PreH6 : (option_2 < 4)) (PreH7 : (1 <= budget)) (PreH8 : (budget <= 32000)) (PreH9 : (1 <= item_count)) (PreH10 : (item_count <= 60)) (PreH11 : (capacity = (budget ÷ 10 ))) (PreH12 : (0 <= capacity)) (PreH13 : (capacity <= 3200)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH15 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH16 : (0 <= item)) (PreH17 : (item < item_count)) (PreH18 : (0 <= money)) (PreH19 : (money <= capacity)) (PreH20 : (0 <= option_2)) (PreH21 : (option_2 <= 4)) (PreH22 : (0 <= best)) (PreH23 : (best <= (150000 * (item + 1 ) ))) (PreH24 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH25 : (0 <= main_cost)) (PreH26 : (main_cost <= 1000)) (PreH27 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH28 : (0 <= main_value)) (PreH29 : (main_value <= 50000)) (PreH30 : (0 <= first_cost)) (PreH31 : (first_cost <= 3201)) (PreH32 : (0 <= second_cost)) (PreH33 : (second_cost <= 3201)) (PreH34 : (0 <= first_value)) (PreH35 : (first_value <= 50000)) (PreH36 : (0 <= second_value)) (PreH37 : (second_value <= 50000)) (PreH38 : (has_main = 1)) (PreH39 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH40 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH41 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH42 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH43 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full dp 61 3201 table )
  **  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "value" ) )) # Int  |-> ((main_value + first_value ) + second_value ))
  **  ((( &( "cost" ) )) # Int  |-> ((main_cost + first_cost ) + second_cost ))
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "option" ) )) # Int  |-> option_2)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
|--
  “ ((INT_MIN) <= (((main_value + first_value ) + second_value ) + ((@Znth Z) ((money - ((main_cost + first_cost ) + second_cost ) )) ((Znth item table inhabitant)) (0)) )) ”
.

Definition maximize_shopping_value_safety_wit_74 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (((main_cost + first_cost ) + second_cost ) <= money)) (PreH2 : (option_2 = 3)) (PreH3 : (option_2 <> 2)) (PreH4 : (option_2 = 3)) (PreH5 : (option_2 <> 1)) (PreH6 : (option_2 < 4)) (PreH7 : (1 <= budget)) (PreH8 : (budget <= 32000)) (PreH9 : (1 <= item_count)) (PreH10 : (item_count <= 60)) (PreH11 : (capacity = (budget ÷ 10 ))) (PreH12 : (0 <= capacity)) (PreH13 : (capacity <= 3200)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH15 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH16 : (0 <= item)) (PreH17 : (item < item_count)) (PreH18 : (0 <= money)) (PreH19 : (money <= capacity)) (PreH20 : (0 <= option_2)) (PreH21 : (option_2 <= 4)) (PreH22 : (0 <= best)) (PreH23 : (best <= (150000 * (item + 1 ) ))) (PreH24 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH25 : (0 <= main_cost)) (PreH26 : (main_cost <= 1000)) (PreH27 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH28 : (0 <= main_value)) (PreH29 : (main_value <= 50000)) (PreH30 : (0 <= first_cost)) (PreH31 : (first_cost <= 3201)) (PreH32 : (0 <= second_cost)) (PreH33 : (second_cost <= 3201)) (PreH34 : (0 <= first_value)) (PreH35 : (first_value <= 50000)) (PreH36 : (0 <= second_value)) (PreH37 : (second_value <= 50000)) (PreH38 : (has_main = 1)) (PreH39 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH40 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH41 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH42 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH43 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "value" ) )) # Int  |-> ((main_value + first_value ) + second_value ))
  **  ((( &( "cost" ) )) # Int  |-> ((main_cost + first_cost ) + second_cost ))
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "option" ) )) # Int  |-> option_2)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ ((money - ((main_cost + first_cost ) + second_cost ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (money - ((main_cost + first_cost ) + second_cost ) )) ”
.

Definition maximize_shopping_value_safety_wit_75 :=
(
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : ((main_cost + first_cost ) <= money)) (PreH2 : (option_2 <> 3)) (PreH3 : (option_2 <> 2)) (PreH4 : (option_2 = 1)) (PreH5 : (option_2 < 4)) (PreH6 : (1 <= budget)) (PreH7 : (budget <= 32000)) (PreH8 : (1 <= item_count)) (PreH9 : (item_count <= 60)) (PreH10 : (capacity = (budget ÷ 10 ))) (PreH11 : (0 <= capacity)) (PreH12 : (capacity <= 3200)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH14 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH15 : (0 <= item)) (PreH16 : (item < item_count)) (PreH17 : (0 <= money)) (PreH18 : (money <= capacity)) (PreH19 : (0 <= option_2)) (PreH20 : (option_2 <= 4)) (PreH21 : (0 <= best)) (PreH22 : (best <= (150000 * (item + 1 ) ))) (PreH23 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH24 : (0 <= main_cost)) (PreH25 : (main_cost <= 1000)) (PreH26 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH27 : (0 <= main_value)) (PreH28 : (main_value <= 50000)) (PreH29 : (0 <= first_cost)) (PreH30 : (first_cost <= 3201)) (PreH31 : (0 <= second_cost)) (PreH32 : (second_cost <= 3201)) (PreH33 : (0 <= first_value)) (PreH34 : (first_value <= 50000)) (PreH35 : (0 <= second_value)) (PreH36 : (second_value <= 50000)) (PreH37 : (has_main = 1)) (PreH38 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH39 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH40 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH41 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH42 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full dp 61 3201 table )
  **  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "value" ) )) # Int  |-> (main_value + first_value ))
  **  ((( &( "cost" ) )) # Int  |-> (main_cost + first_cost ))
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "option" ) )) # Int  |-> option_2)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
|--
  “ (((main_value + first_value ) + ((@Znth Z) ((money - (main_cost + first_cost ) )) ((Znth item table inhabitant)) (0)) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((main_value + first_value ) + ((@Znth Z) ((money - (main_cost + first_cost ) )) ((Znth item table inhabitant)) (0)) )) ”
) \/
(
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : ((main_cost + first_cost ) <= money)) (PreH2 : (option_2 <> 3)) (PreH3 : (option_2 <> 2)) (PreH4 : (option_2 = 1)) (PreH5 : (option_2 < 4)) (PreH6 : (1 <= budget)) (PreH7 : (budget <= 32000)) (PreH8 : (1 <= item_count)) (PreH9 : (item_count <= 60)) (PreH10 : (capacity = (budget ÷ 10 ))) (PreH11 : (0 <= capacity)) (PreH12 : (capacity <= 3200)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH14 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH15 : (0 <= item)) (PreH16 : (item < item_count)) (PreH17 : (0 <= money)) (PreH18 : (money <= capacity)) (PreH19 : (0 <= option_2)) (PreH20 : (option_2 <= 4)) (PreH21 : (0 <= best)) (PreH22 : (best <= (150000 * (item + 1 ) ))) (PreH23 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH24 : (0 <= main_cost)) (PreH25 : (main_cost <= 1000)) (PreH26 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH27 : (0 <= main_value)) (PreH28 : (main_value <= 50000)) (PreH29 : (0 <= first_cost)) (PreH30 : (first_cost <= 3201)) (PreH31 : (0 <= second_cost)) (PreH32 : (second_cost <= 3201)) (PreH33 : (0 <= first_value)) (PreH34 : (first_value <= 50000)) (PreH35 : (0 <= second_value)) (PreH36 : (second_value <= 50000)) (PreH37 : (has_main = 1)) (PreH38 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH39 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH40 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH41 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH42 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full dp 61 3201 table )
  **  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "value" ) )) # Int  |-> (main_value + first_value ))
  **  ((( &( "cost" ) )) # Int  |-> (main_cost + first_cost ))
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "option" ) )) # Int  |-> option_2)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
|--
  “ (((main_value + first_value ) + ((@Znth Z) ((money - (main_cost + first_cost ) )) ((Znth item table inhabitant)) (0)) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((main_value + first_value ) + ((@Znth Z) ((money - (main_cost + first_cost ) )) ((Znth item table inhabitant)) (0)) )) ”
).

Definition maximize_shopping_value_safety_wit_75_split_goal_1 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : ((main_cost + first_cost ) <= money)) (PreH2 : (option_2 <> 3)) (PreH3 : (option_2 <> 2)) (PreH4 : (option_2 = 1)) (PreH5 : (option_2 < 4)) (PreH6 : (1 <= budget)) (PreH7 : (budget <= 32000)) (PreH8 : (1 <= item_count)) (PreH9 : (item_count <= 60)) (PreH10 : (capacity = (budget ÷ 10 ))) (PreH11 : (0 <= capacity)) (PreH12 : (capacity <= 3200)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH14 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH15 : (0 <= item)) (PreH16 : (item < item_count)) (PreH17 : (0 <= money)) (PreH18 : (money <= capacity)) (PreH19 : (0 <= option_2)) (PreH20 : (option_2 <= 4)) (PreH21 : (0 <= best)) (PreH22 : (best <= (150000 * (item + 1 ) ))) (PreH23 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH24 : (0 <= main_cost)) (PreH25 : (main_cost <= 1000)) (PreH26 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH27 : (0 <= main_value)) (PreH28 : (main_value <= 50000)) (PreH29 : (0 <= first_cost)) (PreH30 : (first_cost <= 3201)) (PreH31 : (0 <= second_cost)) (PreH32 : (second_cost <= 3201)) (PreH33 : (0 <= first_value)) (PreH34 : (first_value <= 50000)) (PreH35 : (0 <= second_value)) (PreH36 : (second_value <= 50000)) (PreH37 : (has_main = 1)) (PreH38 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH39 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH40 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH41 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH42 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full dp 61 3201 table )
  **  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "value" ) )) # Int  |-> (main_value + first_value ))
  **  ((( &( "cost" ) )) # Int  |-> (main_cost + first_cost ))
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "option" ) )) # Int  |-> option_2)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
|--
  “ (((main_value + first_value ) + ((@Znth Z) ((money - (main_cost + first_cost ) )) ((Znth item table inhabitant)) (0)) ) <= INT_MAX) ”
.

Definition maximize_shopping_value_safety_wit_75_split_goal_2 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : ((main_cost + first_cost ) <= money)) (PreH2 : (option_2 <> 3)) (PreH3 : (option_2 <> 2)) (PreH4 : (option_2 = 1)) (PreH5 : (option_2 < 4)) (PreH6 : (1 <= budget)) (PreH7 : (budget <= 32000)) (PreH8 : (1 <= item_count)) (PreH9 : (item_count <= 60)) (PreH10 : (capacity = (budget ÷ 10 ))) (PreH11 : (0 <= capacity)) (PreH12 : (capacity <= 3200)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH14 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH15 : (0 <= item)) (PreH16 : (item < item_count)) (PreH17 : (0 <= money)) (PreH18 : (money <= capacity)) (PreH19 : (0 <= option_2)) (PreH20 : (option_2 <= 4)) (PreH21 : (0 <= best)) (PreH22 : (best <= (150000 * (item + 1 ) ))) (PreH23 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH24 : (0 <= main_cost)) (PreH25 : (main_cost <= 1000)) (PreH26 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH27 : (0 <= main_value)) (PreH28 : (main_value <= 50000)) (PreH29 : (0 <= first_cost)) (PreH30 : (first_cost <= 3201)) (PreH31 : (0 <= second_cost)) (PreH32 : (second_cost <= 3201)) (PreH33 : (0 <= first_value)) (PreH34 : (first_value <= 50000)) (PreH35 : (0 <= second_value)) (PreH36 : (second_value <= 50000)) (PreH37 : (has_main = 1)) (PreH38 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH39 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH40 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH41 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH42 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full dp 61 3201 table )
  **  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "value" ) )) # Int  |-> (main_value + first_value ))
  **  ((( &( "cost" ) )) # Int  |-> (main_cost + first_cost ))
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "option" ) )) # Int  |-> option_2)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
|--
  “ ((INT_MIN) <= ((main_value + first_value ) + ((@Znth Z) ((money - (main_cost + first_cost ) )) ((Znth item table inhabitant)) (0)) )) ”
.

Definition maximize_shopping_value_safety_wit_76 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : ((main_cost + first_cost ) <= money)) (PreH2 : (option_2 <> 3)) (PreH3 : (option_2 <> 2)) (PreH4 : (option_2 = 1)) (PreH5 : (option_2 < 4)) (PreH6 : (1 <= budget)) (PreH7 : (budget <= 32000)) (PreH8 : (1 <= item_count)) (PreH9 : (item_count <= 60)) (PreH10 : (capacity = (budget ÷ 10 ))) (PreH11 : (0 <= capacity)) (PreH12 : (capacity <= 3200)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH14 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH15 : (0 <= item)) (PreH16 : (item < item_count)) (PreH17 : (0 <= money)) (PreH18 : (money <= capacity)) (PreH19 : (0 <= option_2)) (PreH20 : (option_2 <= 4)) (PreH21 : (0 <= best)) (PreH22 : (best <= (150000 * (item + 1 ) ))) (PreH23 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH24 : (0 <= main_cost)) (PreH25 : (main_cost <= 1000)) (PreH26 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH27 : (0 <= main_value)) (PreH28 : (main_value <= 50000)) (PreH29 : (0 <= first_cost)) (PreH30 : (first_cost <= 3201)) (PreH31 : (0 <= second_cost)) (PreH32 : (second_cost <= 3201)) (PreH33 : (0 <= first_value)) (PreH34 : (first_value <= 50000)) (PreH35 : (0 <= second_value)) (PreH36 : (second_value <= 50000)) (PreH37 : (has_main = 1)) (PreH38 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH39 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH40 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH41 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH42 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "value" ) )) # Int  |-> (main_value + first_value ))
  **  ((( &( "cost" ) )) # Int  |-> (main_cost + first_cost ))
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "option" ) )) # Int  |-> option_2)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ ((money - (main_cost + first_cost ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (money - (main_cost + first_cost ) )) ”
.

Definition maximize_shopping_value_safety_wit_77 :=
(
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (main_cost <= money)) (PreH2 : (option_2 <> 3)) (PreH3 : (option_2 <> 2)) (PreH4 : (option_2 <> 3)) (PreH5 : (option_2 <> 1)) (PreH6 : (option_2 < 4)) (PreH7 : (1 <= budget)) (PreH8 : (budget <= 32000)) (PreH9 : (1 <= item_count)) (PreH10 : (item_count <= 60)) (PreH11 : (capacity = (budget ÷ 10 ))) (PreH12 : (0 <= capacity)) (PreH13 : (capacity <= 3200)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH15 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH16 : (0 <= item)) (PreH17 : (item < item_count)) (PreH18 : (0 <= money)) (PreH19 : (money <= capacity)) (PreH20 : (0 <= option_2)) (PreH21 : (option_2 <= 4)) (PreH22 : (0 <= best)) (PreH23 : (best <= (150000 * (item + 1 ) ))) (PreH24 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH25 : (0 <= main_cost)) (PreH26 : (main_cost <= 1000)) (PreH27 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH28 : (0 <= main_value)) (PreH29 : (main_value <= 50000)) (PreH30 : (0 <= first_cost)) (PreH31 : (first_cost <= 3201)) (PreH32 : (0 <= second_cost)) (PreH33 : (second_cost <= 3201)) (PreH34 : (0 <= first_value)) (PreH35 : (first_value <= 50000)) (PreH36 : (0 <= second_value)) (PreH37 : (second_value <= 50000)) (PreH38 : (has_main = 1)) (PreH39 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH40 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH41 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH42 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH43 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full dp 61 3201 table )
  **  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "value" ) )) # Int  |-> main_value)
  **  ((( &( "cost" ) )) # Int  |-> main_cost)
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "option" ) )) # Int  |-> option_2)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
|--
  “ ((main_value + ((@Znth Z) ((money - main_cost )) ((Znth item table inhabitant)) (0)) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (main_value + ((@Znth Z) ((money - main_cost )) ((Znth item table inhabitant)) (0)) )) ”
) \/
(
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (main_cost <= money)) (PreH2 : (option_2 <> 3)) (PreH3 : (option_2 <> 2)) (PreH4 : (option_2 <> 3)) (PreH5 : (option_2 <> 1)) (PreH6 : (option_2 < 4)) (PreH7 : (1 <= budget)) (PreH8 : (budget <= 32000)) (PreH9 : (1 <= item_count)) (PreH10 : (item_count <= 60)) (PreH11 : (capacity = (budget ÷ 10 ))) (PreH12 : (0 <= capacity)) (PreH13 : (capacity <= 3200)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH15 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH16 : (0 <= item)) (PreH17 : (item < item_count)) (PreH18 : (0 <= money)) (PreH19 : (money <= capacity)) (PreH20 : (0 <= option_2)) (PreH21 : (option_2 <= 4)) (PreH22 : (0 <= best)) (PreH23 : (best <= (150000 * (item + 1 ) ))) (PreH24 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH25 : (0 <= main_cost)) (PreH26 : (main_cost <= 1000)) (PreH27 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH28 : (0 <= main_value)) (PreH29 : (main_value <= 50000)) (PreH30 : (0 <= first_cost)) (PreH31 : (first_cost <= 3201)) (PreH32 : (0 <= second_cost)) (PreH33 : (second_cost <= 3201)) (PreH34 : (0 <= first_value)) (PreH35 : (first_value <= 50000)) (PreH36 : (0 <= second_value)) (PreH37 : (second_value <= 50000)) (PreH38 : (has_main = 1)) (PreH39 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH40 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH41 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH42 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH43 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full dp 61 3201 table )
  **  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "value" ) )) # Int  |-> main_value)
  **  ((( &( "cost" ) )) # Int  |-> main_cost)
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "option" ) )) # Int  |-> option_2)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
|--
  “ ((main_value + ((@Znth Z) ((money - main_cost )) ((Znth item table inhabitant)) (0)) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (main_value + ((@Znth Z) ((money - main_cost )) ((Znth item table inhabitant)) (0)) )) ”
).

Definition maximize_shopping_value_safety_wit_77_split_goal_1 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (main_cost <= money)) (PreH2 : (option_2 <> 3)) (PreH3 : (option_2 <> 2)) (PreH4 : (option_2 <> 3)) (PreH5 : (option_2 <> 1)) (PreH6 : (option_2 < 4)) (PreH7 : (1 <= budget)) (PreH8 : (budget <= 32000)) (PreH9 : (1 <= item_count)) (PreH10 : (item_count <= 60)) (PreH11 : (capacity = (budget ÷ 10 ))) (PreH12 : (0 <= capacity)) (PreH13 : (capacity <= 3200)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH15 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH16 : (0 <= item)) (PreH17 : (item < item_count)) (PreH18 : (0 <= money)) (PreH19 : (money <= capacity)) (PreH20 : (0 <= option_2)) (PreH21 : (option_2 <= 4)) (PreH22 : (0 <= best)) (PreH23 : (best <= (150000 * (item + 1 ) ))) (PreH24 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH25 : (0 <= main_cost)) (PreH26 : (main_cost <= 1000)) (PreH27 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH28 : (0 <= main_value)) (PreH29 : (main_value <= 50000)) (PreH30 : (0 <= first_cost)) (PreH31 : (first_cost <= 3201)) (PreH32 : (0 <= second_cost)) (PreH33 : (second_cost <= 3201)) (PreH34 : (0 <= first_value)) (PreH35 : (first_value <= 50000)) (PreH36 : (0 <= second_value)) (PreH37 : (second_value <= 50000)) (PreH38 : (has_main = 1)) (PreH39 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH40 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH41 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH42 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH43 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full dp 61 3201 table )
  **  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "value" ) )) # Int  |-> main_value)
  **  ((( &( "cost" ) )) # Int  |-> main_cost)
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "option" ) )) # Int  |-> option_2)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
|--
  “ ((main_value + ((@Znth Z) ((money - main_cost )) ((Znth item table inhabitant)) (0)) ) <= INT_MAX) ”
.

Definition maximize_shopping_value_safety_wit_77_split_goal_2 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (main_cost <= money)) (PreH2 : (option_2 <> 3)) (PreH3 : (option_2 <> 2)) (PreH4 : (option_2 <> 3)) (PreH5 : (option_2 <> 1)) (PreH6 : (option_2 < 4)) (PreH7 : (1 <= budget)) (PreH8 : (budget <= 32000)) (PreH9 : (1 <= item_count)) (PreH10 : (item_count <= 60)) (PreH11 : (capacity = (budget ÷ 10 ))) (PreH12 : (0 <= capacity)) (PreH13 : (capacity <= 3200)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH15 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH16 : (0 <= item)) (PreH17 : (item < item_count)) (PreH18 : (0 <= money)) (PreH19 : (money <= capacity)) (PreH20 : (0 <= option_2)) (PreH21 : (option_2 <= 4)) (PreH22 : (0 <= best)) (PreH23 : (best <= (150000 * (item + 1 ) ))) (PreH24 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH25 : (0 <= main_cost)) (PreH26 : (main_cost <= 1000)) (PreH27 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH28 : (0 <= main_value)) (PreH29 : (main_value <= 50000)) (PreH30 : (0 <= first_cost)) (PreH31 : (first_cost <= 3201)) (PreH32 : (0 <= second_cost)) (PreH33 : (second_cost <= 3201)) (PreH34 : (0 <= first_value)) (PreH35 : (first_value <= 50000)) (PreH36 : (0 <= second_value)) (PreH37 : (second_value <= 50000)) (PreH38 : (has_main = 1)) (PreH39 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH40 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH41 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH42 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH43 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full dp 61 3201 table )
  **  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "value" ) )) # Int  |-> main_value)
  **  ((( &( "cost" ) )) # Int  |-> main_cost)
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "option" ) )) # Int  |-> option_2)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
|--
  “ ((INT_MIN) <= (main_value + ((@Znth Z) ((money - main_cost )) ((Znth item table inhabitant)) (0)) )) ”
.

Definition maximize_shopping_value_safety_wit_78 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (main_cost <= money)) (PreH2 : (option_2 <> 3)) (PreH3 : (option_2 <> 2)) (PreH4 : (option_2 <> 3)) (PreH5 : (option_2 <> 1)) (PreH6 : (option_2 < 4)) (PreH7 : (1 <= budget)) (PreH8 : (budget <= 32000)) (PreH9 : (1 <= item_count)) (PreH10 : (item_count <= 60)) (PreH11 : (capacity = (budget ÷ 10 ))) (PreH12 : (0 <= capacity)) (PreH13 : (capacity <= 3200)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH15 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH16 : (0 <= item)) (PreH17 : (item < item_count)) (PreH18 : (0 <= money)) (PreH19 : (money <= capacity)) (PreH20 : (0 <= option_2)) (PreH21 : (option_2 <= 4)) (PreH22 : (0 <= best)) (PreH23 : (best <= (150000 * (item + 1 ) ))) (PreH24 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH25 : (0 <= main_cost)) (PreH26 : (main_cost <= 1000)) (PreH27 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH28 : (0 <= main_value)) (PreH29 : (main_value <= 50000)) (PreH30 : (0 <= first_cost)) (PreH31 : (first_cost <= 3201)) (PreH32 : (0 <= second_cost)) (PreH33 : (second_cost <= 3201)) (PreH34 : (0 <= first_value)) (PreH35 : (first_value <= 50000)) (PreH36 : (0 <= second_value)) (PreH37 : (second_value <= 50000)) (PreH38 : (has_main = 1)) (PreH39 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH40 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH41 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH42 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH43 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "value" ) )) # Int  |-> main_value)
  **  ((( &( "cost" ) )) # Int  |-> main_cost)
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "option" ) )) # Int  |-> option_2)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ ((money - main_cost ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (money - main_cost )) ”
.

Definition maximize_shopping_value_safety_wit_79 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (((main_value + second_value ) + ((@Znth Z) ((money - (main_cost + second_cost ) )) ((Znth item table inhabitant)) (0)) ) > best)) (PreH2 : ((main_cost + second_cost ) <= money)) (PreH3 : (option_2 = 2)) (PreH4 : (option_2 <> 3)) (PreH5 : (option_2 <> 1)) (PreH6 : (option_2 < 4)) (PreH7 : (1 <= budget)) (PreH8 : (budget <= 32000)) (PreH9 : (1 <= item_count)) (PreH10 : (item_count <= 60)) (PreH11 : (capacity = (budget ÷ 10 ))) (PreH12 : (0 <= capacity)) (PreH13 : (capacity <= 3200)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH15 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH16 : (0 <= item)) (PreH17 : (item < item_count)) (PreH18 : (0 <= money)) (PreH19 : (money <= capacity)) (PreH20 : (0 <= option_2)) (PreH21 : (option_2 <= 4)) (PreH22 : (0 <= best)) (PreH23 : (best <= (150000 * (item + 1 ) ))) (PreH24 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH25 : (0 <= main_cost)) (PreH26 : (main_cost <= 1000)) (PreH27 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH28 : (0 <= main_value)) (PreH29 : (main_value <= 50000)) (PreH30 : (0 <= first_cost)) (PreH31 : (first_cost <= 3201)) (PreH32 : (0 <= second_cost)) (PreH33 : (second_cost <= 3201)) (PreH34 : (0 <= first_value)) (PreH35 : (first_value <= 50000)) (PreH36 : (0 <= second_value)) (PreH37 : (second_value <= 50000)) (PreH38 : (has_main = 1)) (PreH39 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH40 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH41 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH42 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH43 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full dp 61 3201 table )
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "option" ) )) # Int  |-> option_2)
  **  ((( &( "best" ) )) # Int  |-> ((main_value + second_value ) + ((@Znth Z) ((money - (main_cost + second_cost ) )) ((Znth item table inhabitant)) (0)) ))
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
|--
  “ ((option_2 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (option_2 + 1 )) ”
.

Definition maximize_shopping_value_safety_wit_80 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (((main_value + second_value ) + ((@Znth Z) ((money - (main_cost + second_cost ) )) ((Znth item table inhabitant)) (0)) ) > best)) (PreH2 : ((main_cost + second_cost ) <= money)) (PreH3 : (option_2 = 2)) (PreH4 : (option_2 <> 3)) (PreH5 : (option_2 <> 1)) (PreH6 : (option_2 < 4)) (PreH7 : (1 <= budget)) (PreH8 : (budget <= 32000)) (PreH9 : (1 <= item_count)) (PreH10 : (item_count <= 60)) (PreH11 : (capacity = (budget ÷ 10 ))) (PreH12 : (0 <= capacity)) (PreH13 : (capacity <= 3200)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH15 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH16 : (0 <= item)) (PreH17 : (item < item_count)) (PreH18 : (0 <= money)) (PreH19 : (money <= capacity)) (PreH20 : (0 <= option_2)) (PreH21 : (option_2 <= 4)) (PreH22 : (0 <= best)) (PreH23 : (best <= (150000 * (item + 1 ) ))) (PreH24 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH25 : (0 <= main_cost)) (PreH26 : (main_cost <= 1000)) (PreH27 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH28 : (0 <= main_value)) (PreH29 : (main_value <= 50000)) (PreH30 : (0 <= first_cost)) (PreH31 : (first_cost <= 3201)) (PreH32 : (0 <= second_cost)) (PreH33 : (second_cost <= 3201)) (PreH34 : (0 <= first_value)) (PreH35 : (first_value <= 50000)) (PreH36 : (0 <= second_value)) (PreH37 : (second_value <= 50000)) (PreH38 : (has_main = 1)) (PreH39 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH40 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH41 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH42 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH43 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full dp 61 3201 table )
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "option" ) )) # Int  |-> option_2)
  **  ((( &( "best" ) )) # Int  |-> ((main_value + second_value ) + ((@Znth Z) ((money - (main_cost + second_cost ) )) ((Znth item table inhabitant)) (0)) ))
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maximize_shopping_value_safety_wit_81 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : ((((main_value + first_value ) + second_value ) + ((@Znth Z) ((money - ((main_cost + first_cost ) + second_cost ) )) ((Znth item table inhabitant)) (0)) ) > best)) (PreH2 : (((main_cost + first_cost ) + second_cost ) <= money)) (PreH3 : (option_2 = 3)) (PreH4 : (option_2 <> 2)) (PreH5 : (option_2 = 3)) (PreH6 : (option_2 <> 1)) (PreH7 : (option_2 < 4)) (PreH8 : (1 <= budget)) (PreH9 : (budget <= 32000)) (PreH10 : (1 <= item_count)) (PreH11 : (item_count <= 60)) (PreH12 : (capacity = (budget ÷ 10 ))) (PreH13 : (0 <= capacity)) (PreH14 : (capacity <= 3200)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH16 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH17 : (0 <= item)) (PreH18 : (item < item_count)) (PreH19 : (0 <= money)) (PreH20 : (money <= capacity)) (PreH21 : (0 <= option_2)) (PreH22 : (option_2 <= 4)) (PreH23 : (0 <= best)) (PreH24 : (best <= (150000 * (item + 1 ) ))) (PreH25 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH26 : (0 <= main_cost)) (PreH27 : (main_cost <= 1000)) (PreH28 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH29 : (0 <= main_value)) (PreH30 : (main_value <= 50000)) (PreH31 : (0 <= first_cost)) (PreH32 : (first_cost <= 3201)) (PreH33 : (0 <= second_cost)) (PreH34 : (second_cost <= 3201)) (PreH35 : (0 <= first_value)) (PreH36 : (first_value <= 50000)) (PreH37 : (0 <= second_value)) (PreH38 : (second_value <= 50000)) (PreH39 : (has_main = 1)) (PreH40 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH41 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH42 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH43 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH44 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full dp 61 3201 table )
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "option" ) )) # Int  |-> option_2)
  **  ((( &( "best" ) )) # Int  |-> (((main_value + first_value ) + second_value ) + ((@Znth Z) ((money - ((main_cost + first_cost ) + second_cost ) )) ((Znth item table inhabitant)) (0)) ))
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
|--
  “ ((option_2 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (option_2 + 1 )) ”
.

Definition maximize_shopping_value_safety_wit_82 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : ((((main_value + first_value ) + second_value ) + ((@Znth Z) ((money - ((main_cost + first_cost ) + second_cost ) )) ((Znth item table inhabitant)) (0)) ) > best)) (PreH2 : (((main_cost + first_cost ) + second_cost ) <= money)) (PreH3 : (option_2 = 3)) (PreH4 : (option_2 <> 2)) (PreH5 : (option_2 = 3)) (PreH6 : (option_2 <> 1)) (PreH7 : (option_2 < 4)) (PreH8 : (1 <= budget)) (PreH9 : (budget <= 32000)) (PreH10 : (1 <= item_count)) (PreH11 : (item_count <= 60)) (PreH12 : (capacity = (budget ÷ 10 ))) (PreH13 : (0 <= capacity)) (PreH14 : (capacity <= 3200)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH16 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH17 : (0 <= item)) (PreH18 : (item < item_count)) (PreH19 : (0 <= money)) (PreH20 : (money <= capacity)) (PreH21 : (0 <= option_2)) (PreH22 : (option_2 <= 4)) (PreH23 : (0 <= best)) (PreH24 : (best <= (150000 * (item + 1 ) ))) (PreH25 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH26 : (0 <= main_cost)) (PreH27 : (main_cost <= 1000)) (PreH28 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH29 : (0 <= main_value)) (PreH30 : (main_value <= 50000)) (PreH31 : (0 <= first_cost)) (PreH32 : (first_cost <= 3201)) (PreH33 : (0 <= second_cost)) (PreH34 : (second_cost <= 3201)) (PreH35 : (0 <= first_value)) (PreH36 : (first_value <= 50000)) (PreH37 : (0 <= second_value)) (PreH38 : (second_value <= 50000)) (PreH39 : (has_main = 1)) (PreH40 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH41 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH42 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH43 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH44 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full dp 61 3201 table )
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "option" ) )) # Int  |-> option_2)
  **  ((( &( "best" ) )) # Int  |-> (((main_value + first_value ) + second_value ) + ((@Znth Z) ((money - ((main_cost + first_cost ) + second_cost ) )) ((Znth item table inhabitant)) (0)) ))
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maximize_shopping_value_safety_wit_83 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (((main_value + first_value ) + ((@Znth Z) ((money - (main_cost + first_cost ) )) ((Znth item table inhabitant)) (0)) ) > best)) (PreH2 : ((main_cost + first_cost ) <= money)) (PreH3 : (option_2 <> 3)) (PreH4 : (option_2 <> 2)) (PreH5 : (option_2 = 1)) (PreH6 : (option_2 < 4)) (PreH7 : (1 <= budget)) (PreH8 : (budget <= 32000)) (PreH9 : (1 <= item_count)) (PreH10 : (item_count <= 60)) (PreH11 : (capacity = (budget ÷ 10 ))) (PreH12 : (0 <= capacity)) (PreH13 : (capacity <= 3200)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH15 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH16 : (0 <= item)) (PreH17 : (item < item_count)) (PreH18 : (0 <= money)) (PreH19 : (money <= capacity)) (PreH20 : (0 <= option_2)) (PreH21 : (option_2 <= 4)) (PreH22 : (0 <= best)) (PreH23 : (best <= (150000 * (item + 1 ) ))) (PreH24 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH25 : (0 <= main_cost)) (PreH26 : (main_cost <= 1000)) (PreH27 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH28 : (0 <= main_value)) (PreH29 : (main_value <= 50000)) (PreH30 : (0 <= first_cost)) (PreH31 : (first_cost <= 3201)) (PreH32 : (0 <= second_cost)) (PreH33 : (second_cost <= 3201)) (PreH34 : (0 <= first_value)) (PreH35 : (first_value <= 50000)) (PreH36 : (0 <= second_value)) (PreH37 : (second_value <= 50000)) (PreH38 : (has_main = 1)) (PreH39 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH40 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH41 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH42 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH43 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full dp 61 3201 table )
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "option" ) )) # Int  |-> option_2)
  **  ((( &( "best" ) )) # Int  |-> ((main_value + first_value ) + ((@Znth Z) ((money - (main_cost + first_cost ) )) ((Znth item table inhabitant)) (0)) ))
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
|--
  “ ((option_2 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (option_2 + 1 )) ”
.

Definition maximize_shopping_value_safety_wit_84 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (((main_value + first_value ) + ((@Znth Z) ((money - (main_cost + first_cost ) )) ((Znth item table inhabitant)) (0)) ) > best)) (PreH2 : ((main_cost + first_cost ) <= money)) (PreH3 : (option_2 <> 3)) (PreH4 : (option_2 <> 2)) (PreH5 : (option_2 = 1)) (PreH6 : (option_2 < 4)) (PreH7 : (1 <= budget)) (PreH8 : (budget <= 32000)) (PreH9 : (1 <= item_count)) (PreH10 : (item_count <= 60)) (PreH11 : (capacity = (budget ÷ 10 ))) (PreH12 : (0 <= capacity)) (PreH13 : (capacity <= 3200)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH15 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH16 : (0 <= item)) (PreH17 : (item < item_count)) (PreH18 : (0 <= money)) (PreH19 : (money <= capacity)) (PreH20 : (0 <= option_2)) (PreH21 : (option_2 <= 4)) (PreH22 : (0 <= best)) (PreH23 : (best <= (150000 * (item + 1 ) ))) (PreH24 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH25 : (0 <= main_cost)) (PreH26 : (main_cost <= 1000)) (PreH27 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH28 : (0 <= main_value)) (PreH29 : (main_value <= 50000)) (PreH30 : (0 <= first_cost)) (PreH31 : (first_cost <= 3201)) (PreH32 : (0 <= second_cost)) (PreH33 : (second_cost <= 3201)) (PreH34 : (0 <= first_value)) (PreH35 : (first_value <= 50000)) (PreH36 : (0 <= second_value)) (PreH37 : (second_value <= 50000)) (PreH38 : (has_main = 1)) (PreH39 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH40 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH41 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH42 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH43 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full dp 61 3201 table )
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "option" ) )) # Int  |-> option_2)
  **  ((( &( "best" ) )) # Int  |-> ((main_value + first_value ) + ((@Znth Z) ((money - (main_cost + first_cost ) )) ((Znth item table inhabitant)) (0)) ))
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maximize_shopping_value_safety_wit_85 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : ((main_value + ((@Znth Z) ((money - main_cost )) ((Znth item table inhabitant)) (0)) ) > best)) (PreH2 : (main_cost <= money)) (PreH3 : (option_2 <> 3)) (PreH4 : (option_2 <> 2)) (PreH5 : (option_2 <> 3)) (PreH6 : (option_2 <> 1)) (PreH7 : (option_2 < 4)) (PreH8 : (1 <= budget)) (PreH9 : (budget <= 32000)) (PreH10 : (1 <= item_count)) (PreH11 : (item_count <= 60)) (PreH12 : (capacity = (budget ÷ 10 ))) (PreH13 : (0 <= capacity)) (PreH14 : (capacity <= 3200)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH16 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH17 : (0 <= item)) (PreH18 : (item < item_count)) (PreH19 : (0 <= money)) (PreH20 : (money <= capacity)) (PreH21 : (0 <= option_2)) (PreH22 : (option_2 <= 4)) (PreH23 : (0 <= best)) (PreH24 : (best <= (150000 * (item + 1 ) ))) (PreH25 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH26 : (0 <= main_cost)) (PreH27 : (main_cost <= 1000)) (PreH28 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH29 : (0 <= main_value)) (PreH30 : (main_value <= 50000)) (PreH31 : (0 <= first_cost)) (PreH32 : (first_cost <= 3201)) (PreH33 : (0 <= second_cost)) (PreH34 : (second_cost <= 3201)) (PreH35 : (0 <= first_value)) (PreH36 : (first_value <= 50000)) (PreH37 : (0 <= second_value)) (PreH38 : (second_value <= 50000)) (PreH39 : (has_main = 1)) (PreH40 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH41 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH42 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH43 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH44 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full dp 61 3201 table )
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "option" ) )) # Int  |-> option_2)
  **  ((( &( "best" ) )) # Int  |-> (main_value + ((@Znth Z) ((money - main_cost )) ((Znth item table inhabitant)) (0)) ))
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
|--
  “ ((option_2 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (option_2 + 1 )) ”
.

Definition maximize_shopping_value_safety_wit_86 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : ((main_value + ((@Znth Z) ((money - main_cost )) ((Znth item table inhabitant)) (0)) ) > best)) (PreH2 : (main_cost <= money)) (PreH3 : (option_2 <> 3)) (PreH4 : (option_2 <> 2)) (PreH5 : (option_2 <> 3)) (PreH6 : (option_2 <> 1)) (PreH7 : (option_2 < 4)) (PreH8 : (1 <= budget)) (PreH9 : (budget <= 32000)) (PreH10 : (1 <= item_count)) (PreH11 : (item_count <= 60)) (PreH12 : (capacity = (budget ÷ 10 ))) (PreH13 : (0 <= capacity)) (PreH14 : (capacity <= 3200)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH16 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH17 : (0 <= item)) (PreH18 : (item < item_count)) (PreH19 : (0 <= money)) (PreH20 : (money <= capacity)) (PreH21 : (0 <= option_2)) (PreH22 : (option_2 <= 4)) (PreH23 : (0 <= best)) (PreH24 : (best <= (150000 * (item + 1 ) ))) (PreH25 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH26 : (0 <= main_cost)) (PreH27 : (main_cost <= 1000)) (PreH28 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH29 : (0 <= main_value)) (PreH30 : (main_value <= 50000)) (PreH31 : (0 <= first_cost)) (PreH32 : (first_cost <= 3201)) (PreH33 : (0 <= second_cost)) (PreH34 : (second_cost <= 3201)) (PreH35 : (0 <= first_value)) (PreH36 : (first_value <= 50000)) (PreH37 : (0 <= second_value)) (PreH38 : (second_value <= 50000)) (PreH39 : (has_main = 1)) (PreH40 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH41 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH42 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH43 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH44 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full dp 61 3201 table )
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "option" ) )) # Int  |-> option_2)
  **  ((( &( "best" ) )) # Int  |-> (main_value + ((@Znth Z) ((money - main_cost )) ((Znth item table inhabitant)) (0)) ))
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maximize_shopping_value_safety_wit_87 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (((main_value + second_value ) + ((@Znth Z) ((money - (main_cost + second_cost ) )) ((Znth item table inhabitant)) (0)) ) <= best)) (PreH2 : ((main_cost + second_cost ) <= money)) (PreH3 : (option_2 = 2)) (PreH4 : (option_2 <> 3)) (PreH5 : (option_2 <> 1)) (PreH6 : (option_2 < 4)) (PreH7 : (1 <= budget)) (PreH8 : (budget <= 32000)) (PreH9 : (1 <= item_count)) (PreH10 : (item_count <= 60)) (PreH11 : (capacity = (budget ÷ 10 ))) (PreH12 : (0 <= capacity)) (PreH13 : (capacity <= 3200)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH15 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH16 : (0 <= item)) (PreH17 : (item < item_count)) (PreH18 : (0 <= money)) (PreH19 : (money <= capacity)) (PreH20 : (0 <= option_2)) (PreH21 : (option_2 <= 4)) (PreH22 : (0 <= best)) (PreH23 : (best <= (150000 * (item + 1 ) ))) (PreH24 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH25 : (0 <= main_cost)) (PreH26 : (main_cost <= 1000)) (PreH27 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH28 : (0 <= main_value)) (PreH29 : (main_value <= 50000)) (PreH30 : (0 <= first_cost)) (PreH31 : (first_cost <= 3201)) (PreH32 : (0 <= second_cost)) (PreH33 : (second_cost <= 3201)) (PreH34 : (0 <= first_value)) (PreH35 : (first_value <= 50000)) (PreH36 : (0 <= second_value)) (PreH37 : (second_value <= 50000)) (PreH38 : (has_main = 1)) (PreH39 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH40 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH41 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH42 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH43 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full dp 61 3201 table )
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "option" ) )) # Int  |-> option_2)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
|--
  “ ((option_2 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (option_2 + 1 )) ”
.

Definition maximize_shopping_value_safety_wit_88 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (((main_value + second_value ) + ((@Znth Z) ((money - (main_cost + second_cost ) )) ((Znth item table inhabitant)) (0)) ) <= best)) (PreH2 : ((main_cost + second_cost ) <= money)) (PreH3 : (option_2 = 2)) (PreH4 : (option_2 <> 3)) (PreH5 : (option_2 <> 1)) (PreH6 : (option_2 < 4)) (PreH7 : (1 <= budget)) (PreH8 : (budget <= 32000)) (PreH9 : (1 <= item_count)) (PreH10 : (item_count <= 60)) (PreH11 : (capacity = (budget ÷ 10 ))) (PreH12 : (0 <= capacity)) (PreH13 : (capacity <= 3200)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH15 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH16 : (0 <= item)) (PreH17 : (item < item_count)) (PreH18 : (0 <= money)) (PreH19 : (money <= capacity)) (PreH20 : (0 <= option_2)) (PreH21 : (option_2 <= 4)) (PreH22 : (0 <= best)) (PreH23 : (best <= (150000 * (item + 1 ) ))) (PreH24 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH25 : (0 <= main_cost)) (PreH26 : (main_cost <= 1000)) (PreH27 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH28 : (0 <= main_value)) (PreH29 : (main_value <= 50000)) (PreH30 : (0 <= first_cost)) (PreH31 : (first_cost <= 3201)) (PreH32 : (0 <= second_cost)) (PreH33 : (second_cost <= 3201)) (PreH34 : (0 <= first_value)) (PreH35 : (first_value <= 50000)) (PreH36 : (0 <= second_value)) (PreH37 : (second_value <= 50000)) (PreH38 : (has_main = 1)) (PreH39 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH40 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH41 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH42 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH43 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full dp 61 3201 table )
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "option" ) )) # Int  |-> option_2)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maximize_shopping_value_safety_wit_89 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : ((((main_value + first_value ) + second_value ) + ((@Znth Z) ((money - ((main_cost + first_cost ) + second_cost ) )) ((Znth item table inhabitant)) (0)) ) <= best)) (PreH2 : (((main_cost + first_cost ) + second_cost ) <= money)) (PreH3 : (option_2 = 3)) (PreH4 : (option_2 <> 2)) (PreH5 : (option_2 = 3)) (PreH6 : (option_2 <> 1)) (PreH7 : (option_2 < 4)) (PreH8 : (1 <= budget)) (PreH9 : (budget <= 32000)) (PreH10 : (1 <= item_count)) (PreH11 : (item_count <= 60)) (PreH12 : (capacity = (budget ÷ 10 ))) (PreH13 : (0 <= capacity)) (PreH14 : (capacity <= 3200)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH16 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH17 : (0 <= item)) (PreH18 : (item < item_count)) (PreH19 : (0 <= money)) (PreH20 : (money <= capacity)) (PreH21 : (0 <= option_2)) (PreH22 : (option_2 <= 4)) (PreH23 : (0 <= best)) (PreH24 : (best <= (150000 * (item + 1 ) ))) (PreH25 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH26 : (0 <= main_cost)) (PreH27 : (main_cost <= 1000)) (PreH28 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH29 : (0 <= main_value)) (PreH30 : (main_value <= 50000)) (PreH31 : (0 <= first_cost)) (PreH32 : (first_cost <= 3201)) (PreH33 : (0 <= second_cost)) (PreH34 : (second_cost <= 3201)) (PreH35 : (0 <= first_value)) (PreH36 : (first_value <= 50000)) (PreH37 : (0 <= second_value)) (PreH38 : (second_value <= 50000)) (PreH39 : (has_main = 1)) (PreH40 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH41 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH42 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH43 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH44 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full dp 61 3201 table )
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "option" ) )) # Int  |-> option_2)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
|--
  “ ((option_2 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (option_2 + 1 )) ”
.

Definition maximize_shopping_value_safety_wit_90 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : ((((main_value + first_value ) + second_value ) + ((@Znth Z) ((money - ((main_cost + first_cost ) + second_cost ) )) ((Znth item table inhabitant)) (0)) ) <= best)) (PreH2 : (((main_cost + first_cost ) + second_cost ) <= money)) (PreH3 : (option_2 = 3)) (PreH4 : (option_2 <> 2)) (PreH5 : (option_2 = 3)) (PreH6 : (option_2 <> 1)) (PreH7 : (option_2 < 4)) (PreH8 : (1 <= budget)) (PreH9 : (budget <= 32000)) (PreH10 : (1 <= item_count)) (PreH11 : (item_count <= 60)) (PreH12 : (capacity = (budget ÷ 10 ))) (PreH13 : (0 <= capacity)) (PreH14 : (capacity <= 3200)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH16 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH17 : (0 <= item)) (PreH18 : (item < item_count)) (PreH19 : (0 <= money)) (PreH20 : (money <= capacity)) (PreH21 : (0 <= option_2)) (PreH22 : (option_2 <= 4)) (PreH23 : (0 <= best)) (PreH24 : (best <= (150000 * (item + 1 ) ))) (PreH25 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH26 : (0 <= main_cost)) (PreH27 : (main_cost <= 1000)) (PreH28 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH29 : (0 <= main_value)) (PreH30 : (main_value <= 50000)) (PreH31 : (0 <= first_cost)) (PreH32 : (first_cost <= 3201)) (PreH33 : (0 <= second_cost)) (PreH34 : (second_cost <= 3201)) (PreH35 : (0 <= first_value)) (PreH36 : (first_value <= 50000)) (PreH37 : (0 <= second_value)) (PreH38 : (second_value <= 50000)) (PreH39 : (has_main = 1)) (PreH40 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH41 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH42 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH43 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH44 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full dp 61 3201 table )
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "option" ) )) # Int  |-> option_2)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maximize_shopping_value_safety_wit_91 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (((main_value + first_value ) + ((@Znth Z) ((money - (main_cost + first_cost ) )) ((Znth item table inhabitant)) (0)) ) <= best)) (PreH2 : ((main_cost + first_cost ) <= money)) (PreH3 : (option_2 <> 3)) (PreH4 : (option_2 <> 2)) (PreH5 : (option_2 = 1)) (PreH6 : (option_2 < 4)) (PreH7 : (1 <= budget)) (PreH8 : (budget <= 32000)) (PreH9 : (1 <= item_count)) (PreH10 : (item_count <= 60)) (PreH11 : (capacity = (budget ÷ 10 ))) (PreH12 : (0 <= capacity)) (PreH13 : (capacity <= 3200)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH15 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH16 : (0 <= item)) (PreH17 : (item < item_count)) (PreH18 : (0 <= money)) (PreH19 : (money <= capacity)) (PreH20 : (0 <= option_2)) (PreH21 : (option_2 <= 4)) (PreH22 : (0 <= best)) (PreH23 : (best <= (150000 * (item + 1 ) ))) (PreH24 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH25 : (0 <= main_cost)) (PreH26 : (main_cost <= 1000)) (PreH27 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH28 : (0 <= main_value)) (PreH29 : (main_value <= 50000)) (PreH30 : (0 <= first_cost)) (PreH31 : (first_cost <= 3201)) (PreH32 : (0 <= second_cost)) (PreH33 : (second_cost <= 3201)) (PreH34 : (0 <= first_value)) (PreH35 : (first_value <= 50000)) (PreH36 : (0 <= second_value)) (PreH37 : (second_value <= 50000)) (PreH38 : (has_main = 1)) (PreH39 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH40 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH41 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH42 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH43 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full dp 61 3201 table )
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "option" ) )) # Int  |-> option_2)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
|--
  “ ((option_2 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (option_2 + 1 )) ”
.

Definition maximize_shopping_value_safety_wit_92 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (((main_value + first_value ) + ((@Znth Z) ((money - (main_cost + first_cost ) )) ((Znth item table inhabitant)) (0)) ) <= best)) (PreH2 : ((main_cost + first_cost ) <= money)) (PreH3 : (option_2 <> 3)) (PreH4 : (option_2 <> 2)) (PreH5 : (option_2 = 1)) (PreH6 : (option_2 < 4)) (PreH7 : (1 <= budget)) (PreH8 : (budget <= 32000)) (PreH9 : (1 <= item_count)) (PreH10 : (item_count <= 60)) (PreH11 : (capacity = (budget ÷ 10 ))) (PreH12 : (0 <= capacity)) (PreH13 : (capacity <= 3200)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH15 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH16 : (0 <= item)) (PreH17 : (item < item_count)) (PreH18 : (0 <= money)) (PreH19 : (money <= capacity)) (PreH20 : (0 <= option_2)) (PreH21 : (option_2 <= 4)) (PreH22 : (0 <= best)) (PreH23 : (best <= (150000 * (item + 1 ) ))) (PreH24 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH25 : (0 <= main_cost)) (PreH26 : (main_cost <= 1000)) (PreH27 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH28 : (0 <= main_value)) (PreH29 : (main_value <= 50000)) (PreH30 : (0 <= first_cost)) (PreH31 : (first_cost <= 3201)) (PreH32 : (0 <= second_cost)) (PreH33 : (second_cost <= 3201)) (PreH34 : (0 <= first_value)) (PreH35 : (first_value <= 50000)) (PreH36 : (0 <= second_value)) (PreH37 : (second_value <= 50000)) (PreH38 : (has_main = 1)) (PreH39 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH40 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH41 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH42 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH43 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full dp 61 3201 table )
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "option" ) )) # Int  |-> option_2)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maximize_shopping_value_safety_wit_93 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : ((main_value + ((@Znth Z) ((money - main_cost )) ((Znth item table inhabitant)) (0)) ) <= best)) (PreH2 : (main_cost <= money)) (PreH3 : (option_2 <> 3)) (PreH4 : (option_2 <> 2)) (PreH5 : (option_2 <> 3)) (PreH6 : (option_2 <> 1)) (PreH7 : (option_2 < 4)) (PreH8 : (1 <= budget)) (PreH9 : (budget <= 32000)) (PreH10 : (1 <= item_count)) (PreH11 : (item_count <= 60)) (PreH12 : (capacity = (budget ÷ 10 ))) (PreH13 : (0 <= capacity)) (PreH14 : (capacity <= 3200)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH16 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH17 : (0 <= item)) (PreH18 : (item < item_count)) (PreH19 : (0 <= money)) (PreH20 : (money <= capacity)) (PreH21 : (0 <= option_2)) (PreH22 : (option_2 <= 4)) (PreH23 : (0 <= best)) (PreH24 : (best <= (150000 * (item + 1 ) ))) (PreH25 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH26 : (0 <= main_cost)) (PreH27 : (main_cost <= 1000)) (PreH28 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH29 : (0 <= main_value)) (PreH30 : (main_value <= 50000)) (PreH31 : (0 <= first_cost)) (PreH32 : (first_cost <= 3201)) (PreH33 : (0 <= second_cost)) (PreH34 : (second_cost <= 3201)) (PreH35 : (0 <= first_value)) (PreH36 : (first_value <= 50000)) (PreH37 : (0 <= second_value)) (PreH38 : (second_value <= 50000)) (PreH39 : (has_main = 1)) (PreH40 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH41 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH42 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH43 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH44 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full dp 61 3201 table )
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "option" ) )) # Int  |-> option_2)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
|--
  “ ((option_2 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (option_2 + 1 )) ”
.

Definition maximize_shopping_value_safety_wit_94 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : ((main_value + ((@Znth Z) ((money - main_cost )) ((Znth item table inhabitant)) (0)) ) <= best)) (PreH2 : (main_cost <= money)) (PreH3 : (option_2 <> 3)) (PreH4 : (option_2 <> 2)) (PreH5 : (option_2 <> 3)) (PreH6 : (option_2 <> 1)) (PreH7 : (option_2 < 4)) (PreH8 : (1 <= budget)) (PreH9 : (budget <= 32000)) (PreH10 : (1 <= item_count)) (PreH11 : (item_count <= 60)) (PreH12 : (capacity = (budget ÷ 10 ))) (PreH13 : (0 <= capacity)) (PreH14 : (capacity <= 3200)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH16 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH17 : (0 <= item)) (PreH18 : (item < item_count)) (PreH19 : (0 <= money)) (PreH20 : (money <= capacity)) (PreH21 : (0 <= option_2)) (PreH22 : (option_2 <= 4)) (PreH23 : (0 <= best)) (PreH24 : (best <= (150000 * (item + 1 ) ))) (PreH25 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH26 : (0 <= main_cost)) (PreH27 : (main_cost <= 1000)) (PreH28 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH29 : (0 <= main_value)) (PreH30 : (main_value <= 50000)) (PreH31 : (0 <= first_cost)) (PreH32 : (first_cost <= 3201)) (PreH33 : (0 <= second_cost)) (PreH34 : (second_cost <= 3201)) (PreH35 : (0 <= first_value)) (PreH36 : (first_value <= 50000)) (PreH37 : (0 <= second_value)) (PreH38 : (second_value <= 50000)) (PreH39 : (has_main = 1)) (PreH40 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH41 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH42 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH43 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH44 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full dp 61 3201 table )
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "option" ) )) # Int  |-> option_2)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maximize_shopping_value_safety_wit_95 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : ((main_cost + second_cost ) > money)) (PreH2 : (option_2 = 2)) (PreH3 : (option_2 <> 3)) (PreH4 : (option_2 <> 1)) (PreH5 : (option_2 < 4)) (PreH6 : (1 <= budget)) (PreH7 : (budget <= 32000)) (PreH8 : (1 <= item_count)) (PreH9 : (item_count <= 60)) (PreH10 : (capacity = (budget ÷ 10 ))) (PreH11 : (0 <= capacity)) (PreH12 : (capacity <= 3200)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH14 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH15 : (0 <= item)) (PreH16 : (item < item_count)) (PreH17 : (0 <= money)) (PreH18 : (money <= capacity)) (PreH19 : (0 <= option_2)) (PreH20 : (option_2 <= 4)) (PreH21 : (0 <= best)) (PreH22 : (best <= (150000 * (item + 1 ) ))) (PreH23 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH24 : (0 <= main_cost)) (PreH25 : (main_cost <= 1000)) (PreH26 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH27 : (0 <= main_value)) (PreH28 : (main_value <= 50000)) (PreH29 : (0 <= first_cost)) (PreH30 : (first_cost <= 3201)) (PreH31 : (0 <= second_cost)) (PreH32 : (second_cost <= 3201)) (PreH33 : (0 <= first_value)) (PreH34 : (first_value <= 50000)) (PreH35 : (0 <= second_value)) (PreH36 : (second_value <= 50000)) (PreH37 : (has_main = 1)) (PreH38 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH39 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH40 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH41 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH42 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "option" ) )) # Int  |-> option_2)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ ((option_2 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (option_2 + 1 )) ”
.

Definition maximize_shopping_value_safety_wit_96 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : ((main_cost + second_cost ) > money)) (PreH2 : (option_2 = 2)) (PreH3 : (option_2 <> 3)) (PreH4 : (option_2 <> 1)) (PreH5 : (option_2 < 4)) (PreH6 : (1 <= budget)) (PreH7 : (budget <= 32000)) (PreH8 : (1 <= item_count)) (PreH9 : (item_count <= 60)) (PreH10 : (capacity = (budget ÷ 10 ))) (PreH11 : (0 <= capacity)) (PreH12 : (capacity <= 3200)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH14 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH15 : (0 <= item)) (PreH16 : (item < item_count)) (PreH17 : (0 <= money)) (PreH18 : (money <= capacity)) (PreH19 : (0 <= option_2)) (PreH20 : (option_2 <= 4)) (PreH21 : (0 <= best)) (PreH22 : (best <= (150000 * (item + 1 ) ))) (PreH23 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH24 : (0 <= main_cost)) (PreH25 : (main_cost <= 1000)) (PreH26 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH27 : (0 <= main_value)) (PreH28 : (main_value <= 50000)) (PreH29 : (0 <= first_cost)) (PreH30 : (first_cost <= 3201)) (PreH31 : (0 <= second_cost)) (PreH32 : (second_cost <= 3201)) (PreH33 : (0 <= first_value)) (PreH34 : (first_value <= 50000)) (PreH35 : (0 <= second_value)) (PreH36 : (second_value <= 50000)) (PreH37 : (has_main = 1)) (PreH38 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH39 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH40 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH41 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH42 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "option" ) )) # Int  |-> option_2)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maximize_shopping_value_safety_wit_97 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (((main_cost + first_cost ) + second_cost ) > money)) (PreH2 : (option_2 = 3)) (PreH3 : (option_2 <> 2)) (PreH4 : (option_2 = 3)) (PreH5 : (option_2 <> 1)) (PreH6 : (option_2 < 4)) (PreH7 : (1 <= budget)) (PreH8 : (budget <= 32000)) (PreH9 : (1 <= item_count)) (PreH10 : (item_count <= 60)) (PreH11 : (capacity = (budget ÷ 10 ))) (PreH12 : (0 <= capacity)) (PreH13 : (capacity <= 3200)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH15 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH16 : (0 <= item)) (PreH17 : (item < item_count)) (PreH18 : (0 <= money)) (PreH19 : (money <= capacity)) (PreH20 : (0 <= option_2)) (PreH21 : (option_2 <= 4)) (PreH22 : (0 <= best)) (PreH23 : (best <= (150000 * (item + 1 ) ))) (PreH24 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH25 : (0 <= main_cost)) (PreH26 : (main_cost <= 1000)) (PreH27 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH28 : (0 <= main_value)) (PreH29 : (main_value <= 50000)) (PreH30 : (0 <= first_cost)) (PreH31 : (first_cost <= 3201)) (PreH32 : (0 <= second_cost)) (PreH33 : (second_cost <= 3201)) (PreH34 : (0 <= first_value)) (PreH35 : (first_value <= 50000)) (PreH36 : (0 <= second_value)) (PreH37 : (second_value <= 50000)) (PreH38 : (has_main = 1)) (PreH39 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH40 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH41 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH42 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH43 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "option" ) )) # Int  |-> option_2)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ ((option_2 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (option_2 + 1 )) ”
.

Definition maximize_shopping_value_safety_wit_98 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (((main_cost + first_cost ) + second_cost ) > money)) (PreH2 : (option_2 = 3)) (PreH3 : (option_2 <> 2)) (PreH4 : (option_2 = 3)) (PreH5 : (option_2 <> 1)) (PreH6 : (option_2 < 4)) (PreH7 : (1 <= budget)) (PreH8 : (budget <= 32000)) (PreH9 : (1 <= item_count)) (PreH10 : (item_count <= 60)) (PreH11 : (capacity = (budget ÷ 10 ))) (PreH12 : (0 <= capacity)) (PreH13 : (capacity <= 3200)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH15 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH16 : (0 <= item)) (PreH17 : (item < item_count)) (PreH18 : (0 <= money)) (PreH19 : (money <= capacity)) (PreH20 : (0 <= option_2)) (PreH21 : (option_2 <= 4)) (PreH22 : (0 <= best)) (PreH23 : (best <= (150000 * (item + 1 ) ))) (PreH24 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH25 : (0 <= main_cost)) (PreH26 : (main_cost <= 1000)) (PreH27 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH28 : (0 <= main_value)) (PreH29 : (main_value <= 50000)) (PreH30 : (0 <= first_cost)) (PreH31 : (first_cost <= 3201)) (PreH32 : (0 <= second_cost)) (PreH33 : (second_cost <= 3201)) (PreH34 : (0 <= first_value)) (PreH35 : (first_value <= 50000)) (PreH36 : (0 <= second_value)) (PreH37 : (second_value <= 50000)) (PreH38 : (has_main = 1)) (PreH39 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH40 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH41 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH42 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH43 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "option" ) )) # Int  |-> option_2)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maximize_shopping_value_safety_wit_99 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : ((main_cost + first_cost ) > money)) (PreH2 : (option_2 <> 3)) (PreH3 : (option_2 <> 2)) (PreH4 : (option_2 = 1)) (PreH5 : (option_2 < 4)) (PreH6 : (1 <= budget)) (PreH7 : (budget <= 32000)) (PreH8 : (1 <= item_count)) (PreH9 : (item_count <= 60)) (PreH10 : (capacity = (budget ÷ 10 ))) (PreH11 : (0 <= capacity)) (PreH12 : (capacity <= 3200)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH14 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH15 : (0 <= item)) (PreH16 : (item < item_count)) (PreH17 : (0 <= money)) (PreH18 : (money <= capacity)) (PreH19 : (0 <= option_2)) (PreH20 : (option_2 <= 4)) (PreH21 : (0 <= best)) (PreH22 : (best <= (150000 * (item + 1 ) ))) (PreH23 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH24 : (0 <= main_cost)) (PreH25 : (main_cost <= 1000)) (PreH26 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH27 : (0 <= main_value)) (PreH28 : (main_value <= 50000)) (PreH29 : (0 <= first_cost)) (PreH30 : (first_cost <= 3201)) (PreH31 : (0 <= second_cost)) (PreH32 : (second_cost <= 3201)) (PreH33 : (0 <= first_value)) (PreH34 : (first_value <= 50000)) (PreH35 : (0 <= second_value)) (PreH36 : (second_value <= 50000)) (PreH37 : (has_main = 1)) (PreH38 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH39 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH40 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH41 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH42 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "option" ) )) # Int  |-> option_2)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ ((option_2 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (option_2 + 1 )) ”
.

Definition maximize_shopping_value_safety_wit_100 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : ((main_cost + first_cost ) > money)) (PreH2 : (option_2 <> 3)) (PreH3 : (option_2 <> 2)) (PreH4 : (option_2 = 1)) (PreH5 : (option_2 < 4)) (PreH6 : (1 <= budget)) (PreH7 : (budget <= 32000)) (PreH8 : (1 <= item_count)) (PreH9 : (item_count <= 60)) (PreH10 : (capacity = (budget ÷ 10 ))) (PreH11 : (0 <= capacity)) (PreH12 : (capacity <= 3200)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH14 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH15 : (0 <= item)) (PreH16 : (item < item_count)) (PreH17 : (0 <= money)) (PreH18 : (money <= capacity)) (PreH19 : (0 <= option_2)) (PreH20 : (option_2 <= 4)) (PreH21 : (0 <= best)) (PreH22 : (best <= (150000 * (item + 1 ) ))) (PreH23 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH24 : (0 <= main_cost)) (PreH25 : (main_cost <= 1000)) (PreH26 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH27 : (0 <= main_value)) (PreH28 : (main_value <= 50000)) (PreH29 : (0 <= first_cost)) (PreH30 : (first_cost <= 3201)) (PreH31 : (0 <= second_cost)) (PreH32 : (second_cost <= 3201)) (PreH33 : (0 <= first_value)) (PreH34 : (first_value <= 50000)) (PreH35 : (0 <= second_value)) (PreH36 : (second_value <= 50000)) (PreH37 : (has_main = 1)) (PreH38 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH39 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH40 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH41 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH42 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "option" ) )) # Int  |-> option_2)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maximize_shopping_value_safety_wit_101 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (main_cost > money)) (PreH2 : (option_2 <> 3)) (PreH3 : (option_2 <> 2)) (PreH4 : (option_2 <> 3)) (PreH5 : (option_2 <> 1)) (PreH6 : (option_2 < 4)) (PreH7 : (1 <= budget)) (PreH8 : (budget <= 32000)) (PreH9 : (1 <= item_count)) (PreH10 : (item_count <= 60)) (PreH11 : (capacity = (budget ÷ 10 ))) (PreH12 : (0 <= capacity)) (PreH13 : (capacity <= 3200)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH15 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH16 : (0 <= item)) (PreH17 : (item < item_count)) (PreH18 : (0 <= money)) (PreH19 : (money <= capacity)) (PreH20 : (0 <= option_2)) (PreH21 : (option_2 <= 4)) (PreH22 : (0 <= best)) (PreH23 : (best <= (150000 * (item + 1 ) ))) (PreH24 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH25 : (0 <= main_cost)) (PreH26 : (main_cost <= 1000)) (PreH27 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH28 : (0 <= main_value)) (PreH29 : (main_value <= 50000)) (PreH30 : (0 <= first_cost)) (PreH31 : (first_cost <= 3201)) (PreH32 : (0 <= second_cost)) (PreH33 : (second_cost <= 3201)) (PreH34 : (0 <= first_value)) (PreH35 : (first_value <= 50000)) (PreH36 : (0 <= second_value)) (PreH37 : (second_value <= 50000)) (PreH38 : (has_main = 1)) (PreH39 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH40 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH41 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH42 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH43 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "option" ) )) # Int  |-> option_2)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ ((option_2 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (option_2 + 1 )) ”
.

Definition maximize_shopping_value_safety_wit_102 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (main_cost > money)) (PreH2 : (option_2 <> 3)) (PreH3 : (option_2 <> 2)) (PreH4 : (option_2 <> 3)) (PreH5 : (option_2 <> 1)) (PreH6 : (option_2 < 4)) (PreH7 : (1 <= budget)) (PreH8 : (budget <= 32000)) (PreH9 : (1 <= item_count)) (PreH10 : (item_count <= 60)) (PreH11 : (capacity = (budget ÷ 10 ))) (PreH12 : (0 <= capacity)) (PreH13 : (capacity <= 3200)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH15 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH16 : (0 <= item)) (PreH17 : (item < item_count)) (PreH18 : (0 <= money)) (PreH19 : (money <= capacity)) (PreH20 : (0 <= option_2)) (PreH21 : (option_2 <= 4)) (PreH22 : (0 <= best)) (PreH23 : (best <= (150000 * (item + 1 ) ))) (PreH24 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH25 : (0 <= main_cost)) (PreH26 : (main_cost <= 1000)) (PreH27 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH28 : (0 <= main_value)) (PreH29 : (main_value <= 50000)) (PreH30 : (0 <= first_cost)) (PreH31 : (first_cost <= 3201)) (PreH32 : (0 <= second_cost)) (PreH33 : (second_cost <= 3201)) (PreH34 : (0 <= first_value)) (PreH35 : (first_value <= 50000)) (PreH36 : (0 <= second_value)) (PreH37 : (second_value <= 50000)) (PreH38 : (has_main = 1)) (PreH39 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH40 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH41 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH42 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH43 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "option" ) )) # Int  |-> option_2)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maximize_shopping_value_safety_wit_103 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (money <= capacity)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item < item_count)) (PreH13 : (0 <= money)) (PreH14 : (money <= (capacity + 1 ))) (PreH15 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH16 : (0 <= main_cost)) (PreH17 : (main_cost <= 1000)) (PreH18 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH19 : (0 <= main_value)) (PreH20 : (main_value <= 50000)) (PreH21 : (0 <= first_cost)) (PreH22 : (first_cost <= 3201)) (PreH23 : (0 <= second_cost)) (PreH24 : (second_cost <= 3201)) (PreH25 : (0 <= first_value)) (PreH26 : (first_value <= 50000)) (PreH27 : (0 <= second_value)) (PreH28 : (second_value <= 50000)) (PreH29 : (has_main = 0)) (PreH30 : ((Znth 2 (Znth item data inhabitant) 0) <> 0)) (PreH31 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH32 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))) (PreH33 : (has_main = 0)),
  (IntArray2.full dp 61 3201 table )
  **  ((( &( "best" ) )) # Int  |-> ((@Znth Z) (money) ((Znth item table inhabitant)) (0)))
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
|--
  “ ((item + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (item + 1 )) ”
.

Definition maximize_shopping_value_safety_wit_104 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (option_2 >= 4)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item < item_count)) (PreH13 : (0 <= money)) (PreH14 : (money <= capacity)) (PreH15 : (0 <= option_2)) (PreH16 : (option_2 <= 4)) (PreH17 : (0 <= best)) (PreH18 : (best <= (150000 * (item + 1 ) ))) (PreH19 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH20 : (0 <= main_cost)) (PreH21 : (main_cost <= 1000)) (PreH22 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH23 : (0 <= main_value)) (PreH24 : (main_value <= 50000)) (PreH25 : (0 <= first_cost)) (PreH26 : (first_cost <= 3201)) (PreH27 : (0 <= second_cost)) (PreH28 : (second_cost <= 3201)) (PreH29 : (0 <= first_value)) (PreH30 : (first_value <= 50000)) (PreH31 : (0 <= second_value)) (PreH32 : (second_value <= 50000)) (PreH33 : (has_main = 1)) (PreH34 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH35 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH36 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH37 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH38 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ ((item + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (item + 1 )) ”
.

Definition maximize_shopping_value_safety_wit_105 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (option_2 >= 4)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item < item_count)) (PreH13 : (0 <= money)) (PreH14 : (money <= capacity)) (PreH15 : (0 <= option_2)) (PreH16 : (option_2 <= 4)) (PreH17 : (0 <= best)) (PreH18 : (best <= (150000 * (item + 1 ) ))) (PreH19 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH20 : (0 <= main_cost)) (PreH21 : (main_cost <= 1000)) (PreH22 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH23 : (0 <= main_value)) (PreH24 : (main_value <= 50000)) (PreH25 : (0 <= first_cost)) (PreH26 : (first_cost <= 3201)) (PreH27 : (0 <= second_cost)) (PreH28 : (second_cost <= 3201)) (PreH29 : (0 <= first_value)) (PreH30 : (first_value <= 50000)) (PreH31 : (0 <= second_value)) (PreH32 : (second_value <= 50000)) (PreH33 : (has_main = 1)) (PreH34 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH35 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH36 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH37 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH38 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maximize_shopping_value_safety_wit_106 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (money <= capacity)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item < item_count)) (PreH13 : (0 <= money)) (PreH14 : (money <= (capacity + 1 ))) (PreH15 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH16 : (0 <= main_cost)) (PreH17 : (main_cost <= 1000)) (PreH18 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH19 : (0 <= main_value)) (PreH20 : (main_value <= 50000)) (PreH21 : (0 <= first_cost)) (PreH22 : (first_cost <= 3201)) (PreH23 : (0 <= second_cost)) (PreH24 : (second_cost <= 3201)) (PreH25 : (0 <= first_value)) (PreH26 : (first_value <= 50000)) (PreH27 : (0 <= second_value)) (PreH28 : (second_value <= 50000)) (PreH29 : (has_main = 0)) (PreH30 : ((Znth 2 (Znth item data inhabitant) 0) <> 0)) (PreH31 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH32 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))) (PreH33 : (has_main = 0)),
  (IntArray2.full dp 61 3201 table )
  **  ((( &( "best" ) )) # Int  |-> ((@Znth Z) (money) ((Znth item table inhabitant)) (0)))
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maximize_shopping_value_safety_wit_107 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (option_2 >= 4)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item < item_count)) (PreH13 : (0 <= money)) (PreH14 : (money <= capacity)) (PreH15 : (0 <= option_2)) (PreH16 : (option_2 <= 4)) (PreH17 : (0 <= best)) (PreH18 : (best <= (150000 * (item + 1 ) ))) (PreH19 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH20 : (0 <= main_cost)) (PreH21 : (main_cost <= 1000)) (PreH22 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH23 : (0 <= main_value)) (PreH24 : (main_value <= 50000)) (PreH25 : (0 <= first_cost)) (PreH26 : (first_cost <= 3201)) (PreH27 : (0 <= second_cost)) (PreH28 : (second_cost <= 3201)) (PreH29 : (0 <= first_value)) (PreH30 : (first_value <= 50000)) (PreH31 : (0 <= second_value)) (PreH32 : (second_value <= 50000)) (PreH33 : (has_main = 1)) (PreH34 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH35 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH36 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH37 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH38 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full dp 61 3201 ((@replace_Znth (@list Z)) ((item + 1 )) (((@replace_Znth Z) (money) (best) ((Znth (item + 1 ) table inhabitant)))) (table)) )
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
|--
  “ ((money + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (money + 1 )) ”
.

Definition maximize_shopping_value_safety_wit_108 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (option_2 >= 4)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item < item_count)) (PreH13 : (0 <= money)) (PreH14 : (money <= capacity)) (PreH15 : (0 <= option_2)) (PreH16 : (option_2 <= 4)) (PreH17 : (0 <= best)) (PreH18 : (best <= (150000 * (item + 1 ) ))) (PreH19 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH20 : (0 <= main_cost)) (PreH21 : (main_cost <= 1000)) (PreH22 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH23 : (0 <= main_value)) (PreH24 : (main_value <= 50000)) (PreH25 : (0 <= first_cost)) (PreH26 : (first_cost <= 3201)) (PreH27 : (0 <= second_cost)) (PreH28 : (second_cost <= 3201)) (PreH29 : (0 <= first_value)) (PreH30 : (first_value <= 50000)) (PreH31 : (0 <= second_value)) (PreH32 : (second_value <= 50000)) (PreH33 : (has_main = 1)) (PreH34 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH35 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH36 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH37 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH38 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full dp 61 3201 ((@replace_Znth (@list Z)) ((item + 1 )) (((@replace_Znth Z) (money) (best) ((Znth (item + 1 ) table inhabitant)))) (table)) )
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maximize_shopping_value_safety_wit_109 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (money <= capacity)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item < item_count)) (PreH13 : (0 <= money)) (PreH14 : (money <= (capacity + 1 ))) (PreH15 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH16 : (0 <= main_cost)) (PreH17 : (main_cost <= 1000)) (PreH18 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH19 : (0 <= main_value)) (PreH20 : (main_value <= 50000)) (PreH21 : (0 <= first_cost)) (PreH22 : (first_cost <= 3201)) (PreH23 : (0 <= second_cost)) (PreH24 : (second_cost <= 3201)) (PreH25 : (0 <= first_value)) (PreH26 : (first_value <= 50000)) (PreH27 : (0 <= second_value)) (PreH28 : (second_value <= 50000)) (PreH29 : (has_main = 0)) (PreH30 : ((Znth 2 (Znth item data inhabitant) 0) <> 0)) (PreH31 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH32 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))) (PreH33 : (has_main = 0)),
  (IntArray2.full dp 61 3201 ((@replace_Znth (@list Z)) ((item + 1 )) (((@replace_Znth Z) (money) (((@Znth Z) (money) ((Znth item table inhabitant)) (0))) ((Znth (item + 1 ) table inhabitant)))) (table)) )
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
|--
  “ ((money + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (money + 1 )) ”
.

Definition maximize_shopping_value_safety_wit_110 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (money <= capacity)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item < item_count)) (PreH13 : (0 <= money)) (PreH14 : (money <= (capacity + 1 ))) (PreH15 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH16 : (0 <= main_cost)) (PreH17 : (main_cost <= 1000)) (PreH18 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH19 : (0 <= main_value)) (PreH20 : (main_value <= 50000)) (PreH21 : (0 <= first_cost)) (PreH22 : (first_cost <= 3201)) (PreH23 : (0 <= second_cost)) (PreH24 : (second_cost <= 3201)) (PreH25 : (0 <= first_value)) (PreH26 : (first_value <= 50000)) (PreH27 : (0 <= second_value)) (PreH28 : (second_value <= 50000)) (PreH29 : (has_main = 0)) (PreH30 : ((Znth 2 (Znth item data inhabitant) 0) <> 0)) (PreH31 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH32 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))) (PreH33 : (has_main = 0)),
  (IntArray2.full dp 61 3201 ((@replace_Znth (@list Z)) ((item + 1 )) (((@replace_Znth Z) (money) (((@Znth Z) (money) ((Znth item table inhabitant)) (0))) ((Znth (item + 1 ) table inhabitant)))) (table)) )
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "money" ) )) # Int  |-> money)
  **  ((( &( "main_cost" ) )) # Int  |-> main_cost)
  **  ((( &( "main_value" ) )) # Int  |-> main_value)
  **  ((( &( "first_cost" ) )) # Int  |-> first_cost)
  **  ((( &( "second_cost" ) )) # Int  |-> second_cost)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  ((( &( "second_value" ) )) # Int  |-> second_value)
  **  ((( &( "has_main" ) )) # Int  |-> has_main)
  **  (IntArray2.full items 60 3 data )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maximize_shopping_value_safety_wit_111 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (money > capacity)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item < item_count)) (PreH13 : (0 <= money)) (PreH14 : (money <= (capacity + 1 ))) (PreH15 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH16 : (0 <= main_cost)) (PreH17 : (main_cost <= 1000)) (PreH18 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH19 : (0 <= main_value)) (PreH20 : (main_value <= 50000)) (PreH21 : (0 <= first_cost)) (PreH22 : (first_cost <= 3201)) (PreH23 : (0 <= second_cost)) (PreH24 : (second_cost <= 3201)) (PreH25 : (0 <= first_value)) (PreH26 : (first_value <= 50000)) (PreH27 : (0 <= second_value)) (PreH28 : (second_value <= 50000)) (PreH29 : (has_main = 0)) (PreH30 : ((Znth 2 (Znth item data inhabitant) 0) <> 0)) (PreH31 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH32 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ ((item + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (item + 1 )) ”
.

Definition maximize_shopping_value_safety_wit_112 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (money > capacity)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item < item_count)) (PreH13 : (0 <= money)) (PreH14 : (money <= (capacity + 1 ))) (PreH15 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH16 : (0 <= main_cost)) (PreH17 : (main_cost <= 1000)) (PreH18 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH19 : (0 <= main_value)) (PreH20 : (main_value <= 50000)) (PreH21 : (0 <= first_cost)) (PreH22 : (first_cost <= 3201)) (PreH23 : (0 <= second_cost)) (PreH24 : (second_cost <= 3201)) (PreH25 : (0 <= first_value)) (PreH26 : (first_value <= 50000)) (PreH27 : (0 <= second_value)) (PreH28 : (second_value <= 50000)) (PreH29 : (has_main = 0)) (PreH30 : ((Znth 2 (Znth item data inhabitant) 0) <> 0)) (PreH31 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH32 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maximize_shopping_value_safety_wit_113 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (money > capacity)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item < item_count)) (PreH13 : (0 <= money)) (PreH14 : (money <= (capacity + 1 ))) (PreH15 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH16 : (0 <= main_cost)) (PreH17 : (main_cost <= 1000)) (PreH18 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH19 : (0 <= main_value)) (PreH20 : (main_value <= 50000)) (PreH21 : (0 <= first_cost)) (PreH22 : (first_cost <= 3201)) (PreH23 : (0 <= second_cost)) (PreH24 : (second_cost <= 3201)) (PreH25 : (0 <= first_value)) (PreH26 : (first_value <= 50000)) (PreH27 : (0 <= second_value)) (PreH28 : (second_value <= 50000)) (PreH29 : (has_main = 1)) (PreH30 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH31 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH32 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH33 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ ((item + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (item + 1 )) ”
.

Definition maximize_shopping_value_safety_wit_114 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (money > capacity)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item < item_count)) (PreH13 : (0 <= money)) (PreH14 : (money <= (capacity + 1 ))) (PreH15 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH16 : (0 <= main_cost)) (PreH17 : (main_cost <= 1000)) (PreH18 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH19 : (0 <= main_value)) (PreH20 : (main_value <= 50000)) (PreH21 : (0 <= first_cost)) (PreH22 : (first_cost <= 3201)) (PreH23 : (0 <= second_cost)) (PreH24 : (second_cost <= 3201)) (PreH25 : (0 <= first_value)) (PreH26 : (first_value <= 50000)) (PreH27 : (0 <= second_value)) (PreH28 : (second_value <= 50000)) (PreH29 : (has_main = 1)) (PreH30 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH31 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH32 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH33 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "item_count" ) )) # Int  |-> item_count)
  **  ((( &( "items" ) )) # Ptr  |-> items)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maximize_shopping_value_entail_wit_1 :=
(
forall (data: (@list (@list Z))) (table: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= budget)) (PreH2 : (budget <= 32000)) (PreH3 : (1 <= item_count)) (PreH4 : (item_count <= 60)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH6 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))),
  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  EX (table_2: (@list (@list Z))) ,
  “ (1 <= budget) ”
  &&  “ (budget <= 32000) ”
  &&  “ (1 <= item_count) ”
  &&  “ (item_count <= 60) ”
  &&  “ ((budget ÷ 10 ) = (budget ÷ 10 )) ”
  &&  “ (0 <= (budget ÷ 10 )) ”
  &&  “ ((budget ÷ 10 ) <= 3200) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0)))) ”
  &&  “ forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0)) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= ((budget ÷ 10 ) + 1 )) ”
  &&  “ (ShoppingTable data table_2 item_count (budget ÷ 10 ) 0 0 ) ”
  &&  “ forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= 0)) /\ (0 <= m)) /\ (m <= (budget ÷ 10 ))) /\ ((r < 0) \/ (m < 0))) -> ((0 <= (Znth m (Znth r table_2 inhabitant) 0)) /\ ((Znth m (Znth r table_2 inhabitant) 0) <= (150000 * r )))) ”
  &&  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table_2 )
) \/
(
forall (data: (@list (@list Z))) (table: (@list (@list Z))) (budget: Z) (item_count: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= budget)) (PreH2 : (budget <= 32000)) (PreH3 : (1 <= item_count)) (PreH4 : (item_count <= 60)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH6 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))),
  TT && emp 
|--
  “ forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= 0)) /\ (0 <= m)) /\ (m <= (budget ÷ 10 ))) /\ ((r < 0) \/ (m < 0))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r )))) ”
  &&  “ (ShoppingTable data table item_count (budget ÷ 10 ) 0 0 ) ”
  &&  “ (0 <= ((budget ÷ 10 ) + 1 )) ”
  &&  “ ((budget ÷ 10 ) <= 3200) ”
  &&  “ (0 <= (budget ÷ 10 )) ”
  &&  emp
).

Definition maximize_shopping_value_entail_wit_1_split_goal_1 :=
forall (data: (@list (@list Z))) (table: (@list (@list Z))) (budget: Z) (item_count: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= budget)) (PreH2 : (budget <= 32000)) (PreH3 : (1 <= item_count)) (PreH4 : (item_count <= 60)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH6 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))),
  forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= 0)) /\ (0 <= m)) /\ (m <= (budget ÷ 10 ))) /\ ((r < 0) \/ (m < 0))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))
.

Definition maximize_shopping_value_entail_wit_1_split_goal_2 :=
forall (data: (@list (@list Z))) (table: (@list (@list Z))) (budget: Z) (item_count: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= budget)) (PreH2 : (budget <= 32000)) (PreH3 : (1 <= item_count)) (PreH4 : (item_count <= 60)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH6 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))),
  (ShoppingTable data table item_count (budget ÷ 10 ) 0 0 )
.

Definition maximize_shopping_value_entail_wit_1_split_goal_3 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= budget)) (PreH2 : (budget <= 32000)) (PreH3 : (1 <= item_count)) (PreH4 : (item_count <= 60)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH6 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))),
  (0 <= ((budget ÷ 10 ) + 1 ))
.

Definition maximize_shopping_value_entail_wit_1_split_goal_4 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= budget)) (PreH2 : (budget <= 32000)) (PreH3 : (1 <= item_count)) (PreH4 : (item_count <= 60)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH6 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))),
  ((budget ÷ 10 ) <= 3200)
.

Definition maximize_shopping_value_entail_wit_1_split_goal_5 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= budget)) (PreH2 : (budget <= 32000)) (PreH3 : (1 <= item_count)) (PreH4 : (item_count <= 60)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH6 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))),
  (0 <= (budget ÷ 10 ))
.

Definition maximize_shopping_value_entail_wit_2 :=
(
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (money: Z)  `(Inhabited (@list Z)) (PreH1 : (money <= capacity)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= money)) (PreH12 : (money <= (capacity + 1 ))) (PreH13 : (ShoppingTable data table item_count capacity 0 money )) (PreH14 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= 0)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < 0) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full dp 61 3201 ((@replace_Znth (@list Z)) (0) (((@replace_Znth Z) (money) (0) ((Znth 0 table inhabitant)))) (table)) )
  **  (IntArray2.full items 60 3 data )
|--
  EX (table_2: (@list (@list Z))) ,
  “ (1 <= budget) ”
  &&  “ (budget <= 32000) ”
  &&  “ (1 <= item_count) ”
  &&  “ (item_count <= 60) ”
  &&  “ (capacity = (budget ÷ 10 )) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 3200) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0)))) ”
  &&  “ forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0)) ”
  &&  “ (0 <= (money + 1 )) ”
  &&  “ ((money + 1 ) <= (capacity + 1 )) ”
  &&  “ (ShoppingTable data table_2 item_count capacity 0 (money + 1 ) ) ”
  &&  “ forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= 0)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < 0) \/ (m < (money + 1 )))) -> ((0 <= (Znth m (Znth r table_2 inhabitant) 0)) /\ ((Znth m (Znth r table_2 inhabitant) 0) <= (150000 * r )))) ”
  &&  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table_2 )
) \/
(
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (money: Z)  `(Inhabited (@list Z)) (PreH1 : (money <= capacity)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= money)) (PreH12 : (money <= (capacity + 1 ))) (PreH13 : (ShoppingTable data table item_count capacity 0 money )) (PreH14 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= 0)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < 0) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  TT && emp 
|--
  “ forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= 0)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < 0) \/ (m < (money + 1 )))) -> ((0 <= (Znth m (Znth r ((@replace_Znth (@list Z)) (0) (((@replace_Znth Z) (money) (0) ((Znth 0 table inhabitant)))) (table)) inhabitant) 0)) /\ ((Znth m (Znth r ((@replace_Znth (@list Z)) (0) (((@replace_Znth Z) (money) (0) ((Znth 0 table inhabitant)))) (table)) inhabitant) 0) <= (150000 * r )))) ”
  &&  “ (ShoppingTable data ((@replace_Znth (@list Z)) (0) (((@replace_Znth Z) (money) (0) ((Znth 0 table inhabitant)))) (table)) item_count (budget ÷ 10 ) 0 (money + 1 ) ) ”
  &&  emp
).

Definition maximize_shopping_value_entail_wit_2_split_goal_1 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (money: Z)  `(Inhabited (@list Z)) (PreH1 : (money <= capacity)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= money)) (PreH12 : (money <= (capacity + 1 ))) (PreH13 : (ShoppingTable data table item_count capacity 0 money )) (PreH14 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= 0)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < 0) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= 0)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < 0) \/ (m < (money + 1 )))) -> ((0 <= (Znth m (Znth r ((@replace_Znth (@list Z)) (0) (((@replace_Znth Z) (money) (0) ((Znth 0 table inhabitant)))) (table)) inhabitant) 0)) /\ ((Znth m (Znth r ((@replace_Znth (@list Z)) (0) (((@replace_Znth Z) (money) (0) ((Znth 0 table inhabitant)))) (table)) inhabitant) 0) <= (150000 * r ))))
.

Definition maximize_shopping_value_entail_wit_2_split_goal_2 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (money: Z)  `(Inhabited (@list Z)) (PreH1 : (money <= capacity)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= money)) (PreH12 : (money <= (capacity + 1 ))) (PreH13 : (ShoppingTable data table item_count capacity 0 money )) (PreH14 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= 0)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < 0) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (ShoppingTable data ((@replace_Znth (@list Z)) (0) (((@replace_Znth Z) (money) (0) ((Znth 0 table inhabitant)))) (table)) item_count (budget ÷ 10 ) 0 (money + 1 ) )
.

Definition maximize_shopping_value_entail_wit_3 :=
(
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (money: Z)  `(Inhabited (@list Z)) (PreH1 : (money > capacity)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= money)) (PreH12 : (money <= (capacity + 1 ))) (PreH13 : (ShoppingTable data table item_count capacity 0 money )) (PreH14 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= 0)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < 0) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  EX (table_2: (@list (@list Z))) ,
  “ (1 <= budget) ”
  &&  “ (budget <= 32000) ”
  &&  “ (1 <= item_count) ”
  &&  “ (item_count <= 60) ”
  &&  “ (capacity = (budget ÷ 10 )) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 3200) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0)))) ”
  &&  “ forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0)) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= item_count) ”
  &&  “ (ShoppingTable data table_2 item_count capacity 0 (capacity + 1 ) ) ”
  &&  “ forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= 0)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < 0) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table_2 inhabitant) 0)) /\ ((Znth m (Znth r table_2 inhabitant) 0) <= (150000 * r )))) ”
  &&  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table_2 )
) \/
(
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (money: Z)  `(Inhabited (@list Z)) (PreH1 : (money > capacity)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= money)) (PreH12 : (money <= (capacity + 1 ))) (PreH13 : (ShoppingTable data table item_count capacity 0 money )) (PreH14 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= 0)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < 0) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  TT && emp 
|--
  “ forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= 0)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < 0) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r )))) ”
  &&  “ (ShoppingTable data table item_count (budget ÷ 10 ) 0 ((budget ÷ 10 ) + 1 ) ) ”
  &&  emp
).

Definition maximize_shopping_value_entail_wit_3_split_goal_1 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (money: Z)  `(Inhabited (@list Z)) (PreH1 : (money > capacity)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= money)) (PreH12 : (money <= (capacity + 1 ))) (PreH13 : (ShoppingTable data table item_count capacity 0 money )) (PreH14 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= 0)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < 0) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= 0)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < 0) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))
.

Definition maximize_shopping_value_entail_wit_3_split_goal_2 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (money: Z)  `(Inhabited (@list Z)) (PreH1 : (money > capacity)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= money)) (PreH12 : (money <= (capacity + 1 ))) (PreH13 : (ShoppingTable data table item_count capacity 0 money )) (PreH14 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= 0)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < 0) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (ShoppingTable data table item_count (budget ÷ 10 ) 0 ((budget ÷ 10 ) + 1 ) )
.

Definition maximize_shopping_value_entail_wit_4 :=
(
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (2) ((Znth item data inhabitant)) (0)) = 0)) (PreH2 : (item < item_count)) (PreH3 : (1 <= budget)) (PreH4 : (budget <= 32000)) (PreH5 : (1 <= item_count)) (PreH6 : (item_count <= 60)) (PreH7 : (capacity = (budget ÷ 10 ))) (PreH8 : (0 <= capacity)) (PreH9 : (capacity <= 3200)) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH11 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH12 : (0 <= item)) (PreH13 : (item <= item_count)) (PreH14 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH15 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  EX (table_2: (@list (@list Z))) ,
  “ (1 <= budget) ”
  &&  “ (budget <= 32000) ”
  &&  “ (1 <= item_count) ”
  &&  “ (item_count <= 60) ”
  &&  “ (capacity = (budget ÷ 10 )) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 3200) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0)))) ”
  &&  “ forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0)) ”
  &&  “ (0 <= item) ”
  &&  “ (item < item_count) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= item_count) ”
  &&  “ (1 = 1) ”
  &&  “ ((Znth 2 (Znth item data inhabitant) 0) = 0) ”
  &&  “ ((((@Znth Z) (0) ((Znth item data inhabitant)) (0)) ÷ 10 ) = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 )) ”
  &&  “ (0 <= (((@Znth Z) (0) ((Znth item data inhabitant)) (0)) ÷ 10 )) ”
  &&  “ ((((@Znth Z) (0) ((Znth item data inhabitant)) (0)) ÷ 10 ) <= 1000) ”
  &&  “ ((((@Znth Z) (0) ((Znth item data inhabitant)) (0)) * ((@Znth Z) (1) ((Znth item data inhabitant)) (0)) ) = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) )) ”
  &&  “ (0 <= (((@Znth Z) (0) ((Znth item data inhabitant)) (0)) * ((@Znth Z) (1) ((Znth item data inhabitant)) (0)) )) ”
  &&  “ ((((@Znth Z) (0) ((Znth item data inhabitant)) (0)) * ((@Znth Z) (1) ((Znth item data inhabitant)) (0)) ) <= 50000) ”
  &&  “ (0 <= 3201) ”
  &&  “ (3201 <= 3201) ”
  &&  “ (0 <= 3201) ”
  &&  “ (3201 <= 3201) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 50000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 50000) ”
  &&  “ (ShoppingAttachments data item 0 3201 0 3201 0 ) ”
  &&  “ (ShoppingTable data table_2 item_count capacity item (capacity + 1 ) ) ”
  &&  “ forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table_2 inhabitant) 0)) /\ ((Znth m (Znth r table_2 inhabitant) 0) <= (150000 * r )))) ”
  &&  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table_2 )
) \/
(
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (2) ((Znth item data inhabitant)) (0)) = 0)) (PreH2 : (item < item_count)) (PreH3 : (1 <= budget)) (PreH4 : (budget <= 32000)) (PreH5 : (1 <= item_count)) (PreH6 : (item_count <= 60)) (PreH7 : (capacity = (budget ÷ 10 ))) (PreH8 : (0 <= capacity)) (PreH9 : (capacity <= 3200)) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH11 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH12 : (0 <= item)) (PreH13 : (item <= item_count)) (PreH14 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH15 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  TT && emp 
|--
  “ (ShoppingAttachments data item 0 3201 0 3201 0 ) ”
  &&  “ ((((@Znth Z) (0) ((Znth item data inhabitant)) (0)) ÷ 10 ) <= 1000) ”
  &&  “ (0 <= (((@Znth Z) (0) ((Znth item data inhabitant)) (0)) ÷ 10 )) ”
  &&  emp
).

Definition maximize_shopping_value_entail_wit_4_split_goal_1 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (2) ((Znth item data inhabitant)) (0)) = 0)) (PreH2 : (item < item_count)) (PreH3 : (1 <= budget)) (PreH4 : (budget <= 32000)) (PreH5 : (1 <= item_count)) (PreH6 : (item_count <= 60)) (PreH7 : (capacity = (budget ÷ 10 ))) (PreH8 : (0 <= capacity)) (PreH9 : (capacity <= 3200)) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH11 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH12 : (0 <= item)) (PreH13 : (item <= item_count)) (PreH14 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH15 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (ShoppingAttachments data item 0 3201 0 3201 0 )
.

Definition maximize_shopping_value_entail_wit_4_split_goal_2 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (2) ((Znth item data inhabitant)) (0)) = 0)) (PreH2 : (item < item_count)) (PreH3 : (1 <= budget)) (PreH4 : (budget <= 32000)) (PreH5 : (1 <= item_count)) (PreH6 : (item_count <= 60)) (PreH7 : (capacity = (budget ÷ 10 ))) (PreH8 : (0 <= capacity)) (PreH9 : (capacity <= 3200)) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH11 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH12 : (0 <= item)) (PreH13 : (item <= item_count)) (PreH14 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH15 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  ((((@Znth Z) (0) ((Znth item data inhabitant)) (0)) ÷ 10 ) <= 1000)
.

Definition maximize_shopping_value_entail_wit_4_split_goal_3 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (2) ((Znth item data inhabitant)) (0)) = 0)) (PreH2 : (item < item_count)) (PreH3 : (1 <= budget)) (PreH4 : (budget <= 32000)) (PreH5 : (1 <= item_count)) (PreH6 : (item_count <= 60)) (PreH7 : (capacity = (budget ÷ 10 ))) (PreH8 : (0 <= capacity)) (PreH9 : (capacity <= 3200)) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH11 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH12 : (0 <= item)) (PreH13 : (item <= item_count)) (PreH14 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH15 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (0 <= (((@Znth Z) (0) ((Znth item data inhabitant)) (0)) ÷ 10 ))
.

Definition maximize_shopping_value_entail_wit_5_1 :=
(
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (attachment: Z) (has_main: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z)  `(Inhabited (@list Z)) (PreH1 : (first_cost = 3201)) (PreH2 : (((@Znth Z) (2) ((Znth attachment data inhabitant)) (0)) = (item + 1 ))) (PreH3 : (attachment < item_count)) (PreH4 : (1 <= budget)) (PreH5 : (budget <= 32000)) (PreH6 : (1 <= item_count)) (PreH7 : (item_count <= 60)) (PreH8 : (capacity = (budget ÷ 10 ))) (PreH9 : (0 <= capacity)) (PreH10 : (capacity <= 3200)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH12 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH13 : (0 <= item)) (PreH14 : (item < item_count)) (PreH15 : (0 <= attachment)) (PreH16 : (attachment <= item_count)) (PreH17 : (has_main = 1)) (PreH18 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH19 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH20 : (0 <= main_cost)) (PreH21 : (main_cost <= 1000)) (PreH22 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH23 : (0 <= main_value)) (PreH24 : (main_value <= 50000)) (PreH25 : (0 <= first_cost)) (PreH26 : (first_cost <= 3201)) (PreH27 : (0 <= second_cost)) (PreH28 : (second_cost <= 3201)) (PreH29 : (0 <= first_value)) (PreH30 : (first_value <= 50000)) (PreH31 : (0 <= second_value)) (PreH32 : (second_value <= 50000)) (PreH33 : (ShoppingAttachments data item attachment first_cost first_value second_cost second_value )) (PreH34 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH35 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  EX (table_2: (@list (@list Z))) ,
  “ (1 <= budget) ”
  &&  “ (budget <= 32000) ”
  &&  “ (1 <= item_count) ”
  &&  “ (item_count <= 60) ”
  &&  “ (capacity = (budget ÷ 10 )) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 3200) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0)))) ”
  &&  “ forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0)) ”
  &&  “ (0 <= item) ”
  &&  “ (item < item_count) ”
  &&  “ (0 <= (attachment + 1 )) ”
  &&  “ ((attachment + 1 ) <= item_count) ”
  &&  “ (has_main = 1) ”
  &&  “ ((Znth 2 (Znth item data inhabitant) 0) = 0) ”
  &&  “ (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 )) ”
  &&  “ (0 <= main_cost) ”
  &&  “ (main_cost <= 1000) ”
  &&  “ (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) )) ”
  &&  “ (0 <= main_value) ”
  &&  “ (main_value <= 50000) ”
  &&  “ (0 <= (((@Znth Z) (0) ((Znth attachment data inhabitant)) (0)) ÷ 10 )) ”
  &&  “ ((((@Znth Z) (0) ((Znth attachment data inhabitant)) (0)) ÷ 10 ) <= 3201) ”
  &&  “ (0 <= second_cost) ”
  &&  “ (second_cost <= 3201) ”
  &&  “ (0 <= (((@Znth Z) (0) ((Znth attachment data inhabitant)) (0)) * ((@Znth Z) (1) ((Znth attachment data inhabitant)) (0)) )) ”
  &&  “ ((((@Znth Z) (0) ((Znth attachment data inhabitant)) (0)) * ((@Znth Z) (1) ((Znth attachment data inhabitant)) (0)) ) <= 50000) ”
  &&  “ (0 <= second_value) ”
  &&  “ (second_value <= 50000) ”
  &&  “ (ShoppingAttachments data item (attachment + 1 ) (((@Znth Z) (0) ((Znth attachment data inhabitant)) (0)) ÷ 10 ) (((@Znth Z) (0) ((Znth attachment data inhabitant)) (0)) * ((@Znth Z) (1) ((Znth attachment data inhabitant)) (0)) ) second_cost second_value ) ”
  &&  “ (ShoppingTable data table_2 item_count capacity item (capacity + 1 ) ) ”
  &&  “ forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table_2 inhabitant) 0)) /\ ((Znth m (Znth r table_2 inhabitant) 0) <= (150000 * r )))) ”
  &&  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table_2 )
) \/
(
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (attachment: Z) (has_main: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z)  `(Inhabited (@list Z)) (PreH1 : (first_cost = 3201)) (PreH2 : (((@Znth Z) (2) ((Znth attachment data inhabitant)) (0)) = (item + 1 ))) (PreH3 : (attachment < item_count)) (PreH4 : (1 <= budget)) (PreH5 : (budget <= 32000)) (PreH6 : (1 <= item_count)) (PreH7 : (item_count <= 60)) (PreH8 : (capacity = (budget ÷ 10 ))) (PreH9 : (0 <= capacity)) (PreH10 : (capacity <= 3200)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH12 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH13 : (0 <= item)) (PreH14 : (item < item_count)) (PreH15 : (0 <= attachment)) (PreH16 : (attachment <= item_count)) (PreH17 : (has_main = 1)) (PreH18 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH19 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH20 : (0 <= main_cost)) (PreH21 : (main_cost <= 1000)) (PreH22 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH23 : (0 <= main_value)) (PreH24 : (main_value <= 50000)) (PreH25 : (0 <= first_cost)) (PreH26 : (first_cost <= 3201)) (PreH27 : (0 <= second_cost)) (PreH28 : (second_cost <= 3201)) (PreH29 : (0 <= first_value)) (PreH30 : (first_value <= 50000)) (PreH31 : (0 <= second_value)) (PreH32 : (second_value <= 50000)) (PreH33 : (ShoppingAttachments data item attachment first_cost first_value second_cost second_value )) (PreH34 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH35 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  TT && emp 
|--
  “ (ShoppingAttachments data item (attachment + 1 ) (((@Znth Z) (0) ((Znth attachment data inhabitant)) (0)) ÷ 10 ) (((@Znth Z) (0) ((Znth attachment data inhabitant)) (0)) * ((@Znth Z) (1) ((Znth attachment data inhabitant)) (0)) ) second_cost second_value ) ”
  &&  “ ((((@Znth Z) (0) ((Znth attachment data inhabitant)) (0)) ÷ 10 ) <= 3201) ”
  &&  “ (0 <= (((@Znth Z) (0) ((Znth attachment data inhabitant)) (0)) ÷ 10 )) ”
  &&  emp
).

Definition maximize_shopping_value_entail_wit_5_1_split_goal_1 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (attachment: Z) (has_main: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z)  `(Inhabited (@list Z)) (PreH1 : (first_cost = 3201)) (PreH2 : (((@Znth Z) (2) ((Znth attachment data inhabitant)) (0)) = (item + 1 ))) (PreH3 : (attachment < item_count)) (PreH4 : (1 <= budget)) (PreH5 : (budget <= 32000)) (PreH6 : (1 <= item_count)) (PreH7 : (item_count <= 60)) (PreH8 : (capacity = (budget ÷ 10 ))) (PreH9 : (0 <= capacity)) (PreH10 : (capacity <= 3200)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH12 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH13 : (0 <= item)) (PreH14 : (item < item_count)) (PreH15 : (0 <= attachment)) (PreH16 : (attachment <= item_count)) (PreH17 : (has_main = 1)) (PreH18 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH19 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH20 : (0 <= main_cost)) (PreH21 : (main_cost <= 1000)) (PreH22 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH23 : (0 <= main_value)) (PreH24 : (main_value <= 50000)) (PreH25 : (0 <= first_cost)) (PreH26 : (first_cost <= 3201)) (PreH27 : (0 <= second_cost)) (PreH28 : (second_cost <= 3201)) (PreH29 : (0 <= first_value)) (PreH30 : (first_value <= 50000)) (PreH31 : (0 <= second_value)) (PreH32 : (second_value <= 50000)) (PreH33 : (ShoppingAttachments data item attachment first_cost first_value second_cost second_value )) (PreH34 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH35 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (ShoppingAttachments data item (attachment + 1 ) (((@Znth Z) (0) ((Znth attachment data inhabitant)) (0)) ÷ 10 ) (((@Znth Z) (0) ((Znth attachment data inhabitant)) (0)) * ((@Znth Z) (1) ((Znth attachment data inhabitant)) (0)) ) second_cost second_value )
.

Definition maximize_shopping_value_entail_wit_5_1_split_goal_2 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (attachment: Z) (has_main: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z)  `(Inhabited (@list Z)) (PreH1 : (first_cost = 3201)) (PreH2 : (((@Znth Z) (2) ((Znth attachment data inhabitant)) (0)) = (item + 1 ))) (PreH3 : (attachment < item_count)) (PreH4 : (1 <= budget)) (PreH5 : (budget <= 32000)) (PreH6 : (1 <= item_count)) (PreH7 : (item_count <= 60)) (PreH8 : (capacity = (budget ÷ 10 ))) (PreH9 : (0 <= capacity)) (PreH10 : (capacity <= 3200)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH12 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH13 : (0 <= item)) (PreH14 : (item < item_count)) (PreH15 : (0 <= attachment)) (PreH16 : (attachment <= item_count)) (PreH17 : (has_main = 1)) (PreH18 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH19 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH20 : (0 <= main_cost)) (PreH21 : (main_cost <= 1000)) (PreH22 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH23 : (0 <= main_value)) (PreH24 : (main_value <= 50000)) (PreH25 : (0 <= first_cost)) (PreH26 : (first_cost <= 3201)) (PreH27 : (0 <= second_cost)) (PreH28 : (second_cost <= 3201)) (PreH29 : (0 <= first_value)) (PreH30 : (first_value <= 50000)) (PreH31 : (0 <= second_value)) (PreH32 : (second_value <= 50000)) (PreH33 : (ShoppingAttachments data item attachment first_cost first_value second_cost second_value )) (PreH34 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH35 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  ((((@Znth Z) (0) ((Znth attachment data inhabitant)) (0)) ÷ 10 ) <= 3201)
.

Definition maximize_shopping_value_entail_wit_5_1_split_goal_3 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (attachment: Z) (has_main: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z)  `(Inhabited (@list Z)) (PreH1 : (first_cost = 3201)) (PreH2 : (((@Znth Z) (2) ((Znth attachment data inhabitant)) (0)) = (item + 1 ))) (PreH3 : (attachment < item_count)) (PreH4 : (1 <= budget)) (PreH5 : (budget <= 32000)) (PreH6 : (1 <= item_count)) (PreH7 : (item_count <= 60)) (PreH8 : (capacity = (budget ÷ 10 ))) (PreH9 : (0 <= capacity)) (PreH10 : (capacity <= 3200)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH12 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH13 : (0 <= item)) (PreH14 : (item < item_count)) (PreH15 : (0 <= attachment)) (PreH16 : (attachment <= item_count)) (PreH17 : (has_main = 1)) (PreH18 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH19 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH20 : (0 <= main_cost)) (PreH21 : (main_cost <= 1000)) (PreH22 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH23 : (0 <= main_value)) (PreH24 : (main_value <= 50000)) (PreH25 : (0 <= first_cost)) (PreH26 : (first_cost <= 3201)) (PreH27 : (0 <= second_cost)) (PreH28 : (second_cost <= 3201)) (PreH29 : (0 <= first_value)) (PreH30 : (first_value <= 50000)) (PreH31 : (0 <= second_value)) (PreH32 : (second_value <= 50000)) (PreH33 : (ShoppingAttachments data item attachment first_cost first_value second_cost second_value )) (PreH34 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH35 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (0 <= (((@Znth Z) (0) ((Znth attachment data inhabitant)) (0)) ÷ 10 ))
.

Definition maximize_shopping_value_entail_wit_5_2 :=
(
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (attachment: Z) (has_main: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z)  `(Inhabited (@list Z)) (PreH1 : (first_cost <> 3201)) (PreH2 : (((@Znth Z) (2) ((Znth attachment data inhabitant)) (0)) = (item + 1 ))) (PreH3 : (attachment < item_count)) (PreH4 : (1 <= budget)) (PreH5 : (budget <= 32000)) (PreH6 : (1 <= item_count)) (PreH7 : (item_count <= 60)) (PreH8 : (capacity = (budget ÷ 10 ))) (PreH9 : (0 <= capacity)) (PreH10 : (capacity <= 3200)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH12 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH13 : (0 <= item)) (PreH14 : (item < item_count)) (PreH15 : (0 <= attachment)) (PreH16 : (attachment <= item_count)) (PreH17 : (has_main = 1)) (PreH18 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH19 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH20 : (0 <= main_cost)) (PreH21 : (main_cost <= 1000)) (PreH22 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH23 : (0 <= main_value)) (PreH24 : (main_value <= 50000)) (PreH25 : (0 <= first_cost)) (PreH26 : (first_cost <= 3201)) (PreH27 : (0 <= second_cost)) (PreH28 : (second_cost <= 3201)) (PreH29 : (0 <= first_value)) (PreH30 : (first_value <= 50000)) (PreH31 : (0 <= second_value)) (PreH32 : (second_value <= 50000)) (PreH33 : (ShoppingAttachments data item attachment first_cost first_value second_cost second_value )) (PreH34 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH35 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  EX (table_2: (@list (@list Z))) ,
  “ (1 <= budget) ”
  &&  “ (budget <= 32000) ”
  &&  “ (1 <= item_count) ”
  &&  “ (item_count <= 60) ”
  &&  “ (capacity = (budget ÷ 10 )) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 3200) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0)))) ”
  &&  “ forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0)) ”
  &&  “ (0 <= item) ”
  &&  “ (item < item_count) ”
  &&  “ (0 <= (attachment + 1 )) ”
  &&  “ ((attachment + 1 ) <= item_count) ”
  &&  “ (has_main = 1) ”
  &&  “ ((Znth 2 (Znth item data inhabitant) 0) = 0) ”
  &&  “ (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 )) ”
  &&  “ (0 <= main_cost) ”
  &&  “ (main_cost <= 1000) ”
  &&  “ (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) )) ”
  &&  “ (0 <= main_value) ”
  &&  “ (main_value <= 50000) ”
  &&  “ (0 <= first_cost) ”
  &&  “ (first_cost <= 3201) ”
  &&  “ (0 <= (((@Znth Z) (0) ((Znth attachment data inhabitant)) (0)) ÷ 10 )) ”
  &&  “ ((((@Znth Z) (0) ((Znth attachment data inhabitant)) (0)) ÷ 10 ) <= 3201) ”
  &&  “ (0 <= first_value) ”
  &&  “ (first_value <= 50000) ”
  &&  “ (0 <= (((@Znth Z) (0) ((Znth attachment data inhabitant)) (0)) * ((@Znth Z) (1) ((Znth attachment data inhabitant)) (0)) )) ”
  &&  “ ((((@Znth Z) (0) ((Znth attachment data inhabitant)) (0)) * ((@Znth Z) (1) ((Znth attachment data inhabitant)) (0)) ) <= 50000) ”
  &&  “ (ShoppingAttachments data item (attachment + 1 ) first_cost first_value (((@Znth Z) (0) ((Znth attachment data inhabitant)) (0)) ÷ 10 ) (((@Znth Z) (0) ((Znth attachment data inhabitant)) (0)) * ((@Znth Z) (1) ((Znth attachment data inhabitant)) (0)) ) ) ”
  &&  “ (ShoppingTable data table_2 item_count capacity item (capacity + 1 ) ) ”
  &&  “ forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table_2 inhabitant) 0)) /\ ((Znth m (Znth r table_2 inhabitant) 0) <= (150000 * r )))) ”
  &&  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table_2 )
) \/
(
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (attachment: Z) (has_main: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z)  `(Inhabited (@list Z)) (PreH1 : (first_cost <> 3201)) (PreH2 : (((@Znth Z) (2) ((Znth attachment data inhabitant)) (0)) = (item + 1 ))) (PreH3 : (attachment < item_count)) (PreH4 : (1 <= budget)) (PreH5 : (budget <= 32000)) (PreH6 : (1 <= item_count)) (PreH7 : (item_count <= 60)) (PreH8 : (capacity = (budget ÷ 10 ))) (PreH9 : (0 <= capacity)) (PreH10 : (capacity <= 3200)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH12 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH13 : (0 <= item)) (PreH14 : (item < item_count)) (PreH15 : (0 <= attachment)) (PreH16 : (attachment <= item_count)) (PreH17 : (has_main = 1)) (PreH18 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH19 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH20 : (0 <= main_cost)) (PreH21 : (main_cost <= 1000)) (PreH22 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH23 : (0 <= main_value)) (PreH24 : (main_value <= 50000)) (PreH25 : (0 <= first_cost)) (PreH26 : (first_cost <= 3201)) (PreH27 : (0 <= second_cost)) (PreH28 : (second_cost <= 3201)) (PreH29 : (0 <= first_value)) (PreH30 : (first_value <= 50000)) (PreH31 : (0 <= second_value)) (PreH32 : (second_value <= 50000)) (PreH33 : (ShoppingAttachments data item attachment first_cost first_value second_cost second_value )) (PreH34 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH35 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  TT && emp 
|--
  “ (ShoppingAttachments data item (attachment + 1 ) first_cost first_value (((@Znth Z) (0) ((Znth attachment data inhabitant)) (0)) ÷ 10 ) (((@Znth Z) (0) ((Znth attachment data inhabitant)) (0)) * ((@Znth Z) (1) ((Znth attachment data inhabitant)) (0)) ) ) ”
  &&  “ ((((@Znth Z) (0) ((Znth attachment data inhabitant)) (0)) ÷ 10 ) <= 3201) ”
  &&  “ (0 <= (((@Znth Z) (0) ((Znth attachment data inhabitant)) (0)) ÷ 10 )) ”
  &&  emp
).

Definition maximize_shopping_value_entail_wit_5_2_split_goal_1 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (attachment: Z) (has_main: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z)  `(Inhabited (@list Z)) (PreH1 : (first_cost <> 3201)) (PreH2 : (((@Znth Z) (2) ((Znth attachment data inhabitant)) (0)) = (item + 1 ))) (PreH3 : (attachment < item_count)) (PreH4 : (1 <= budget)) (PreH5 : (budget <= 32000)) (PreH6 : (1 <= item_count)) (PreH7 : (item_count <= 60)) (PreH8 : (capacity = (budget ÷ 10 ))) (PreH9 : (0 <= capacity)) (PreH10 : (capacity <= 3200)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH12 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH13 : (0 <= item)) (PreH14 : (item < item_count)) (PreH15 : (0 <= attachment)) (PreH16 : (attachment <= item_count)) (PreH17 : (has_main = 1)) (PreH18 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH19 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH20 : (0 <= main_cost)) (PreH21 : (main_cost <= 1000)) (PreH22 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH23 : (0 <= main_value)) (PreH24 : (main_value <= 50000)) (PreH25 : (0 <= first_cost)) (PreH26 : (first_cost <= 3201)) (PreH27 : (0 <= second_cost)) (PreH28 : (second_cost <= 3201)) (PreH29 : (0 <= first_value)) (PreH30 : (first_value <= 50000)) (PreH31 : (0 <= second_value)) (PreH32 : (second_value <= 50000)) (PreH33 : (ShoppingAttachments data item attachment first_cost first_value second_cost second_value )) (PreH34 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH35 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (ShoppingAttachments data item (attachment + 1 ) first_cost first_value (((@Znth Z) (0) ((Znth attachment data inhabitant)) (0)) ÷ 10 ) (((@Znth Z) (0) ((Znth attachment data inhabitant)) (0)) * ((@Znth Z) (1) ((Znth attachment data inhabitant)) (0)) ) )
.

Definition maximize_shopping_value_entail_wit_5_2_split_goal_2 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (attachment: Z) (has_main: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z)  `(Inhabited (@list Z)) (PreH1 : (first_cost <> 3201)) (PreH2 : (((@Znth Z) (2) ((Znth attachment data inhabitant)) (0)) = (item + 1 ))) (PreH3 : (attachment < item_count)) (PreH4 : (1 <= budget)) (PreH5 : (budget <= 32000)) (PreH6 : (1 <= item_count)) (PreH7 : (item_count <= 60)) (PreH8 : (capacity = (budget ÷ 10 ))) (PreH9 : (0 <= capacity)) (PreH10 : (capacity <= 3200)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH12 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH13 : (0 <= item)) (PreH14 : (item < item_count)) (PreH15 : (0 <= attachment)) (PreH16 : (attachment <= item_count)) (PreH17 : (has_main = 1)) (PreH18 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH19 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH20 : (0 <= main_cost)) (PreH21 : (main_cost <= 1000)) (PreH22 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH23 : (0 <= main_value)) (PreH24 : (main_value <= 50000)) (PreH25 : (0 <= first_cost)) (PreH26 : (first_cost <= 3201)) (PreH27 : (0 <= second_cost)) (PreH28 : (second_cost <= 3201)) (PreH29 : (0 <= first_value)) (PreH30 : (first_value <= 50000)) (PreH31 : (0 <= second_value)) (PreH32 : (second_value <= 50000)) (PreH33 : (ShoppingAttachments data item attachment first_cost first_value second_cost second_value )) (PreH34 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH35 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  ((((@Znth Z) (0) ((Znth attachment data inhabitant)) (0)) ÷ 10 ) <= 3201)
.

Definition maximize_shopping_value_entail_wit_5_2_split_goal_3 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (attachment: Z) (has_main: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z)  `(Inhabited (@list Z)) (PreH1 : (first_cost <> 3201)) (PreH2 : (((@Znth Z) (2) ((Znth attachment data inhabitant)) (0)) = (item + 1 ))) (PreH3 : (attachment < item_count)) (PreH4 : (1 <= budget)) (PreH5 : (budget <= 32000)) (PreH6 : (1 <= item_count)) (PreH7 : (item_count <= 60)) (PreH8 : (capacity = (budget ÷ 10 ))) (PreH9 : (0 <= capacity)) (PreH10 : (capacity <= 3200)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH12 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH13 : (0 <= item)) (PreH14 : (item < item_count)) (PreH15 : (0 <= attachment)) (PreH16 : (attachment <= item_count)) (PreH17 : (has_main = 1)) (PreH18 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH19 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH20 : (0 <= main_cost)) (PreH21 : (main_cost <= 1000)) (PreH22 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH23 : (0 <= main_value)) (PreH24 : (main_value <= 50000)) (PreH25 : (0 <= first_cost)) (PreH26 : (first_cost <= 3201)) (PreH27 : (0 <= second_cost)) (PreH28 : (second_cost <= 3201)) (PreH29 : (0 <= first_value)) (PreH30 : (first_value <= 50000)) (PreH31 : (0 <= second_value)) (PreH32 : (second_value <= 50000)) (PreH33 : (ShoppingAttachments data item attachment first_cost first_value second_cost second_value )) (PreH34 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH35 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (0 <= (((@Znth Z) (0) ((Znth attachment data inhabitant)) (0)) ÷ 10 ))
.

Definition maximize_shopping_value_entail_wit_5_3 :=
(
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (attachment: Z) (has_main: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (2) ((Znth attachment data inhabitant)) (0)) <> (item + 1 ))) (PreH2 : (attachment < item_count)) (PreH3 : (1 <= budget)) (PreH4 : (budget <= 32000)) (PreH5 : (1 <= item_count)) (PreH6 : (item_count <= 60)) (PreH7 : (capacity = (budget ÷ 10 ))) (PreH8 : (0 <= capacity)) (PreH9 : (capacity <= 3200)) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH11 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH12 : (0 <= item)) (PreH13 : (item < item_count)) (PreH14 : (0 <= attachment)) (PreH15 : (attachment <= item_count)) (PreH16 : (has_main = 1)) (PreH17 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH18 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH19 : (0 <= main_cost)) (PreH20 : (main_cost <= 1000)) (PreH21 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH22 : (0 <= main_value)) (PreH23 : (main_value <= 50000)) (PreH24 : (0 <= first_cost)) (PreH25 : (first_cost <= 3201)) (PreH26 : (0 <= second_cost)) (PreH27 : (second_cost <= 3201)) (PreH28 : (0 <= first_value)) (PreH29 : (first_value <= 50000)) (PreH30 : (0 <= second_value)) (PreH31 : (second_value <= 50000)) (PreH32 : (ShoppingAttachments data item attachment first_cost first_value second_cost second_value )) (PreH33 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH34 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  EX (table_2: (@list (@list Z))) ,
  “ (1 <= budget) ”
  &&  “ (budget <= 32000) ”
  &&  “ (1 <= item_count) ”
  &&  “ (item_count <= 60) ”
  &&  “ (capacity = (budget ÷ 10 )) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 3200) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0)))) ”
  &&  “ forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0)) ”
  &&  “ (0 <= item) ”
  &&  “ (item < item_count) ”
  &&  “ (0 <= (attachment + 1 )) ”
  &&  “ ((attachment + 1 ) <= item_count) ”
  &&  “ (has_main = 1) ”
  &&  “ ((Znth 2 (Znth item data inhabitant) 0) = 0) ”
  &&  “ (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 )) ”
  &&  “ (0 <= main_cost) ”
  &&  “ (main_cost <= 1000) ”
  &&  “ (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) )) ”
  &&  “ (0 <= main_value) ”
  &&  “ (main_value <= 50000) ”
  &&  “ (0 <= first_cost) ”
  &&  “ (first_cost <= 3201) ”
  &&  “ (0 <= second_cost) ”
  &&  “ (second_cost <= 3201) ”
  &&  “ (0 <= first_value) ”
  &&  “ (first_value <= 50000) ”
  &&  “ (0 <= second_value) ”
  &&  “ (second_value <= 50000) ”
  &&  “ (ShoppingAttachments data item (attachment + 1 ) first_cost first_value second_cost second_value ) ”
  &&  “ (ShoppingTable data table_2 item_count capacity item (capacity + 1 ) ) ”
  &&  “ forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table_2 inhabitant) 0)) /\ ((Znth m (Znth r table_2 inhabitant) 0) <= (150000 * r )))) ”
  &&  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table_2 )
) \/
(
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (attachment: Z) (has_main: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (2) ((Znth attachment data inhabitant)) (0)) <> (item + 1 ))) (PreH2 : (attachment < item_count)) (PreH3 : (1 <= budget)) (PreH4 : (budget <= 32000)) (PreH5 : (1 <= item_count)) (PreH6 : (item_count <= 60)) (PreH7 : (capacity = (budget ÷ 10 ))) (PreH8 : (0 <= capacity)) (PreH9 : (capacity <= 3200)) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH11 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH12 : (0 <= item)) (PreH13 : (item < item_count)) (PreH14 : (0 <= attachment)) (PreH15 : (attachment <= item_count)) (PreH16 : (has_main = 1)) (PreH17 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH18 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH19 : (0 <= main_cost)) (PreH20 : (main_cost <= 1000)) (PreH21 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH22 : (0 <= main_value)) (PreH23 : (main_value <= 50000)) (PreH24 : (0 <= first_cost)) (PreH25 : (first_cost <= 3201)) (PreH26 : (0 <= second_cost)) (PreH27 : (second_cost <= 3201)) (PreH28 : (0 <= first_value)) (PreH29 : (first_value <= 50000)) (PreH30 : (0 <= second_value)) (PreH31 : (second_value <= 50000)) (PreH32 : (ShoppingAttachments data item attachment first_cost first_value second_cost second_value )) (PreH33 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH34 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  TT && emp 
|--
  “ (ShoppingAttachments data item (attachment + 1 ) first_cost first_value second_cost second_value ) ”
  &&  emp
).

Definition maximize_shopping_value_entail_wit_5_3_split_goal_1 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (attachment: Z) (has_main: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (2) ((Znth attachment data inhabitant)) (0)) <> (item + 1 ))) (PreH2 : (attachment < item_count)) (PreH3 : (1 <= budget)) (PreH4 : (budget <= 32000)) (PreH5 : (1 <= item_count)) (PreH6 : (item_count <= 60)) (PreH7 : (capacity = (budget ÷ 10 ))) (PreH8 : (0 <= capacity)) (PreH9 : (capacity <= 3200)) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH11 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH12 : (0 <= item)) (PreH13 : (item < item_count)) (PreH14 : (0 <= attachment)) (PreH15 : (attachment <= item_count)) (PreH16 : (has_main = 1)) (PreH17 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH18 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH19 : (0 <= main_cost)) (PreH20 : (main_cost <= 1000)) (PreH21 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH22 : (0 <= main_value)) (PreH23 : (main_value <= 50000)) (PreH24 : (0 <= first_cost)) (PreH25 : (first_cost <= 3201)) (PreH26 : (0 <= second_cost)) (PreH27 : (second_cost <= 3201)) (PreH28 : (0 <= first_value)) (PreH29 : (first_value <= 50000)) (PreH30 : (0 <= second_value)) (PreH31 : (second_value <= 50000)) (PreH32 : (ShoppingAttachments data item attachment first_cost first_value second_cost second_value )) (PreH33 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH34 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (ShoppingAttachments data item (attachment + 1 ) first_cost first_value second_cost second_value )
.

Definition maximize_shopping_value_entail_wit_6_1 :=
(
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (attachment: Z) (has_main: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z)  `(Inhabited (@list Z)) (PreH1 : (attachment >= item_count)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item < item_count)) (PreH13 : (0 <= attachment)) (PreH14 : (attachment <= item_count)) (PreH15 : (has_main = 1)) (PreH16 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH17 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH18 : (0 <= main_cost)) (PreH19 : (main_cost <= 1000)) (PreH20 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH21 : (0 <= main_value)) (PreH22 : (main_value <= 50000)) (PreH23 : (0 <= first_cost)) (PreH24 : (first_cost <= 3201)) (PreH25 : (0 <= second_cost)) (PreH26 : (second_cost <= 3201)) (PreH27 : (0 <= first_value)) (PreH28 : (first_value <= 50000)) (PreH29 : (0 <= second_value)) (PreH30 : (second_value <= 50000)) (PreH31 : (ShoppingAttachments data item attachment first_cost first_value second_cost second_value )) (PreH32 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH33 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  EX (table_2: (@list (@list Z))) ,
  “ (1 <= budget) ”
  &&  “ (budget <= 32000) ”
  &&  “ (1 <= item_count) ”
  &&  “ (item_count <= 60) ”
  &&  “ (capacity = (budget ÷ 10 )) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 3200) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0)))) ”
  &&  “ forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0)) ”
  &&  “ (0 <= item) ”
  &&  “ (item < item_count) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (capacity + 1 )) ”
  &&  “ (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 )) ”
  &&  “ (0 <= main_cost) ”
  &&  “ (main_cost <= 1000) ”
  &&  “ (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) )) ”
  &&  “ (0 <= main_value) ”
  &&  “ (main_value <= 50000) ”
  &&  “ (0 <= first_cost) ”
  &&  “ (first_cost <= 3201) ”
  &&  “ (0 <= second_cost) ”
  &&  “ (second_cost <= 3201) ”
  &&  “ (0 <= first_value) ”
  &&  “ (first_value <= 50000) ”
  &&  “ (0 <= second_value) ”
  &&  “ (second_value <= 50000) ”
  &&  “ (has_main = 1) ”
  &&  “ ((Znth 2 (Znth item data inhabitant) 0) = 0) ”
  &&  “ (ShoppingAttachments data item item_count first_cost first_value second_cost second_value ) ”
  &&  “ (ShoppingTable data table_2 item_count capacity (item + 1 ) 0 ) ”
  &&  “ forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < 0))) -> ((0 <= (Znth m (Znth r table_2 inhabitant) 0)) /\ ((Znth m (Znth r table_2 inhabitant) 0) <= (150000 * r )))) ”
  &&  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table_2 )
) \/
(
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (attachment: Z) (has_main: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z)  `(Inhabited (@list Z)) (PreH1 : (attachment >= item_count)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item < item_count)) (PreH13 : (0 <= attachment)) (PreH14 : (attachment <= item_count)) (PreH15 : (has_main = 1)) (PreH16 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH17 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH18 : (0 <= main_cost)) (PreH19 : (main_cost <= 1000)) (PreH20 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH21 : (0 <= main_value)) (PreH22 : (main_value <= 50000)) (PreH23 : (0 <= first_cost)) (PreH24 : (first_cost <= 3201)) (PreH25 : (0 <= second_cost)) (PreH26 : (second_cost <= 3201)) (PreH27 : (0 <= first_value)) (PreH28 : (first_value <= 50000)) (PreH29 : (0 <= second_value)) (PreH30 : (second_value <= 50000)) (PreH31 : (ShoppingAttachments data item attachment first_cost first_value second_cost second_value )) (PreH32 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH33 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  TT && emp 
|--
  “ forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < 0))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r )))) ”
  &&  “ (ShoppingTable data table item_count (budget ÷ 10 ) (item + 1 ) 0 ) ”
  &&  “ (ShoppingAttachments data item item_count first_cost first_value second_cost second_value ) ”
  &&  emp
).

Definition maximize_shopping_value_entail_wit_6_1_split_goal_1 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (attachment: Z) (has_main: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z)  `(Inhabited (@list Z)) (PreH1 : (attachment >= item_count)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item < item_count)) (PreH13 : (0 <= attachment)) (PreH14 : (attachment <= item_count)) (PreH15 : (has_main = 1)) (PreH16 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH17 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH18 : (0 <= main_cost)) (PreH19 : (main_cost <= 1000)) (PreH20 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH21 : (0 <= main_value)) (PreH22 : (main_value <= 50000)) (PreH23 : (0 <= first_cost)) (PreH24 : (first_cost <= 3201)) (PreH25 : (0 <= second_cost)) (PreH26 : (second_cost <= 3201)) (PreH27 : (0 <= first_value)) (PreH28 : (first_value <= 50000)) (PreH29 : (0 <= second_value)) (PreH30 : (second_value <= 50000)) (PreH31 : (ShoppingAttachments data item attachment first_cost first_value second_cost second_value )) (PreH32 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH33 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < 0))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))
.

Definition maximize_shopping_value_entail_wit_6_1_split_goal_2 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (attachment: Z) (has_main: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z)  `(Inhabited (@list Z)) (PreH1 : (attachment >= item_count)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item < item_count)) (PreH13 : (0 <= attachment)) (PreH14 : (attachment <= item_count)) (PreH15 : (has_main = 1)) (PreH16 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH17 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH18 : (0 <= main_cost)) (PreH19 : (main_cost <= 1000)) (PreH20 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH21 : (0 <= main_value)) (PreH22 : (main_value <= 50000)) (PreH23 : (0 <= first_cost)) (PreH24 : (first_cost <= 3201)) (PreH25 : (0 <= second_cost)) (PreH26 : (second_cost <= 3201)) (PreH27 : (0 <= first_value)) (PreH28 : (first_value <= 50000)) (PreH29 : (0 <= second_value)) (PreH30 : (second_value <= 50000)) (PreH31 : (ShoppingAttachments data item attachment first_cost first_value second_cost second_value )) (PreH32 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH33 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (ShoppingTable data table item_count (budget ÷ 10 ) (item + 1 ) 0 )
.

Definition maximize_shopping_value_entail_wit_6_1_split_goal_3 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (attachment: Z) (has_main: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z)  `(Inhabited (@list Z)) (PreH1 : (attachment >= item_count)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item < item_count)) (PreH13 : (0 <= attachment)) (PreH14 : (attachment <= item_count)) (PreH15 : (has_main = 1)) (PreH16 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH17 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH18 : (0 <= main_cost)) (PreH19 : (main_cost <= 1000)) (PreH20 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH21 : (0 <= main_value)) (PreH22 : (main_value <= 50000)) (PreH23 : (0 <= first_cost)) (PreH24 : (first_cost <= 3201)) (PreH25 : (0 <= second_cost)) (PreH26 : (second_cost <= 3201)) (PreH27 : (0 <= first_value)) (PreH28 : (first_value <= 50000)) (PreH29 : (0 <= second_value)) (PreH30 : (second_value <= 50000)) (PreH31 : (ShoppingAttachments data item attachment first_cost first_value second_cost second_value )) (PreH32 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH33 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )
.

Definition maximize_shopping_value_entail_wit_6_2 :=
(
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (2) ((Znth item data inhabitant)) (0)) <> 0)) (PreH2 : (item < item_count)) (PreH3 : (1 <= budget)) (PreH4 : (budget <= 32000)) (PreH5 : (1 <= item_count)) (PreH6 : (item_count <= 60)) (PreH7 : (capacity = (budget ÷ 10 ))) (PreH8 : (0 <= capacity)) (PreH9 : (capacity <= 3200)) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH11 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH12 : (0 <= item)) (PreH13 : (item <= item_count)) (PreH14 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH15 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  EX (table_2: (@list (@list Z))) ,
  “ (1 <= budget) ”
  &&  “ (budget <= 32000) ”
  &&  “ (1 <= item_count) ”
  &&  “ (item_count <= 60) ”
  &&  “ (capacity = (budget ÷ 10 )) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 3200) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0)))) ”
  &&  “ forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0)) ”
  &&  “ (0 <= item) ”
  &&  “ (item < item_count) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (capacity + 1 )) ”
  &&  “ ((((@Znth Z) (0) ((Znth item data inhabitant)) (0)) ÷ 10 ) = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 )) ”
  &&  “ (0 <= (((@Znth Z) (0) ((Znth item data inhabitant)) (0)) ÷ 10 )) ”
  &&  “ ((((@Znth Z) (0) ((Znth item data inhabitant)) (0)) ÷ 10 ) <= 1000) ”
  &&  “ ((((@Znth Z) (0) ((Znth item data inhabitant)) (0)) * ((@Znth Z) (1) ((Znth item data inhabitant)) (0)) ) = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) )) ”
  &&  “ (0 <= (((@Znth Z) (0) ((Znth item data inhabitant)) (0)) * ((@Znth Z) (1) ((Znth item data inhabitant)) (0)) )) ”
  &&  “ ((((@Znth Z) (0) ((Znth item data inhabitant)) (0)) * ((@Znth Z) (1) ((Znth item data inhabitant)) (0)) ) <= 50000) ”
  &&  “ (0 <= 3201) ”
  &&  “ (3201 <= 3201) ”
  &&  “ (0 <= 3201) ”
  &&  “ (3201 <= 3201) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 50000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 50000) ”
  &&  “ (0 = 0) ”
  &&  “ ((Znth 2 (Znth item data inhabitant) 0) <> 0) ”
  &&  “ (ShoppingTable data table_2 item_count capacity (item + 1 ) 0 ) ”
  &&  “ forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < 0))) -> ((0 <= (Znth m (Znth r table_2 inhabitant) 0)) /\ ((Znth m (Znth r table_2 inhabitant) 0) <= (150000 * r )))) ”
  &&  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table_2 )
) \/
(
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (2) ((Znth item data inhabitant)) (0)) <> 0)) (PreH2 : (item < item_count)) (PreH3 : (1 <= budget)) (PreH4 : (budget <= 32000)) (PreH5 : (1 <= item_count)) (PreH6 : (item_count <= 60)) (PreH7 : (capacity = (budget ÷ 10 ))) (PreH8 : (0 <= capacity)) (PreH9 : (capacity <= 3200)) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH11 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH12 : (0 <= item)) (PreH13 : (item <= item_count)) (PreH14 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH15 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  TT && emp 
|--
  “ forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < 0))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r )))) ”
  &&  “ (ShoppingTable data table item_count (budget ÷ 10 ) (item + 1 ) 0 ) ”
  &&  “ ((((@Znth Z) (0) ((Znth item data inhabitant)) (0)) ÷ 10 ) <= 1000) ”
  &&  “ (0 <= (((@Znth Z) (0) ((Znth item data inhabitant)) (0)) ÷ 10 )) ”
  &&  emp
).

Definition maximize_shopping_value_entail_wit_6_2_split_goal_1 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (2) ((Znth item data inhabitant)) (0)) <> 0)) (PreH2 : (item < item_count)) (PreH3 : (1 <= budget)) (PreH4 : (budget <= 32000)) (PreH5 : (1 <= item_count)) (PreH6 : (item_count <= 60)) (PreH7 : (capacity = (budget ÷ 10 ))) (PreH8 : (0 <= capacity)) (PreH9 : (capacity <= 3200)) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH11 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH12 : (0 <= item)) (PreH13 : (item <= item_count)) (PreH14 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH15 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < 0))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))
.

Definition maximize_shopping_value_entail_wit_6_2_split_goal_2 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (2) ((Znth item data inhabitant)) (0)) <> 0)) (PreH2 : (item < item_count)) (PreH3 : (1 <= budget)) (PreH4 : (budget <= 32000)) (PreH5 : (1 <= item_count)) (PreH6 : (item_count <= 60)) (PreH7 : (capacity = (budget ÷ 10 ))) (PreH8 : (0 <= capacity)) (PreH9 : (capacity <= 3200)) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH11 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH12 : (0 <= item)) (PreH13 : (item <= item_count)) (PreH14 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH15 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (ShoppingTable data table item_count (budget ÷ 10 ) (item + 1 ) 0 )
.

Definition maximize_shopping_value_entail_wit_6_2_split_goal_3 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (2) ((Znth item data inhabitant)) (0)) <> 0)) (PreH2 : (item < item_count)) (PreH3 : (1 <= budget)) (PreH4 : (budget <= 32000)) (PreH5 : (1 <= item_count)) (PreH6 : (item_count <= 60)) (PreH7 : (capacity = (budget ÷ 10 ))) (PreH8 : (0 <= capacity)) (PreH9 : (capacity <= 3200)) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH11 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH12 : (0 <= item)) (PreH13 : (item <= item_count)) (PreH14 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH15 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  ((((@Znth Z) (0) ((Znth item data inhabitant)) (0)) ÷ 10 ) <= 1000)
.

Definition maximize_shopping_value_entail_wit_6_2_split_goal_4 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (2) ((Znth item data inhabitant)) (0)) <> 0)) (PreH2 : (item < item_count)) (PreH3 : (1 <= budget)) (PreH4 : (budget <= 32000)) (PreH5 : (1 <= item_count)) (PreH6 : (item_count <= 60)) (PreH7 : (capacity = (budget ÷ 10 ))) (PreH8 : (0 <= capacity)) (PreH9 : (capacity <= 3200)) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH11 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH12 : (0 <= item)) (PreH13 : (item <= item_count)) (PreH14 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH15 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (0 <= (((@Znth Z) (0) ((Znth item data inhabitant)) (0)) ÷ 10 ))
.

Definition maximize_shopping_value_entail_wit_7_1 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (money <= capacity)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item < item_count)) (PreH13 : (0 <= money)) (PreH14 : (money <= (capacity + 1 ))) (PreH15 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH16 : (0 <= main_cost)) (PreH17 : (main_cost <= 1000)) (PreH18 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH19 : (0 <= main_value)) (PreH20 : (main_value <= 50000)) (PreH21 : (0 <= first_cost)) (PreH22 : (first_cost <= 3201)) (PreH23 : (0 <= second_cost)) (PreH24 : (second_cost <= 3201)) (PreH25 : (0 <= first_value)) (PreH26 : (first_value <= 50000)) (PreH27 : (0 <= second_value)) (PreH28 : (second_value <= 50000)) (PreH29 : (has_main = 0)) (PreH30 : ((Znth 2 (Znth item data inhabitant) 0) <> 0)) (PreH31 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH32 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))) (PreH33 : (has_main = 0)),
  (IntArray2.full dp 61 3201 table )
  **  (IntArray2.full items 60 3 data )
|--
  “ (money <= capacity) ”
  &&  “ (1 <= budget) ”
  &&  “ (budget <= 32000) ”
  &&  “ (1 <= item_count) ”
  &&  “ (item_count <= 60) ”
  &&  “ (capacity = (budget ÷ 10 )) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 3200) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0)))) ”
  &&  “ forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0)) ”
  &&  “ (0 <= item) ”
  &&  “ (item < item_count) ”
  &&  “ (0 <= money) ”
  &&  “ (money <= (capacity + 1 )) ”
  &&  “ (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 )) ”
  &&  “ (0 <= main_cost) ”
  &&  “ (main_cost <= 1000) ”
  &&  “ (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) )) ”
  &&  “ (0 <= main_value) ”
  &&  “ (main_value <= 50000) ”
  &&  “ (0 <= first_cost) ”
  &&  “ (first_cost <= 3201) ”
  &&  “ (0 <= second_cost) ”
  &&  “ (second_cost <= 3201) ”
  &&  “ (0 <= first_value) ”
  &&  “ (first_value <= 50000) ”
  &&  “ (0 <= second_value) ”
  &&  “ (second_value <= 50000) ”
  &&  “ (has_main = 0) ”
  &&  “ ((Znth 2 (Znth item data inhabitant) 0) <> 0) ”
  &&  “ (ShoppingTable data table item_count capacity (item + 1 ) money ) ”
  &&  “ forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r )))) ”
  &&  “ (has_main = 0) ”
  &&  (IntArray2.full dp 61 3201 table )
  **  (IntArray2.full items 60 3 data )
.

Definition maximize_shopping_value_entail_wit_7_2 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (money <= capacity)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item < item_count)) (PreH13 : (0 <= money)) (PreH14 : (money <= (capacity + 1 ))) (PreH15 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH16 : (0 <= main_cost)) (PreH17 : (main_cost <= 1000)) (PreH18 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH19 : (0 <= main_value)) (PreH20 : (main_value <= 50000)) (PreH21 : (0 <= first_cost)) (PreH22 : (first_cost <= 3201)) (PreH23 : (0 <= second_cost)) (PreH24 : (second_cost <= 3201)) (PreH25 : (0 <= first_value)) (PreH26 : (first_value <= 50000)) (PreH27 : (0 <= second_value)) (PreH28 : (second_value <= 50000)) (PreH29 : (has_main = 1)) (PreH30 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH31 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH32 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH33 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))) (PreH34 : (has_main = 0)),
  (IntArray2.full dp 61 3201 table )
  **  ((( &( "best" ) )) # Int  |-> ((@Znth Z) (money) ((Znth item table inhabitant)) (0)))
  **  (IntArray2.full items 60 3 data )
|--
  EX (table_2: (@list (@list Z))) ,
  “ (money <= capacity) ”
  &&  “ (1 <= budget) ”
  &&  “ (budget <= 32000) ”
  &&  “ (1 <= item_count) ”
  &&  “ (item_count <= 60) ”
  &&  “ (capacity = (budget ÷ 10 )) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 3200) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0)))) ”
  &&  “ forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0)) ”
  &&  “ (0 <= item) ”
  &&  “ (item < item_count) ”
  &&  “ (0 <= money) ”
  &&  “ (money <= (capacity + 1 )) ”
  &&  “ (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 )) ”
  &&  “ (0 <= main_cost) ”
  &&  “ (main_cost <= 1000) ”
  &&  “ (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) )) ”
  &&  “ (0 <= main_value) ”
  &&  “ (main_value <= 50000) ”
  &&  “ (0 <= first_cost) ”
  &&  “ (first_cost <= 3201) ”
  &&  “ (0 <= second_cost) ”
  &&  “ (second_cost <= 3201) ”
  &&  “ (0 <= first_value) ”
  &&  “ (first_value <= 50000) ”
  &&  “ (0 <= second_value) ”
  &&  “ (second_value <= 50000) ”
  &&  “ (has_main = 0) ”
  &&  “ ((Znth 2 (Znth item data inhabitant) 0) <> 0) ”
  &&  “ (ShoppingTable data table_2 item_count capacity (item + 1 ) money ) ”
  &&  “ forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table_2 inhabitant) 0)) /\ ((Znth m (Znth r table_2 inhabitant) 0) <= (150000 * r )))) ”
  &&  “ (has_main = 0) ”
  &&  (IntArray2.full dp 61 3201 table_2 )
  **  ((( &( "best" ) )) # Int  |-> ((@Znth Z) (money) ((Znth item table_2 inhabitant)) (0)))
  **  (IntArray2.full items 60 3 data )
.

Definition maximize_shopping_value_entail_wit_8_1 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (money <= capacity)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item < item_count)) (PreH13 : (0 <= money)) (PreH14 : (money <= (capacity + 1 ))) (PreH15 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH16 : (0 <= main_cost)) (PreH17 : (main_cost <= 1000)) (PreH18 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH19 : (0 <= main_value)) (PreH20 : (main_value <= 50000)) (PreH21 : (0 <= first_cost)) (PreH22 : (first_cost <= 3201)) (PreH23 : (0 <= second_cost)) (PreH24 : (second_cost <= 3201)) (PreH25 : (0 <= first_value)) (PreH26 : (first_value <= 50000)) (PreH27 : (0 <= second_value)) (PreH28 : (second_value <= 50000)) (PreH29 : (has_main = 0)) (PreH30 : ((Znth 2 (Znth item data inhabitant) 0) <> 0)) (PreH31 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH32 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))) (PreH33 : (has_main <> 0)),
  (IntArray2.full dp 61 3201 table )
  **  ((( &( "best" ) )) # Int  |-> ((@Znth Z) (money) ((Znth item table inhabitant)) (0)))
  **  (IntArray2.full items 60 3 data )
|--
  EX (table_2: (@list (@list Z))) ,
  “ (money <= capacity) ”
  &&  “ (1 <= budget) ”
  &&  “ (budget <= 32000) ”
  &&  “ (1 <= item_count) ”
  &&  “ (item_count <= 60) ”
  &&  “ (capacity = (budget ÷ 10 )) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 3200) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0)))) ”
  &&  “ forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0)) ”
  &&  “ (0 <= item) ”
  &&  “ (item < item_count) ”
  &&  “ (0 <= money) ”
  &&  “ (money <= (capacity + 1 )) ”
  &&  “ (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 )) ”
  &&  “ (0 <= main_cost) ”
  &&  “ (main_cost <= 1000) ”
  &&  “ (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) )) ”
  &&  “ (0 <= main_value) ”
  &&  “ (main_value <= 50000) ”
  &&  “ (0 <= first_cost) ”
  &&  “ (first_cost <= 3201) ”
  &&  “ (0 <= second_cost) ”
  &&  “ (second_cost <= 3201) ”
  &&  “ (0 <= first_value) ”
  &&  “ (first_value <= 50000) ”
  &&  “ (0 <= second_value) ”
  &&  “ (second_value <= 50000) ”
  &&  “ (has_main = 1) ”
  &&  “ ((Znth 2 (Znth item data inhabitant) 0) = 0) ”
  &&  “ (ShoppingAttachments data item item_count first_cost first_value second_cost second_value ) ”
  &&  “ (ShoppingTable data table_2 item_count capacity (item + 1 ) money ) ”
  &&  “ forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table_2 inhabitant) 0)) /\ ((Znth m (Znth r table_2 inhabitant) 0) <= (150000 * r )))) ”
  &&  “ (has_main <> 0) ”
  &&  (IntArray2.full dp 61 3201 table_2 )
  **  ((( &( "best" ) )) # Int  |-> ((@Znth Z) (money) ((Znth item table_2 inhabitant)) (0)))
  **  (IntArray2.full items 60 3 data )
.

Definition maximize_shopping_value_entail_wit_8_2 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (money <= capacity)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item < item_count)) (PreH13 : (0 <= money)) (PreH14 : (money <= (capacity + 1 ))) (PreH15 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH16 : (0 <= main_cost)) (PreH17 : (main_cost <= 1000)) (PreH18 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH19 : (0 <= main_value)) (PreH20 : (main_value <= 50000)) (PreH21 : (0 <= first_cost)) (PreH22 : (first_cost <= 3201)) (PreH23 : (0 <= second_cost)) (PreH24 : (second_cost <= 3201)) (PreH25 : (0 <= first_value)) (PreH26 : (first_value <= 50000)) (PreH27 : (0 <= second_value)) (PreH28 : (second_value <= 50000)) (PreH29 : (has_main = 1)) (PreH30 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH31 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH32 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH33 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))) (PreH34 : (has_main <> 0)),
  (IntArray2.full dp 61 3201 table )
  **  (IntArray2.full items 60 3 data )
|--
  “ (money <= capacity) ”
  &&  “ (1 <= budget) ”
  &&  “ (budget <= 32000) ”
  &&  “ (1 <= item_count) ”
  &&  “ (item_count <= 60) ”
  &&  “ (capacity = (budget ÷ 10 )) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 3200) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0)))) ”
  &&  “ forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0)) ”
  &&  “ (0 <= item) ”
  &&  “ (item < item_count) ”
  &&  “ (0 <= money) ”
  &&  “ (money <= (capacity + 1 )) ”
  &&  “ (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 )) ”
  &&  “ (0 <= main_cost) ”
  &&  “ (main_cost <= 1000) ”
  &&  “ (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) )) ”
  &&  “ (0 <= main_value) ”
  &&  “ (main_value <= 50000) ”
  &&  “ (0 <= first_cost) ”
  &&  “ (first_cost <= 3201) ”
  &&  “ (0 <= second_cost) ”
  &&  “ (second_cost <= 3201) ”
  &&  “ (0 <= first_value) ”
  &&  “ (first_value <= 50000) ”
  &&  “ (0 <= second_value) ”
  &&  “ (second_value <= 50000) ”
  &&  “ (has_main = 1) ”
  &&  “ ((Znth 2 (Znth item data inhabitant) 0) = 0) ”
  &&  “ (ShoppingAttachments data item item_count first_cost first_value second_cost second_value ) ”
  &&  “ (ShoppingTable data table item_count capacity (item + 1 ) money ) ”
  &&  “ forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r )))) ”
  &&  “ (has_main <> 0) ”
  &&  (IntArray2.full dp 61 3201 table )
  **  (IntArray2.full items 60 3 data )
.

Definition maximize_shopping_value_entail_wit_9 :=
(
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (money <= capacity)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item < item_count)) (PreH13 : (0 <= money)) (PreH14 : (money <= (capacity + 1 ))) (PreH15 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH16 : (0 <= main_cost)) (PreH17 : (main_cost <= 1000)) (PreH18 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH19 : (0 <= main_value)) (PreH20 : (main_value <= 50000)) (PreH21 : (0 <= first_cost)) (PreH22 : (first_cost <= 3201)) (PreH23 : (0 <= second_cost)) (PreH24 : (second_cost <= 3201)) (PreH25 : (0 <= first_value)) (PreH26 : (first_value <= 50000)) (PreH27 : (0 <= second_value)) (PreH28 : (second_value <= 50000)) (PreH29 : (has_main = 1)) (PreH30 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH31 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH32 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH33 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))) (PreH34 : (has_main <> 0)),
  (IntArray2.full dp 61 3201 table )
  **  (IntArray2.full items 60 3 data )
|--
  EX (table_2: (@list (@list Z))) ,
  “ (1 <= budget) ”
  &&  “ (budget <= 32000) ”
  &&  “ (1 <= item_count) ”
  &&  “ (item_count <= 60) ”
  &&  “ (capacity = (budget ÷ 10 )) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 3200) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0)))) ”
  &&  “ forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0)) ”
  &&  “ (0 <= item) ”
  &&  “ (item < item_count) ”
  &&  “ (0 <= money) ”
  &&  “ (money <= capacity) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 4) ”
  &&  “ (0 <= ((@Znth Z) (money) ((Znth item table inhabitant)) (0))) ”
  &&  “ (((@Znth Z) (money) ((Znth item table inhabitant)) (0)) <= (150000 * (item + 1 ) )) ”
  &&  “ (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 )) ”
  &&  “ (0 <= main_cost) ”
  &&  “ (main_cost <= 1000) ”
  &&  “ (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) )) ”
  &&  “ (0 <= main_value) ”
  &&  “ (main_value <= 50000) ”
  &&  “ (0 <= first_cost) ”
  &&  “ (first_cost <= 3201) ”
  &&  “ (0 <= second_cost) ”
  &&  “ (second_cost <= 3201) ”
  &&  “ (0 <= first_value) ”
  &&  “ (first_value <= 50000) ”
  &&  “ (0 <= second_value) ”
  &&  “ (second_value <= 50000) ”
  &&  “ (has_main = 1) ”
  &&  “ ((Znth 2 (Znth item data inhabitant) 0) = 0) ”
  &&  “ (ShoppingAttachments data item item_count first_cost first_value second_cost second_value ) ”
  &&  “ (ShoppingGroupMaximum (Znth item table_2 inhabitant) money 0 main_cost main_value first_cost first_value second_cost second_value ((@Znth Z) (money) ((Znth item table inhabitant)) (0)) ) ”
  &&  “ (ShoppingTable data table_2 item_count capacity (item + 1 ) money ) ”
  &&  “ forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table_2 inhabitant) 0)) /\ ((Znth m (Znth r table_2 inhabitant) 0) <= (150000 * r )))) ”
  &&  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table_2 )
) \/
(
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (money <= capacity)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item < item_count)) (PreH13 : (0 <= money)) (PreH14 : (money <= (capacity + 1 ))) (PreH15 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH16 : (0 <= main_cost)) (PreH17 : (main_cost <= 1000)) (PreH18 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH19 : (0 <= main_value)) (PreH20 : (main_value <= 50000)) (PreH21 : (0 <= first_cost)) (PreH22 : (first_cost <= 3201)) (PreH23 : (0 <= second_cost)) (PreH24 : (second_cost <= 3201)) (PreH25 : (0 <= first_value)) (PreH26 : (first_value <= 50000)) (PreH27 : (0 <= second_value)) (PreH28 : (second_value <= 50000)) (PreH29 : (has_main = 1)) (PreH30 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH31 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH32 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH33 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))) (PreH34 : (has_main <> 0)),
  TT && emp 
|--
  “ (ShoppingGroupMaximum (Znth item table inhabitant) money 0 main_cost main_value first_cost first_value second_cost second_value ((@Znth Z) (money) ((Znth item table inhabitant)) (0)) ) ”
  &&  “ (((@Znth Z) (money) ((Znth item table inhabitant)) (0)) <= (150000 * (item + 1 ) )) ”
  &&  “ (0 <= ((@Znth Z) (money) ((Znth item table inhabitant)) (0))) ”
  &&  emp
).

Definition maximize_shopping_value_entail_wit_9_split_goal_1 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (money <= capacity)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item < item_count)) (PreH13 : (0 <= money)) (PreH14 : (money <= (capacity + 1 ))) (PreH15 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH16 : (0 <= main_cost)) (PreH17 : (main_cost <= 1000)) (PreH18 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH19 : (0 <= main_value)) (PreH20 : (main_value <= 50000)) (PreH21 : (0 <= first_cost)) (PreH22 : (first_cost <= 3201)) (PreH23 : (0 <= second_cost)) (PreH24 : (second_cost <= 3201)) (PreH25 : (0 <= first_value)) (PreH26 : (first_value <= 50000)) (PreH27 : (0 <= second_value)) (PreH28 : (second_value <= 50000)) (PreH29 : (has_main = 1)) (PreH30 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH31 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH32 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH33 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))) (PreH34 : (has_main <> 0)),
  (ShoppingGroupMaximum (Znth item table inhabitant) money 0 main_cost main_value first_cost first_value second_cost second_value ((@Znth Z) (money) ((Znth item table inhabitant)) (0)) )
.

Definition maximize_shopping_value_entail_wit_9_split_goal_2 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (money <= capacity)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item < item_count)) (PreH13 : (0 <= money)) (PreH14 : (money <= (capacity + 1 ))) (PreH15 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH16 : (0 <= main_cost)) (PreH17 : (main_cost <= 1000)) (PreH18 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH19 : (0 <= main_value)) (PreH20 : (main_value <= 50000)) (PreH21 : (0 <= first_cost)) (PreH22 : (first_cost <= 3201)) (PreH23 : (0 <= second_cost)) (PreH24 : (second_cost <= 3201)) (PreH25 : (0 <= first_value)) (PreH26 : (first_value <= 50000)) (PreH27 : (0 <= second_value)) (PreH28 : (second_value <= 50000)) (PreH29 : (has_main = 1)) (PreH30 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH31 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH32 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH33 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))) (PreH34 : (has_main <> 0)),
  (((@Znth Z) (money) ((Znth item table inhabitant)) (0)) <= (150000 * (item + 1 ) ))
.

Definition maximize_shopping_value_entail_wit_9_split_goal_3 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (money <= capacity)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item < item_count)) (PreH13 : (0 <= money)) (PreH14 : (money <= (capacity + 1 ))) (PreH15 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH16 : (0 <= main_cost)) (PreH17 : (main_cost <= 1000)) (PreH18 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH19 : (0 <= main_value)) (PreH20 : (main_value <= 50000)) (PreH21 : (0 <= first_cost)) (PreH22 : (first_cost <= 3201)) (PreH23 : (0 <= second_cost)) (PreH24 : (second_cost <= 3201)) (PreH25 : (0 <= first_value)) (PreH26 : (first_value <= 50000)) (PreH27 : (0 <= second_value)) (PreH28 : (second_value <= 50000)) (PreH29 : (has_main = 1)) (PreH30 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH31 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH32 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH33 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))) (PreH34 : (has_main <> 0)),
  (0 <= ((@Znth Z) (money) ((Znth item table inhabitant)) (0)))
.

Definition maximize_shopping_value_entail_wit_10_1 :=
(
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (((main_value + second_value ) + ((@Znth Z) ((money - (main_cost + second_cost ) )) ((Znth item table inhabitant)) (0)) ) > best)) (PreH2 : ((main_cost + second_cost ) <= money)) (PreH3 : (option_2 = 2)) (PreH4 : (option_2 <> 3)) (PreH5 : (option_2 <> 1)) (PreH6 : (option_2 < 4)) (PreH7 : (1 <= budget)) (PreH8 : (budget <= 32000)) (PreH9 : (1 <= item_count)) (PreH10 : (item_count <= 60)) (PreH11 : (capacity = (budget ÷ 10 ))) (PreH12 : (0 <= capacity)) (PreH13 : (capacity <= 3200)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH15 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH16 : (0 <= item)) (PreH17 : (item < item_count)) (PreH18 : (0 <= money)) (PreH19 : (money <= capacity)) (PreH20 : (0 <= option_2)) (PreH21 : (option_2 <= 4)) (PreH22 : (0 <= best)) (PreH23 : (best <= (150000 * (item + 1 ) ))) (PreH24 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH25 : (0 <= main_cost)) (PreH26 : (main_cost <= 1000)) (PreH27 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH28 : (0 <= main_value)) (PreH29 : (main_value <= 50000)) (PreH30 : (0 <= first_cost)) (PreH31 : (first_cost <= 3201)) (PreH32 : (0 <= second_cost)) (PreH33 : (second_cost <= 3201)) (PreH34 : (0 <= first_value)) (PreH35 : (first_value <= 50000)) (PreH36 : (0 <= second_value)) (PreH37 : (second_value <= 50000)) (PreH38 : (has_main = 1)) (PreH39 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH40 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH41 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH42 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH43 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full dp 61 3201 table )
  **  (IntArray2.full items 60 3 data )
|--
  EX (table_2: (@list (@list Z))) ,
  “ (1 <= budget) ”
  &&  “ (budget <= 32000) ”
  &&  “ (1 <= item_count) ”
  &&  “ (item_count <= 60) ”
  &&  “ (capacity = (budget ÷ 10 )) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 3200) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0)))) ”
  &&  “ forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0)) ”
  &&  “ (0 <= item) ”
  &&  “ (item < item_count) ”
  &&  “ (0 <= money) ”
  &&  “ (money <= capacity) ”
  &&  “ (0 <= (option_2 + 1 )) ”
  &&  “ ((option_2 + 1 ) <= 4) ”
  &&  “ (0 <= ((main_value + second_value ) + ((@Znth Z) ((money - (main_cost + second_cost ) )) ((Znth item table inhabitant)) (0)) )) ”
  &&  “ (((main_value + second_value ) + ((@Znth Z) ((money - (main_cost + second_cost ) )) ((Znth item table inhabitant)) (0)) ) <= (150000 * (item + 1 ) )) ”
  &&  “ (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 )) ”
  &&  “ (0 <= main_cost) ”
  &&  “ (main_cost <= 1000) ”
  &&  “ (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) )) ”
  &&  “ (0 <= main_value) ”
  &&  “ (main_value <= 50000) ”
  &&  “ (0 <= first_cost) ”
  &&  “ (first_cost <= 3201) ”
  &&  “ (0 <= second_cost) ”
  &&  “ (second_cost <= 3201) ”
  &&  “ (0 <= first_value) ”
  &&  “ (first_value <= 50000) ”
  &&  “ (0 <= second_value) ”
  &&  “ (second_value <= 50000) ”
  &&  “ (has_main = 1) ”
  &&  “ ((Znth 2 (Znth item data inhabitant) 0) = 0) ”
  &&  “ (ShoppingAttachments data item item_count first_cost first_value second_cost second_value ) ”
  &&  “ (ShoppingGroupMaximum (Znth item table_2 inhabitant) money (option_2 + 1 ) main_cost main_value first_cost first_value second_cost second_value ((main_value + second_value ) + ((@Znth Z) ((money - (main_cost + second_cost ) )) ((Znth item table inhabitant)) (0)) ) ) ”
  &&  “ (ShoppingTable data table_2 item_count capacity (item + 1 ) money ) ”
  &&  “ forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table_2 inhabitant) 0)) /\ ((Znth m (Znth r table_2 inhabitant) 0) <= (150000 * r )))) ”
  &&  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table_2 )
) \/
(
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (((main_value + second_value ) + ((@Znth Z) ((money - (main_cost + second_cost ) )) ((Znth item table inhabitant)) (0)) ) > best)) (PreH2 : ((main_cost + second_cost ) <= money)) (PreH3 : (option_2 = 2)) (PreH4 : (option_2 <> 3)) (PreH5 : (option_2 <> 1)) (PreH6 : (option_2 < 4)) (PreH7 : (1 <= budget)) (PreH8 : (budget <= 32000)) (PreH9 : (1 <= item_count)) (PreH10 : (item_count <= 60)) (PreH11 : (capacity = (budget ÷ 10 ))) (PreH12 : (0 <= capacity)) (PreH13 : (capacity <= 3200)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH15 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH16 : (0 <= item)) (PreH17 : (item < item_count)) (PreH18 : (0 <= money)) (PreH19 : (money <= capacity)) (PreH20 : (0 <= option_2)) (PreH21 : (option_2 <= 4)) (PreH22 : (0 <= best)) (PreH23 : (best <= (150000 * (item + 1 ) ))) (PreH24 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH25 : (0 <= main_cost)) (PreH26 : (main_cost <= 1000)) (PreH27 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH28 : (0 <= main_value)) (PreH29 : (main_value <= 50000)) (PreH30 : (0 <= first_cost)) (PreH31 : (first_cost <= 3201)) (PreH32 : (0 <= second_cost)) (PreH33 : (second_cost <= 3201)) (PreH34 : (0 <= first_value)) (PreH35 : (first_value <= 50000)) (PreH36 : (0 <= second_value)) (PreH37 : (second_value <= 50000)) (PreH38 : (has_main = 1)) (PreH39 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH40 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH41 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH42 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH43 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  TT && emp 
|--
  “ (ShoppingGroupMaximum (Znth item table inhabitant) money (2 + 1 ) main_cost main_value first_cost first_value second_cost second_value ((main_value + second_value ) + ((@Znth Z) ((money - (main_cost + second_cost ) )) ((Znth item table inhabitant)) (0)) ) ) ”
  &&  “ (((main_value + second_value ) + ((@Znth Z) ((money - (main_cost + second_cost ) )) ((Znth item table inhabitant)) (0)) ) <= (150000 * (item + 1 ) )) ”
  &&  emp
).

Definition maximize_shopping_value_entail_wit_10_1_split_goal_1 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (((main_value + second_value ) + ((@Znth Z) ((money - (main_cost + second_cost ) )) ((Znth item table inhabitant)) (0)) ) > best)) (PreH2 : ((main_cost + second_cost ) <= money)) (PreH3 : (option_2 = 2)) (PreH4 : (option_2 <> 3)) (PreH5 : (option_2 <> 1)) (PreH6 : (option_2 < 4)) (PreH7 : (1 <= budget)) (PreH8 : (budget <= 32000)) (PreH9 : (1 <= item_count)) (PreH10 : (item_count <= 60)) (PreH11 : (capacity = (budget ÷ 10 ))) (PreH12 : (0 <= capacity)) (PreH13 : (capacity <= 3200)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH15 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH16 : (0 <= item)) (PreH17 : (item < item_count)) (PreH18 : (0 <= money)) (PreH19 : (money <= capacity)) (PreH20 : (0 <= option_2)) (PreH21 : (option_2 <= 4)) (PreH22 : (0 <= best)) (PreH23 : (best <= (150000 * (item + 1 ) ))) (PreH24 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH25 : (0 <= main_cost)) (PreH26 : (main_cost <= 1000)) (PreH27 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH28 : (0 <= main_value)) (PreH29 : (main_value <= 50000)) (PreH30 : (0 <= first_cost)) (PreH31 : (first_cost <= 3201)) (PreH32 : (0 <= second_cost)) (PreH33 : (second_cost <= 3201)) (PreH34 : (0 <= first_value)) (PreH35 : (first_value <= 50000)) (PreH36 : (0 <= second_value)) (PreH37 : (second_value <= 50000)) (PreH38 : (has_main = 1)) (PreH39 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH40 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH41 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH42 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH43 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (ShoppingGroupMaximum (Znth item table inhabitant) money (2 + 1 ) main_cost main_value first_cost first_value second_cost second_value ((main_value + second_value ) + ((@Znth Z) ((money - (main_cost + second_cost ) )) ((Znth item table inhabitant)) (0)) ) )
.

Definition maximize_shopping_value_entail_wit_10_1_split_goal_2 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (((main_value + second_value ) + ((@Znth Z) ((money - (main_cost + second_cost ) )) ((Znth item table inhabitant)) (0)) ) > best)) (PreH2 : ((main_cost + second_cost ) <= money)) (PreH3 : (option_2 = 2)) (PreH4 : (option_2 <> 3)) (PreH5 : (option_2 <> 1)) (PreH6 : (option_2 < 4)) (PreH7 : (1 <= budget)) (PreH8 : (budget <= 32000)) (PreH9 : (1 <= item_count)) (PreH10 : (item_count <= 60)) (PreH11 : (capacity = (budget ÷ 10 ))) (PreH12 : (0 <= capacity)) (PreH13 : (capacity <= 3200)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH15 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH16 : (0 <= item)) (PreH17 : (item < item_count)) (PreH18 : (0 <= money)) (PreH19 : (money <= capacity)) (PreH20 : (0 <= option_2)) (PreH21 : (option_2 <= 4)) (PreH22 : (0 <= best)) (PreH23 : (best <= (150000 * (item + 1 ) ))) (PreH24 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH25 : (0 <= main_cost)) (PreH26 : (main_cost <= 1000)) (PreH27 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH28 : (0 <= main_value)) (PreH29 : (main_value <= 50000)) (PreH30 : (0 <= first_cost)) (PreH31 : (first_cost <= 3201)) (PreH32 : (0 <= second_cost)) (PreH33 : (second_cost <= 3201)) (PreH34 : (0 <= first_value)) (PreH35 : (first_value <= 50000)) (PreH36 : (0 <= second_value)) (PreH37 : (second_value <= 50000)) (PreH38 : (has_main = 1)) (PreH39 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH40 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH41 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH42 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH43 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (((main_value + second_value ) + ((@Znth Z) ((money - (main_cost + second_cost ) )) ((Znth item table inhabitant)) (0)) ) <= (150000 * (item + 1 ) ))
.

Definition maximize_shopping_value_entail_wit_10_2 :=
(
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : ((((main_value + first_value ) + second_value ) + ((@Znth Z) ((money - ((main_cost + first_cost ) + second_cost ) )) ((Znth item table inhabitant)) (0)) ) > best)) (PreH2 : (((main_cost + first_cost ) + second_cost ) <= money)) (PreH3 : (option_2 = 3)) (PreH4 : (option_2 <> 2)) (PreH5 : (option_2 = 3)) (PreH6 : (option_2 <> 1)) (PreH7 : (option_2 < 4)) (PreH8 : (1 <= budget)) (PreH9 : (budget <= 32000)) (PreH10 : (1 <= item_count)) (PreH11 : (item_count <= 60)) (PreH12 : (capacity = (budget ÷ 10 ))) (PreH13 : (0 <= capacity)) (PreH14 : (capacity <= 3200)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH16 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH17 : (0 <= item)) (PreH18 : (item < item_count)) (PreH19 : (0 <= money)) (PreH20 : (money <= capacity)) (PreH21 : (0 <= option_2)) (PreH22 : (option_2 <= 4)) (PreH23 : (0 <= best)) (PreH24 : (best <= (150000 * (item + 1 ) ))) (PreH25 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH26 : (0 <= main_cost)) (PreH27 : (main_cost <= 1000)) (PreH28 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH29 : (0 <= main_value)) (PreH30 : (main_value <= 50000)) (PreH31 : (0 <= first_cost)) (PreH32 : (first_cost <= 3201)) (PreH33 : (0 <= second_cost)) (PreH34 : (second_cost <= 3201)) (PreH35 : (0 <= first_value)) (PreH36 : (first_value <= 50000)) (PreH37 : (0 <= second_value)) (PreH38 : (second_value <= 50000)) (PreH39 : (has_main = 1)) (PreH40 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH41 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH42 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH43 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH44 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full dp 61 3201 table )
  **  (IntArray2.full items 60 3 data )
|--
  EX (table_2: (@list (@list Z))) ,
  “ (1 <= budget) ”
  &&  “ (budget <= 32000) ”
  &&  “ (1 <= item_count) ”
  &&  “ (item_count <= 60) ”
  &&  “ (capacity = (budget ÷ 10 )) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 3200) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0)))) ”
  &&  “ forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0)) ”
  &&  “ (0 <= item) ”
  &&  “ (item < item_count) ”
  &&  “ (0 <= money) ”
  &&  “ (money <= capacity) ”
  &&  “ (0 <= (option_2 + 1 )) ”
  &&  “ ((option_2 + 1 ) <= 4) ”
  &&  “ (0 <= (((main_value + first_value ) + second_value ) + ((@Znth Z) ((money - ((main_cost + first_cost ) + second_cost ) )) ((Znth item table inhabitant)) (0)) )) ”
  &&  “ ((((main_value + first_value ) + second_value ) + ((@Znth Z) ((money - ((main_cost + first_cost ) + second_cost ) )) ((Znth item table inhabitant)) (0)) ) <= (150000 * (item + 1 ) )) ”
  &&  “ (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 )) ”
  &&  “ (0 <= main_cost) ”
  &&  “ (main_cost <= 1000) ”
  &&  “ (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) )) ”
  &&  “ (0 <= main_value) ”
  &&  “ (main_value <= 50000) ”
  &&  “ (0 <= first_cost) ”
  &&  “ (first_cost <= 3201) ”
  &&  “ (0 <= second_cost) ”
  &&  “ (second_cost <= 3201) ”
  &&  “ (0 <= first_value) ”
  &&  “ (first_value <= 50000) ”
  &&  “ (0 <= second_value) ”
  &&  “ (second_value <= 50000) ”
  &&  “ (has_main = 1) ”
  &&  “ ((Znth 2 (Znth item data inhabitant) 0) = 0) ”
  &&  “ (ShoppingAttachments data item item_count first_cost first_value second_cost second_value ) ”
  &&  “ (ShoppingGroupMaximum (Znth item table_2 inhabitant) money (option_2 + 1 ) main_cost main_value first_cost first_value second_cost second_value (((main_value + first_value ) + second_value ) + ((@Znth Z) ((money - ((main_cost + first_cost ) + second_cost ) )) ((Znth item table inhabitant)) (0)) ) ) ”
  &&  “ (ShoppingTable data table_2 item_count capacity (item + 1 ) money ) ”
  &&  “ forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table_2 inhabitant) 0)) /\ ((Znth m (Znth r table_2 inhabitant) 0) <= (150000 * r )))) ”
  &&  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table_2 )
) \/
(
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : ((((main_value + first_value ) + second_value ) + ((@Znth Z) ((money - ((main_cost + first_cost ) + second_cost ) )) ((Znth item table inhabitant)) (0)) ) > best)) (PreH2 : (((main_cost + first_cost ) + second_cost ) <= money)) (PreH3 : (option_2 = 3)) (PreH4 : (option_2 <> 2)) (PreH5 : (option_2 = 3)) (PreH6 : (option_2 <> 1)) (PreH7 : (option_2 < 4)) (PreH8 : (1 <= budget)) (PreH9 : (budget <= 32000)) (PreH10 : (1 <= item_count)) (PreH11 : (item_count <= 60)) (PreH12 : (capacity = (budget ÷ 10 ))) (PreH13 : (0 <= capacity)) (PreH14 : (capacity <= 3200)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH16 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH17 : (0 <= item)) (PreH18 : (item < item_count)) (PreH19 : (0 <= money)) (PreH20 : (money <= capacity)) (PreH21 : (0 <= option_2)) (PreH22 : (option_2 <= 4)) (PreH23 : (0 <= best)) (PreH24 : (best <= (150000 * (item + 1 ) ))) (PreH25 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH26 : (0 <= main_cost)) (PreH27 : (main_cost <= 1000)) (PreH28 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH29 : (0 <= main_value)) (PreH30 : (main_value <= 50000)) (PreH31 : (0 <= first_cost)) (PreH32 : (first_cost <= 3201)) (PreH33 : (0 <= second_cost)) (PreH34 : (second_cost <= 3201)) (PreH35 : (0 <= first_value)) (PreH36 : (first_value <= 50000)) (PreH37 : (0 <= second_value)) (PreH38 : (second_value <= 50000)) (PreH39 : (has_main = 1)) (PreH40 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH41 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH42 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH43 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH44 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  TT && emp 
|--
  “ (ShoppingGroupMaximum (Znth item table inhabitant) money (3 + 1 ) main_cost main_value first_cost first_value second_cost second_value (((main_value + first_value ) + second_value ) + ((@Znth Z) ((money - ((main_cost + first_cost ) + second_cost ) )) ((Znth item table inhabitant)) (0)) ) ) ”
  &&  “ ((((main_value + first_value ) + second_value ) + ((@Znth Z) ((money - ((main_cost + first_cost ) + second_cost ) )) ((Znth item table inhabitant)) (0)) ) <= (150000 * (item + 1 ) )) ”
  &&  emp
).

Definition maximize_shopping_value_entail_wit_10_2_split_goal_1 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : ((((main_value + first_value ) + second_value ) + ((@Znth Z) ((money - ((main_cost + first_cost ) + second_cost ) )) ((Znth item table inhabitant)) (0)) ) > best)) (PreH2 : (((main_cost + first_cost ) + second_cost ) <= money)) (PreH3 : (option_2 = 3)) (PreH4 : (option_2 <> 2)) (PreH5 : (option_2 = 3)) (PreH6 : (option_2 <> 1)) (PreH7 : (option_2 < 4)) (PreH8 : (1 <= budget)) (PreH9 : (budget <= 32000)) (PreH10 : (1 <= item_count)) (PreH11 : (item_count <= 60)) (PreH12 : (capacity = (budget ÷ 10 ))) (PreH13 : (0 <= capacity)) (PreH14 : (capacity <= 3200)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH16 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH17 : (0 <= item)) (PreH18 : (item < item_count)) (PreH19 : (0 <= money)) (PreH20 : (money <= capacity)) (PreH21 : (0 <= option_2)) (PreH22 : (option_2 <= 4)) (PreH23 : (0 <= best)) (PreH24 : (best <= (150000 * (item + 1 ) ))) (PreH25 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH26 : (0 <= main_cost)) (PreH27 : (main_cost <= 1000)) (PreH28 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH29 : (0 <= main_value)) (PreH30 : (main_value <= 50000)) (PreH31 : (0 <= first_cost)) (PreH32 : (first_cost <= 3201)) (PreH33 : (0 <= second_cost)) (PreH34 : (second_cost <= 3201)) (PreH35 : (0 <= first_value)) (PreH36 : (first_value <= 50000)) (PreH37 : (0 <= second_value)) (PreH38 : (second_value <= 50000)) (PreH39 : (has_main = 1)) (PreH40 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH41 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH42 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH43 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH44 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (ShoppingGroupMaximum (Znth item table inhabitant) money (3 + 1 ) main_cost main_value first_cost first_value second_cost second_value (((main_value + first_value ) + second_value ) + ((@Znth Z) ((money - ((main_cost + first_cost ) + second_cost ) )) ((Znth item table inhabitant)) (0)) ) )
.

Definition maximize_shopping_value_entail_wit_10_2_split_goal_2 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : ((((main_value + first_value ) + second_value ) + ((@Znth Z) ((money - ((main_cost + first_cost ) + second_cost ) )) ((Znth item table inhabitant)) (0)) ) > best)) (PreH2 : (((main_cost + first_cost ) + second_cost ) <= money)) (PreH3 : (option_2 = 3)) (PreH4 : (option_2 <> 2)) (PreH5 : (option_2 = 3)) (PreH6 : (option_2 <> 1)) (PreH7 : (option_2 < 4)) (PreH8 : (1 <= budget)) (PreH9 : (budget <= 32000)) (PreH10 : (1 <= item_count)) (PreH11 : (item_count <= 60)) (PreH12 : (capacity = (budget ÷ 10 ))) (PreH13 : (0 <= capacity)) (PreH14 : (capacity <= 3200)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH16 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH17 : (0 <= item)) (PreH18 : (item < item_count)) (PreH19 : (0 <= money)) (PreH20 : (money <= capacity)) (PreH21 : (0 <= option_2)) (PreH22 : (option_2 <= 4)) (PreH23 : (0 <= best)) (PreH24 : (best <= (150000 * (item + 1 ) ))) (PreH25 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH26 : (0 <= main_cost)) (PreH27 : (main_cost <= 1000)) (PreH28 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH29 : (0 <= main_value)) (PreH30 : (main_value <= 50000)) (PreH31 : (0 <= first_cost)) (PreH32 : (first_cost <= 3201)) (PreH33 : (0 <= second_cost)) (PreH34 : (second_cost <= 3201)) (PreH35 : (0 <= first_value)) (PreH36 : (first_value <= 50000)) (PreH37 : (0 <= second_value)) (PreH38 : (second_value <= 50000)) (PreH39 : (has_main = 1)) (PreH40 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH41 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH42 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH43 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH44 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  ((((main_value + first_value ) + second_value ) + ((@Znth Z) ((money - ((main_cost + first_cost ) + second_cost ) )) ((Znth item table inhabitant)) (0)) ) <= (150000 * (item + 1 ) ))
.

Definition maximize_shopping_value_entail_wit_10_3 :=
(
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (((main_value + first_value ) + ((@Znth Z) ((money - (main_cost + first_cost ) )) ((Znth item table inhabitant)) (0)) ) > best)) (PreH2 : ((main_cost + first_cost ) <= money)) (PreH3 : (option_2 <> 3)) (PreH4 : (option_2 <> 2)) (PreH5 : (option_2 = 1)) (PreH6 : (option_2 < 4)) (PreH7 : (1 <= budget)) (PreH8 : (budget <= 32000)) (PreH9 : (1 <= item_count)) (PreH10 : (item_count <= 60)) (PreH11 : (capacity = (budget ÷ 10 ))) (PreH12 : (0 <= capacity)) (PreH13 : (capacity <= 3200)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH15 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH16 : (0 <= item)) (PreH17 : (item < item_count)) (PreH18 : (0 <= money)) (PreH19 : (money <= capacity)) (PreH20 : (0 <= option_2)) (PreH21 : (option_2 <= 4)) (PreH22 : (0 <= best)) (PreH23 : (best <= (150000 * (item + 1 ) ))) (PreH24 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH25 : (0 <= main_cost)) (PreH26 : (main_cost <= 1000)) (PreH27 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH28 : (0 <= main_value)) (PreH29 : (main_value <= 50000)) (PreH30 : (0 <= first_cost)) (PreH31 : (first_cost <= 3201)) (PreH32 : (0 <= second_cost)) (PreH33 : (second_cost <= 3201)) (PreH34 : (0 <= first_value)) (PreH35 : (first_value <= 50000)) (PreH36 : (0 <= second_value)) (PreH37 : (second_value <= 50000)) (PreH38 : (has_main = 1)) (PreH39 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH40 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH41 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH42 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH43 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full dp 61 3201 table )
  **  (IntArray2.full items 60 3 data )
|--
  EX (table_2: (@list (@list Z))) ,
  “ (1 <= budget) ”
  &&  “ (budget <= 32000) ”
  &&  “ (1 <= item_count) ”
  &&  “ (item_count <= 60) ”
  &&  “ (capacity = (budget ÷ 10 )) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 3200) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0)))) ”
  &&  “ forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0)) ”
  &&  “ (0 <= item) ”
  &&  “ (item < item_count) ”
  &&  “ (0 <= money) ”
  &&  “ (money <= capacity) ”
  &&  “ (0 <= (option_2 + 1 )) ”
  &&  “ ((option_2 + 1 ) <= 4) ”
  &&  “ (0 <= ((main_value + first_value ) + ((@Znth Z) ((money - (main_cost + first_cost ) )) ((Znth item table inhabitant)) (0)) )) ”
  &&  “ (((main_value + first_value ) + ((@Znth Z) ((money - (main_cost + first_cost ) )) ((Znth item table inhabitant)) (0)) ) <= (150000 * (item + 1 ) )) ”
  &&  “ (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 )) ”
  &&  “ (0 <= main_cost) ”
  &&  “ (main_cost <= 1000) ”
  &&  “ (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) )) ”
  &&  “ (0 <= main_value) ”
  &&  “ (main_value <= 50000) ”
  &&  “ (0 <= first_cost) ”
  &&  “ (first_cost <= 3201) ”
  &&  “ (0 <= second_cost) ”
  &&  “ (second_cost <= 3201) ”
  &&  “ (0 <= first_value) ”
  &&  “ (first_value <= 50000) ”
  &&  “ (0 <= second_value) ”
  &&  “ (second_value <= 50000) ”
  &&  “ (has_main = 1) ”
  &&  “ ((Znth 2 (Znth item data inhabitant) 0) = 0) ”
  &&  “ (ShoppingAttachments data item item_count first_cost first_value second_cost second_value ) ”
  &&  “ (ShoppingGroupMaximum (Znth item table_2 inhabitant) money (option_2 + 1 ) main_cost main_value first_cost first_value second_cost second_value ((main_value + first_value ) + ((@Znth Z) ((money - (main_cost + first_cost ) )) ((Znth item table inhabitant)) (0)) ) ) ”
  &&  “ (ShoppingTable data table_2 item_count capacity (item + 1 ) money ) ”
  &&  “ forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table_2 inhabitant) 0)) /\ ((Znth m (Znth r table_2 inhabitant) 0) <= (150000 * r )))) ”
  &&  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table_2 )
) \/
(
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (((main_value + first_value ) + ((@Znth Z) ((money - (main_cost + first_cost ) )) ((Znth item table inhabitant)) (0)) ) > best)) (PreH2 : ((main_cost + first_cost ) <= money)) (PreH3 : (option_2 <> 3)) (PreH4 : (option_2 <> 2)) (PreH5 : (option_2 = 1)) (PreH6 : (option_2 < 4)) (PreH7 : (1 <= budget)) (PreH8 : (budget <= 32000)) (PreH9 : (1 <= item_count)) (PreH10 : (item_count <= 60)) (PreH11 : (capacity = (budget ÷ 10 ))) (PreH12 : (0 <= capacity)) (PreH13 : (capacity <= 3200)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH15 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH16 : (0 <= item)) (PreH17 : (item < item_count)) (PreH18 : (0 <= money)) (PreH19 : (money <= capacity)) (PreH20 : (0 <= option_2)) (PreH21 : (option_2 <= 4)) (PreH22 : (0 <= best)) (PreH23 : (best <= (150000 * (item + 1 ) ))) (PreH24 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH25 : (0 <= main_cost)) (PreH26 : (main_cost <= 1000)) (PreH27 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH28 : (0 <= main_value)) (PreH29 : (main_value <= 50000)) (PreH30 : (0 <= first_cost)) (PreH31 : (first_cost <= 3201)) (PreH32 : (0 <= second_cost)) (PreH33 : (second_cost <= 3201)) (PreH34 : (0 <= first_value)) (PreH35 : (first_value <= 50000)) (PreH36 : (0 <= second_value)) (PreH37 : (second_value <= 50000)) (PreH38 : (has_main = 1)) (PreH39 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH40 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH41 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH42 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH43 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  TT && emp 
|--
  “ (ShoppingGroupMaximum (Znth item table inhabitant) money (1 + 1 ) main_cost main_value first_cost first_value second_cost second_value ((main_value + first_value ) + ((@Znth Z) ((money - (main_cost + first_cost ) )) ((Znth item table inhabitant)) (0)) ) ) ”
  &&  “ (((main_value + first_value ) + ((@Znth Z) ((money - (main_cost + first_cost ) )) ((Znth item table inhabitant)) (0)) ) <= (150000 * (item + 1 ) )) ”
  &&  emp
).

Definition maximize_shopping_value_entail_wit_10_3_split_goal_1 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (((main_value + first_value ) + ((@Znth Z) ((money - (main_cost + first_cost ) )) ((Znth item table inhabitant)) (0)) ) > best)) (PreH2 : ((main_cost + first_cost ) <= money)) (PreH3 : (option_2 <> 3)) (PreH4 : (option_2 <> 2)) (PreH5 : (option_2 = 1)) (PreH6 : (option_2 < 4)) (PreH7 : (1 <= budget)) (PreH8 : (budget <= 32000)) (PreH9 : (1 <= item_count)) (PreH10 : (item_count <= 60)) (PreH11 : (capacity = (budget ÷ 10 ))) (PreH12 : (0 <= capacity)) (PreH13 : (capacity <= 3200)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH15 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH16 : (0 <= item)) (PreH17 : (item < item_count)) (PreH18 : (0 <= money)) (PreH19 : (money <= capacity)) (PreH20 : (0 <= option_2)) (PreH21 : (option_2 <= 4)) (PreH22 : (0 <= best)) (PreH23 : (best <= (150000 * (item + 1 ) ))) (PreH24 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH25 : (0 <= main_cost)) (PreH26 : (main_cost <= 1000)) (PreH27 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH28 : (0 <= main_value)) (PreH29 : (main_value <= 50000)) (PreH30 : (0 <= first_cost)) (PreH31 : (first_cost <= 3201)) (PreH32 : (0 <= second_cost)) (PreH33 : (second_cost <= 3201)) (PreH34 : (0 <= first_value)) (PreH35 : (first_value <= 50000)) (PreH36 : (0 <= second_value)) (PreH37 : (second_value <= 50000)) (PreH38 : (has_main = 1)) (PreH39 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH40 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH41 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH42 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH43 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (ShoppingGroupMaximum (Znth item table inhabitant) money (1 + 1 ) main_cost main_value first_cost first_value second_cost second_value ((main_value + first_value ) + ((@Znth Z) ((money - (main_cost + first_cost ) )) ((Znth item table inhabitant)) (0)) ) )
.

Definition maximize_shopping_value_entail_wit_10_3_split_goal_2 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (((main_value + first_value ) + ((@Znth Z) ((money - (main_cost + first_cost ) )) ((Znth item table inhabitant)) (0)) ) > best)) (PreH2 : ((main_cost + first_cost ) <= money)) (PreH3 : (option_2 <> 3)) (PreH4 : (option_2 <> 2)) (PreH5 : (option_2 = 1)) (PreH6 : (option_2 < 4)) (PreH7 : (1 <= budget)) (PreH8 : (budget <= 32000)) (PreH9 : (1 <= item_count)) (PreH10 : (item_count <= 60)) (PreH11 : (capacity = (budget ÷ 10 ))) (PreH12 : (0 <= capacity)) (PreH13 : (capacity <= 3200)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH15 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH16 : (0 <= item)) (PreH17 : (item < item_count)) (PreH18 : (0 <= money)) (PreH19 : (money <= capacity)) (PreH20 : (0 <= option_2)) (PreH21 : (option_2 <= 4)) (PreH22 : (0 <= best)) (PreH23 : (best <= (150000 * (item + 1 ) ))) (PreH24 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH25 : (0 <= main_cost)) (PreH26 : (main_cost <= 1000)) (PreH27 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH28 : (0 <= main_value)) (PreH29 : (main_value <= 50000)) (PreH30 : (0 <= first_cost)) (PreH31 : (first_cost <= 3201)) (PreH32 : (0 <= second_cost)) (PreH33 : (second_cost <= 3201)) (PreH34 : (0 <= first_value)) (PreH35 : (first_value <= 50000)) (PreH36 : (0 <= second_value)) (PreH37 : (second_value <= 50000)) (PreH38 : (has_main = 1)) (PreH39 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH40 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH41 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH42 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH43 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (((main_value + first_value ) + ((@Znth Z) ((money - (main_cost + first_cost ) )) ((Znth item table inhabitant)) (0)) ) <= (150000 * (item + 1 ) ))
.

Definition maximize_shopping_value_entail_wit_10_4 :=
(
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : ((main_value + ((@Znth Z) ((money - main_cost )) ((Znth item table inhabitant)) (0)) ) > best)) (PreH2 : (main_cost <= money)) (PreH3 : (option_2 <> 3)) (PreH4 : (option_2 <> 2)) (PreH5 : (option_2 <> 3)) (PreH6 : (option_2 <> 1)) (PreH7 : (option_2 < 4)) (PreH8 : (1 <= budget)) (PreH9 : (budget <= 32000)) (PreH10 : (1 <= item_count)) (PreH11 : (item_count <= 60)) (PreH12 : (capacity = (budget ÷ 10 ))) (PreH13 : (0 <= capacity)) (PreH14 : (capacity <= 3200)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH16 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH17 : (0 <= item)) (PreH18 : (item < item_count)) (PreH19 : (0 <= money)) (PreH20 : (money <= capacity)) (PreH21 : (0 <= option_2)) (PreH22 : (option_2 <= 4)) (PreH23 : (0 <= best)) (PreH24 : (best <= (150000 * (item + 1 ) ))) (PreH25 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH26 : (0 <= main_cost)) (PreH27 : (main_cost <= 1000)) (PreH28 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH29 : (0 <= main_value)) (PreH30 : (main_value <= 50000)) (PreH31 : (0 <= first_cost)) (PreH32 : (first_cost <= 3201)) (PreH33 : (0 <= second_cost)) (PreH34 : (second_cost <= 3201)) (PreH35 : (0 <= first_value)) (PreH36 : (first_value <= 50000)) (PreH37 : (0 <= second_value)) (PreH38 : (second_value <= 50000)) (PreH39 : (has_main = 1)) (PreH40 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH41 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH42 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH43 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH44 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full dp 61 3201 table )
  **  (IntArray2.full items 60 3 data )
|--
  EX (table_2: (@list (@list Z))) ,
  “ (1 <= budget) ”
  &&  “ (budget <= 32000) ”
  &&  “ (1 <= item_count) ”
  &&  “ (item_count <= 60) ”
  &&  “ (capacity = (budget ÷ 10 )) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 3200) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0)))) ”
  &&  “ forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0)) ”
  &&  “ (0 <= item) ”
  &&  “ (item < item_count) ”
  &&  “ (0 <= money) ”
  &&  “ (money <= capacity) ”
  &&  “ (0 <= (option_2 + 1 )) ”
  &&  “ ((option_2 + 1 ) <= 4) ”
  &&  “ (0 <= (main_value + ((@Znth Z) ((money - main_cost )) ((Znth item table inhabitant)) (0)) )) ”
  &&  “ ((main_value + ((@Znth Z) ((money - main_cost )) ((Znth item table inhabitant)) (0)) ) <= (150000 * (item + 1 ) )) ”
  &&  “ (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 )) ”
  &&  “ (0 <= main_cost) ”
  &&  “ (main_cost <= 1000) ”
  &&  “ (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) )) ”
  &&  “ (0 <= main_value) ”
  &&  “ (main_value <= 50000) ”
  &&  “ (0 <= first_cost) ”
  &&  “ (first_cost <= 3201) ”
  &&  “ (0 <= second_cost) ”
  &&  “ (second_cost <= 3201) ”
  &&  “ (0 <= first_value) ”
  &&  “ (first_value <= 50000) ”
  &&  “ (0 <= second_value) ”
  &&  “ (second_value <= 50000) ”
  &&  “ (has_main = 1) ”
  &&  “ ((Znth 2 (Znth item data inhabitant) 0) = 0) ”
  &&  “ (ShoppingAttachments data item item_count first_cost first_value second_cost second_value ) ”
  &&  “ (ShoppingGroupMaximum (Znth item table_2 inhabitant) money (option_2 + 1 ) main_cost main_value first_cost first_value second_cost second_value (main_value + ((@Znth Z) ((money - main_cost )) ((Znth item table inhabitant)) (0)) ) ) ”
  &&  “ (ShoppingTable data table_2 item_count capacity (item + 1 ) money ) ”
  &&  “ forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table_2 inhabitant) 0)) /\ ((Znth m (Znth r table_2 inhabitant) 0) <= (150000 * r )))) ”
  &&  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table_2 )
) \/
(
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : ((main_value + ((@Znth Z) ((money - main_cost )) ((Znth item table inhabitant)) (0)) ) > best)) (PreH2 : (main_cost <= money)) (PreH3 : (option_2 <> 3)) (PreH4 : (option_2 <> 2)) (PreH5 : (option_2 <> 3)) (PreH6 : (option_2 <> 1)) (PreH7 : (option_2 < 4)) (PreH8 : (1 <= budget)) (PreH9 : (budget <= 32000)) (PreH10 : (1 <= item_count)) (PreH11 : (item_count <= 60)) (PreH12 : (capacity = (budget ÷ 10 ))) (PreH13 : (0 <= capacity)) (PreH14 : (capacity <= 3200)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH16 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH17 : (0 <= item)) (PreH18 : (item < item_count)) (PreH19 : (0 <= money)) (PreH20 : (money <= capacity)) (PreH21 : (0 <= option_2)) (PreH22 : (option_2 <= 4)) (PreH23 : (0 <= best)) (PreH24 : (best <= (150000 * (item + 1 ) ))) (PreH25 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH26 : (0 <= main_cost)) (PreH27 : (main_cost <= 1000)) (PreH28 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH29 : (0 <= main_value)) (PreH30 : (main_value <= 50000)) (PreH31 : (0 <= first_cost)) (PreH32 : (first_cost <= 3201)) (PreH33 : (0 <= second_cost)) (PreH34 : (second_cost <= 3201)) (PreH35 : (0 <= first_value)) (PreH36 : (first_value <= 50000)) (PreH37 : (0 <= second_value)) (PreH38 : (second_value <= 50000)) (PreH39 : (has_main = 1)) (PreH40 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH41 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH42 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH43 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH44 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  TT && emp 
|--
  “ (ShoppingGroupMaximum (Znth item table inhabitant) money (option_2 + 1 ) main_cost main_value first_cost first_value second_cost second_value (main_value + ((@Znth Z) ((money - main_cost )) ((Znth item table inhabitant)) (0)) ) ) ”
  &&  “ ((main_value + ((@Znth Z) ((money - main_cost )) ((Znth item table inhabitant)) (0)) ) <= (150000 * (item + 1 ) )) ”
  &&  emp
).

Definition maximize_shopping_value_entail_wit_10_4_split_goal_1 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : ((main_value + ((@Znth Z) ((money - main_cost )) ((Znth item table inhabitant)) (0)) ) > best)) (PreH2 : (main_cost <= money)) (PreH3 : (option_2 <> 3)) (PreH4 : (option_2 <> 2)) (PreH5 : (option_2 <> 3)) (PreH6 : (option_2 <> 1)) (PreH7 : (option_2 < 4)) (PreH8 : (1 <= budget)) (PreH9 : (budget <= 32000)) (PreH10 : (1 <= item_count)) (PreH11 : (item_count <= 60)) (PreH12 : (capacity = (budget ÷ 10 ))) (PreH13 : (0 <= capacity)) (PreH14 : (capacity <= 3200)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH16 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH17 : (0 <= item)) (PreH18 : (item < item_count)) (PreH19 : (0 <= money)) (PreH20 : (money <= capacity)) (PreH21 : (0 <= option_2)) (PreH22 : (option_2 <= 4)) (PreH23 : (0 <= best)) (PreH24 : (best <= (150000 * (item + 1 ) ))) (PreH25 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH26 : (0 <= main_cost)) (PreH27 : (main_cost <= 1000)) (PreH28 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH29 : (0 <= main_value)) (PreH30 : (main_value <= 50000)) (PreH31 : (0 <= first_cost)) (PreH32 : (first_cost <= 3201)) (PreH33 : (0 <= second_cost)) (PreH34 : (second_cost <= 3201)) (PreH35 : (0 <= first_value)) (PreH36 : (first_value <= 50000)) (PreH37 : (0 <= second_value)) (PreH38 : (second_value <= 50000)) (PreH39 : (has_main = 1)) (PreH40 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH41 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH42 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH43 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH44 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (ShoppingGroupMaximum (Znth item table inhabitant) money (option_2 + 1 ) main_cost main_value first_cost first_value second_cost second_value (main_value + ((@Znth Z) ((money - main_cost )) ((Znth item table inhabitant)) (0)) ) )
.

Definition maximize_shopping_value_entail_wit_10_4_split_goal_2 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : ((main_value + ((@Znth Z) ((money - main_cost )) ((Znth item table inhabitant)) (0)) ) > best)) (PreH2 : (main_cost <= money)) (PreH3 : (option_2 <> 3)) (PreH4 : (option_2 <> 2)) (PreH5 : (option_2 <> 3)) (PreH6 : (option_2 <> 1)) (PreH7 : (option_2 < 4)) (PreH8 : (1 <= budget)) (PreH9 : (budget <= 32000)) (PreH10 : (1 <= item_count)) (PreH11 : (item_count <= 60)) (PreH12 : (capacity = (budget ÷ 10 ))) (PreH13 : (0 <= capacity)) (PreH14 : (capacity <= 3200)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH16 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH17 : (0 <= item)) (PreH18 : (item < item_count)) (PreH19 : (0 <= money)) (PreH20 : (money <= capacity)) (PreH21 : (0 <= option_2)) (PreH22 : (option_2 <= 4)) (PreH23 : (0 <= best)) (PreH24 : (best <= (150000 * (item + 1 ) ))) (PreH25 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH26 : (0 <= main_cost)) (PreH27 : (main_cost <= 1000)) (PreH28 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH29 : (0 <= main_value)) (PreH30 : (main_value <= 50000)) (PreH31 : (0 <= first_cost)) (PreH32 : (first_cost <= 3201)) (PreH33 : (0 <= second_cost)) (PreH34 : (second_cost <= 3201)) (PreH35 : (0 <= first_value)) (PreH36 : (first_value <= 50000)) (PreH37 : (0 <= second_value)) (PreH38 : (second_value <= 50000)) (PreH39 : (has_main = 1)) (PreH40 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH41 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH42 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH43 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH44 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  ((main_value + ((@Znth Z) ((money - main_cost )) ((Znth item table inhabitant)) (0)) ) <= (150000 * (item + 1 ) ))
.

Definition maximize_shopping_value_entail_wit_10_5 :=
(
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (((main_value + second_value ) + ((@Znth Z) ((money - (main_cost + second_cost ) )) ((Znth item table inhabitant)) (0)) ) <= best)) (PreH2 : ((main_cost + second_cost ) <= money)) (PreH3 : (option_2 = 2)) (PreH4 : (option_2 <> 3)) (PreH5 : (option_2 <> 1)) (PreH6 : (option_2 < 4)) (PreH7 : (1 <= budget)) (PreH8 : (budget <= 32000)) (PreH9 : (1 <= item_count)) (PreH10 : (item_count <= 60)) (PreH11 : (capacity = (budget ÷ 10 ))) (PreH12 : (0 <= capacity)) (PreH13 : (capacity <= 3200)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH15 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH16 : (0 <= item)) (PreH17 : (item < item_count)) (PreH18 : (0 <= money)) (PreH19 : (money <= capacity)) (PreH20 : (0 <= option_2)) (PreH21 : (option_2 <= 4)) (PreH22 : (0 <= best)) (PreH23 : (best <= (150000 * (item + 1 ) ))) (PreH24 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH25 : (0 <= main_cost)) (PreH26 : (main_cost <= 1000)) (PreH27 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH28 : (0 <= main_value)) (PreH29 : (main_value <= 50000)) (PreH30 : (0 <= first_cost)) (PreH31 : (first_cost <= 3201)) (PreH32 : (0 <= second_cost)) (PreH33 : (second_cost <= 3201)) (PreH34 : (0 <= first_value)) (PreH35 : (first_value <= 50000)) (PreH36 : (0 <= second_value)) (PreH37 : (second_value <= 50000)) (PreH38 : (has_main = 1)) (PreH39 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH40 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH41 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH42 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH43 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full dp 61 3201 table )
  **  (IntArray2.full items 60 3 data )
|--
  EX (table_2: (@list (@list Z))) ,
  “ (1 <= budget) ”
  &&  “ (budget <= 32000) ”
  &&  “ (1 <= item_count) ”
  &&  “ (item_count <= 60) ”
  &&  “ (capacity = (budget ÷ 10 )) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 3200) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0)))) ”
  &&  “ forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0)) ”
  &&  “ (0 <= item) ”
  &&  “ (item < item_count) ”
  &&  “ (0 <= money) ”
  &&  “ (money <= capacity) ”
  &&  “ (0 <= (option_2 + 1 )) ”
  &&  “ ((option_2 + 1 ) <= 4) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= (150000 * (item + 1 ) )) ”
  &&  “ (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 )) ”
  &&  “ (0 <= main_cost) ”
  &&  “ (main_cost <= 1000) ”
  &&  “ (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) )) ”
  &&  “ (0 <= main_value) ”
  &&  “ (main_value <= 50000) ”
  &&  “ (0 <= first_cost) ”
  &&  “ (first_cost <= 3201) ”
  &&  “ (0 <= second_cost) ”
  &&  “ (second_cost <= 3201) ”
  &&  “ (0 <= first_value) ”
  &&  “ (first_value <= 50000) ”
  &&  “ (0 <= second_value) ”
  &&  “ (second_value <= 50000) ”
  &&  “ (has_main = 1) ”
  &&  “ ((Znth 2 (Znth item data inhabitant) 0) = 0) ”
  &&  “ (ShoppingAttachments data item item_count first_cost first_value second_cost second_value ) ”
  &&  “ (ShoppingGroupMaximum (Znth item table_2 inhabitant) money (option_2 + 1 ) main_cost main_value first_cost first_value second_cost second_value best ) ”
  &&  “ (ShoppingTable data table_2 item_count capacity (item + 1 ) money ) ”
  &&  “ forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table_2 inhabitant) 0)) /\ ((Znth m (Znth r table_2 inhabitant) 0) <= (150000 * r )))) ”
  &&  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table_2 )
) \/
(
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (((main_value + second_value ) + ((@Znth Z) ((money - (main_cost + second_cost ) )) ((Znth item table inhabitant)) (0)) ) <= best)) (PreH2 : ((main_cost + second_cost ) <= money)) (PreH3 : (option_2 = 2)) (PreH4 : (option_2 <> 3)) (PreH5 : (option_2 <> 1)) (PreH6 : (option_2 < 4)) (PreH7 : (1 <= budget)) (PreH8 : (budget <= 32000)) (PreH9 : (1 <= item_count)) (PreH10 : (item_count <= 60)) (PreH11 : (capacity = (budget ÷ 10 ))) (PreH12 : (0 <= capacity)) (PreH13 : (capacity <= 3200)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH15 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH16 : (0 <= item)) (PreH17 : (item < item_count)) (PreH18 : (0 <= money)) (PreH19 : (money <= capacity)) (PreH20 : (0 <= option_2)) (PreH21 : (option_2 <= 4)) (PreH22 : (0 <= best)) (PreH23 : (best <= (150000 * (item + 1 ) ))) (PreH24 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH25 : (0 <= main_cost)) (PreH26 : (main_cost <= 1000)) (PreH27 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH28 : (0 <= main_value)) (PreH29 : (main_value <= 50000)) (PreH30 : (0 <= first_cost)) (PreH31 : (first_cost <= 3201)) (PreH32 : (0 <= second_cost)) (PreH33 : (second_cost <= 3201)) (PreH34 : (0 <= first_value)) (PreH35 : (first_value <= 50000)) (PreH36 : (0 <= second_value)) (PreH37 : (second_value <= 50000)) (PreH38 : (has_main = 1)) (PreH39 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH40 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH41 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH42 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH43 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  TT && emp 
|--
  “ (ShoppingGroupMaximum (Znth item table inhabitant) money (2 + 1 ) main_cost main_value first_cost first_value second_cost second_value best ) ”
  &&  emp
).

Definition maximize_shopping_value_entail_wit_10_5_split_goal_1 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (((main_value + second_value ) + ((@Znth Z) ((money - (main_cost + second_cost ) )) ((Znth item table inhabitant)) (0)) ) <= best)) (PreH2 : ((main_cost + second_cost ) <= money)) (PreH3 : (option_2 = 2)) (PreH4 : (option_2 <> 3)) (PreH5 : (option_2 <> 1)) (PreH6 : (option_2 < 4)) (PreH7 : (1 <= budget)) (PreH8 : (budget <= 32000)) (PreH9 : (1 <= item_count)) (PreH10 : (item_count <= 60)) (PreH11 : (capacity = (budget ÷ 10 ))) (PreH12 : (0 <= capacity)) (PreH13 : (capacity <= 3200)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH15 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH16 : (0 <= item)) (PreH17 : (item < item_count)) (PreH18 : (0 <= money)) (PreH19 : (money <= capacity)) (PreH20 : (0 <= option_2)) (PreH21 : (option_2 <= 4)) (PreH22 : (0 <= best)) (PreH23 : (best <= (150000 * (item + 1 ) ))) (PreH24 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH25 : (0 <= main_cost)) (PreH26 : (main_cost <= 1000)) (PreH27 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH28 : (0 <= main_value)) (PreH29 : (main_value <= 50000)) (PreH30 : (0 <= first_cost)) (PreH31 : (first_cost <= 3201)) (PreH32 : (0 <= second_cost)) (PreH33 : (second_cost <= 3201)) (PreH34 : (0 <= first_value)) (PreH35 : (first_value <= 50000)) (PreH36 : (0 <= second_value)) (PreH37 : (second_value <= 50000)) (PreH38 : (has_main = 1)) (PreH39 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH40 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH41 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH42 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH43 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (ShoppingGroupMaximum (Znth item table inhabitant) money (2 + 1 ) main_cost main_value first_cost first_value second_cost second_value best )
.

Definition maximize_shopping_value_entail_wit_10_6 :=
(
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : ((((main_value + first_value ) + second_value ) + ((@Znth Z) ((money - ((main_cost + first_cost ) + second_cost ) )) ((Znth item table inhabitant)) (0)) ) <= best)) (PreH2 : (((main_cost + first_cost ) + second_cost ) <= money)) (PreH3 : (option_2 = 3)) (PreH4 : (option_2 <> 2)) (PreH5 : (option_2 = 3)) (PreH6 : (option_2 <> 1)) (PreH7 : (option_2 < 4)) (PreH8 : (1 <= budget)) (PreH9 : (budget <= 32000)) (PreH10 : (1 <= item_count)) (PreH11 : (item_count <= 60)) (PreH12 : (capacity = (budget ÷ 10 ))) (PreH13 : (0 <= capacity)) (PreH14 : (capacity <= 3200)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH16 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH17 : (0 <= item)) (PreH18 : (item < item_count)) (PreH19 : (0 <= money)) (PreH20 : (money <= capacity)) (PreH21 : (0 <= option_2)) (PreH22 : (option_2 <= 4)) (PreH23 : (0 <= best)) (PreH24 : (best <= (150000 * (item + 1 ) ))) (PreH25 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH26 : (0 <= main_cost)) (PreH27 : (main_cost <= 1000)) (PreH28 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH29 : (0 <= main_value)) (PreH30 : (main_value <= 50000)) (PreH31 : (0 <= first_cost)) (PreH32 : (first_cost <= 3201)) (PreH33 : (0 <= second_cost)) (PreH34 : (second_cost <= 3201)) (PreH35 : (0 <= first_value)) (PreH36 : (first_value <= 50000)) (PreH37 : (0 <= second_value)) (PreH38 : (second_value <= 50000)) (PreH39 : (has_main = 1)) (PreH40 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH41 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH42 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH43 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH44 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full dp 61 3201 table )
  **  (IntArray2.full items 60 3 data )
|--
  EX (table_2: (@list (@list Z))) ,
  “ (1 <= budget) ”
  &&  “ (budget <= 32000) ”
  &&  “ (1 <= item_count) ”
  &&  “ (item_count <= 60) ”
  &&  “ (capacity = (budget ÷ 10 )) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 3200) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0)))) ”
  &&  “ forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0)) ”
  &&  “ (0 <= item) ”
  &&  “ (item < item_count) ”
  &&  “ (0 <= money) ”
  &&  “ (money <= capacity) ”
  &&  “ (0 <= (option_2 + 1 )) ”
  &&  “ ((option_2 + 1 ) <= 4) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= (150000 * (item + 1 ) )) ”
  &&  “ (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 )) ”
  &&  “ (0 <= main_cost) ”
  &&  “ (main_cost <= 1000) ”
  &&  “ (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) )) ”
  &&  “ (0 <= main_value) ”
  &&  “ (main_value <= 50000) ”
  &&  “ (0 <= first_cost) ”
  &&  “ (first_cost <= 3201) ”
  &&  “ (0 <= second_cost) ”
  &&  “ (second_cost <= 3201) ”
  &&  “ (0 <= first_value) ”
  &&  “ (first_value <= 50000) ”
  &&  “ (0 <= second_value) ”
  &&  “ (second_value <= 50000) ”
  &&  “ (has_main = 1) ”
  &&  “ ((Znth 2 (Znth item data inhabitant) 0) = 0) ”
  &&  “ (ShoppingAttachments data item item_count first_cost first_value second_cost second_value ) ”
  &&  “ (ShoppingGroupMaximum (Znth item table_2 inhabitant) money (option_2 + 1 ) main_cost main_value first_cost first_value second_cost second_value best ) ”
  &&  “ (ShoppingTable data table_2 item_count capacity (item + 1 ) money ) ”
  &&  “ forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table_2 inhabitant) 0)) /\ ((Znth m (Znth r table_2 inhabitant) 0) <= (150000 * r )))) ”
  &&  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table_2 )
) \/
(
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : ((((main_value + first_value ) + second_value ) + ((@Znth Z) ((money - ((main_cost + first_cost ) + second_cost ) )) ((Znth item table inhabitant)) (0)) ) <= best)) (PreH2 : (((main_cost + first_cost ) + second_cost ) <= money)) (PreH3 : (option_2 = 3)) (PreH4 : (option_2 <> 2)) (PreH5 : (option_2 = 3)) (PreH6 : (option_2 <> 1)) (PreH7 : (option_2 < 4)) (PreH8 : (1 <= budget)) (PreH9 : (budget <= 32000)) (PreH10 : (1 <= item_count)) (PreH11 : (item_count <= 60)) (PreH12 : (capacity = (budget ÷ 10 ))) (PreH13 : (0 <= capacity)) (PreH14 : (capacity <= 3200)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH16 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH17 : (0 <= item)) (PreH18 : (item < item_count)) (PreH19 : (0 <= money)) (PreH20 : (money <= capacity)) (PreH21 : (0 <= option_2)) (PreH22 : (option_2 <= 4)) (PreH23 : (0 <= best)) (PreH24 : (best <= (150000 * (item + 1 ) ))) (PreH25 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH26 : (0 <= main_cost)) (PreH27 : (main_cost <= 1000)) (PreH28 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH29 : (0 <= main_value)) (PreH30 : (main_value <= 50000)) (PreH31 : (0 <= first_cost)) (PreH32 : (first_cost <= 3201)) (PreH33 : (0 <= second_cost)) (PreH34 : (second_cost <= 3201)) (PreH35 : (0 <= first_value)) (PreH36 : (first_value <= 50000)) (PreH37 : (0 <= second_value)) (PreH38 : (second_value <= 50000)) (PreH39 : (has_main = 1)) (PreH40 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH41 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH42 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH43 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH44 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  TT && emp 
|--
  “ (ShoppingGroupMaximum (Znth item table inhabitant) money (3 + 1 ) main_cost main_value first_cost first_value second_cost second_value best ) ”
  &&  emp
).

Definition maximize_shopping_value_entail_wit_10_6_split_goal_1 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : ((((main_value + first_value ) + second_value ) + ((@Znth Z) ((money - ((main_cost + first_cost ) + second_cost ) )) ((Znth item table inhabitant)) (0)) ) <= best)) (PreH2 : (((main_cost + first_cost ) + second_cost ) <= money)) (PreH3 : (option_2 = 3)) (PreH4 : (option_2 <> 2)) (PreH5 : (option_2 = 3)) (PreH6 : (option_2 <> 1)) (PreH7 : (option_2 < 4)) (PreH8 : (1 <= budget)) (PreH9 : (budget <= 32000)) (PreH10 : (1 <= item_count)) (PreH11 : (item_count <= 60)) (PreH12 : (capacity = (budget ÷ 10 ))) (PreH13 : (0 <= capacity)) (PreH14 : (capacity <= 3200)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH16 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH17 : (0 <= item)) (PreH18 : (item < item_count)) (PreH19 : (0 <= money)) (PreH20 : (money <= capacity)) (PreH21 : (0 <= option_2)) (PreH22 : (option_2 <= 4)) (PreH23 : (0 <= best)) (PreH24 : (best <= (150000 * (item + 1 ) ))) (PreH25 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH26 : (0 <= main_cost)) (PreH27 : (main_cost <= 1000)) (PreH28 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH29 : (0 <= main_value)) (PreH30 : (main_value <= 50000)) (PreH31 : (0 <= first_cost)) (PreH32 : (first_cost <= 3201)) (PreH33 : (0 <= second_cost)) (PreH34 : (second_cost <= 3201)) (PreH35 : (0 <= first_value)) (PreH36 : (first_value <= 50000)) (PreH37 : (0 <= second_value)) (PreH38 : (second_value <= 50000)) (PreH39 : (has_main = 1)) (PreH40 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH41 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH42 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH43 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH44 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (ShoppingGroupMaximum (Znth item table inhabitant) money (3 + 1 ) main_cost main_value first_cost first_value second_cost second_value best )
.

Definition maximize_shopping_value_entail_wit_10_7 :=
(
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (((main_value + first_value ) + ((@Znth Z) ((money - (main_cost + first_cost ) )) ((Znth item table inhabitant)) (0)) ) <= best)) (PreH2 : ((main_cost + first_cost ) <= money)) (PreH3 : (option_2 <> 3)) (PreH4 : (option_2 <> 2)) (PreH5 : (option_2 = 1)) (PreH6 : (option_2 < 4)) (PreH7 : (1 <= budget)) (PreH8 : (budget <= 32000)) (PreH9 : (1 <= item_count)) (PreH10 : (item_count <= 60)) (PreH11 : (capacity = (budget ÷ 10 ))) (PreH12 : (0 <= capacity)) (PreH13 : (capacity <= 3200)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH15 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH16 : (0 <= item)) (PreH17 : (item < item_count)) (PreH18 : (0 <= money)) (PreH19 : (money <= capacity)) (PreH20 : (0 <= option_2)) (PreH21 : (option_2 <= 4)) (PreH22 : (0 <= best)) (PreH23 : (best <= (150000 * (item + 1 ) ))) (PreH24 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH25 : (0 <= main_cost)) (PreH26 : (main_cost <= 1000)) (PreH27 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH28 : (0 <= main_value)) (PreH29 : (main_value <= 50000)) (PreH30 : (0 <= first_cost)) (PreH31 : (first_cost <= 3201)) (PreH32 : (0 <= second_cost)) (PreH33 : (second_cost <= 3201)) (PreH34 : (0 <= first_value)) (PreH35 : (first_value <= 50000)) (PreH36 : (0 <= second_value)) (PreH37 : (second_value <= 50000)) (PreH38 : (has_main = 1)) (PreH39 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH40 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH41 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH42 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH43 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full dp 61 3201 table )
  **  (IntArray2.full items 60 3 data )
|--
  EX (table_2: (@list (@list Z))) ,
  “ (1 <= budget) ”
  &&  “ (budget <= 32000) ”
  &&  “ (1 <= item_count) ”
  &&  “ (item_count <= 60) ”
  &&  “ (capacity = (budget ÷ 10 )) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 3200) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0)))) ”
  &&  “ forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0)) ”
  &&  “ (0 <= item) ”
  &&  “ (item < item_count) ”
  &&  “ (0 <= money) ”
  &&  “ (money <= capacity) ”
  &&  “ (0 <= (option_2 + 1 )) ”
  &&  “ ((option_2 + 1 ) <= 4) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= (150000 * (item + 1 ) )) ”
  &&  “ (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 )) ”
  &&  “ (0 <= main_cost) ”
  &&  “ (main_cost <= 1000) ”
  &&  “ (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) )) ”
  &&  “ (0 <= main_value) ”
  &&  “ (main_value <= 50000) ”
  &&  “ (0 <= first_cost) ”
  &&  “ (first_cost <= 3201) ”
  &&  “ (0 <= second_cost) ”
  &&  “ (second_cost <= 3201) ”
  &&  “ (0 <= first_value) ”
  &&  “ (first_value <= 50000) ”
  &&  “ (0 <= second_value) ”
  &&  “ (second_value <= 50000) ”
  &&  “ (has_main = 1) ”
  &&  “ ((Znth 2 (Znth item data inhabitant) 0) = 0) ”
  &&  “ (ShoppingAttachments data item item_count first_cost first_value second_cost second_value ) ”
  &&  “ (ShoppingGroupMaximum (Znth item table_2 inhabitant) money (option_2 + 1 ) main_cost main_value first_cost first_value second_cost second_value best ) ”
  &&  “ (ShoppingTable data table_2 item_count capacity (item + 1 ) money ) ”
  &&  “ forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table_2 inhabitant) 0)) /\ ((Znth m (Znth r table_2 inhabitant) 0) <= (150000 * r )))) ”
  &&  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table_2 )
) \/
(
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (((main_value + first_value ) + ((@Znth Z) ((money - (main_cost + first_cost ) )) ((Znth item table inhabitant)) (0)) ) <= best)) (PreH2 : ((main_cost + first_cost ) <= money)) (PreH3 : (option_2 <> 3)) (PreH4 : (option_2 <> 2)) (PreH5 : (option_2 = 1)) (PreH6 : (option_2 < 4)) (PreH7 : (1 <= budget)) (PreH8 : (budget <= 32000)) (PreH9 : (1 <= item_count)) (PreH10 : (item_count <= 60)) (PreH11 : (capacity = (budget ÷ 10 ))) (PreH12 : (0 <= capacity)) (PreH13 : (capacity <= 3200)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH15 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH16 : (0 <= item)) (PreH17 : (item < item_count)) (PreH18 : (0 <= money)) (PreH19 : (money <= capacity)) (PreH20 : (0 <= option_2)) (PreH21 : (option_2 <= 4)) (PreH22 : (0 <= best)) (PreH23 : (best <= (150000 * (item + 1 ) ))) (PreH24 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH25 : (0 <= main_cost)) (PreH26 : (main_cost <= 1000)) (PreH27 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH28 : (0 <= main_value)) (PreH29 : (main_value <= 50000)) (PreH30 : (0 <= first_cost)) (PreH31 : (first_cost <= 3201)) (PreH32 : (0 <= second_cost)) (PreH33 : (second_cost <= 3201)) (PreH34 : (0 <= first_value)) (PreH35 : (first_value <= 50000)) (PreH36 : (0 <= second_value)) (PreH37 : (second_value <= 50000)) (PreH38 : (has_main = 1)) (PreH39 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH40 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH41 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH42 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH43 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  TT && emp 
|--
  “ (ShoppingGroupMaximum (Znth item table inhabitant) money (1 + 1 ) main_cost main_value first_cost first_value second_cost second_value best ) ”
  &&  emp
).

Definition maximize_shopping_value_entail_wit_10_7_split_goal_1 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (((main_value + first_value ) + ((@Znth Z) ((money - (main_cost + first_cost ) )) ((Znth item table inhabitant)) (0)) ) <= best)) (PreH2 : ((main_cost + first_cost ) <= money)) (PreH3 : (option_2 <> 3)) (PreH4 : (option_2 <> 2)) (PreH5 : (option_2 = 1)) (PreH6 : (option_2 < 4)) (PreH7 : (1 <= budget)) (PreH8 : (budget <= 32000)) (PreH9 : (1 <= item_count)) (PreH10 : (item_count <= 60)) (PreH11 : (capacity = (budget ÷ 10 ))) (PreH12 : (0 <= capacity)) (PreH13 : (capacity <= 3200)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH15 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH16 : (0 <= item)) (PreH17 : (item < item_count)) (PreH18 : (0 <= money)) (PreH19 : (money <= capacity)) (PreH20 : (0 <= option_2)) (PreH21 : (option_2 <= 4)) (PreH22 : (0 <= best)) (PreH23 : (best <= (150000 * (item + 1 ) ))) (PreH24 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH25 : (0 <= main_cost)) (PreH26 : (main_cost <= 1000)) (PreH27 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH28 : (0 <= main_value)) (PreH29 : (main_value <= 50000)) (PreH30 : (0 <= first_cost)) (PreH31 : (first_cost <= 3201)) (PreH32 : (0 <= second_cost)) (PreH33 : (second_cost <= 3201)) (PreH34 : (0 <= first_value)) (PreH35 : (first_value <= 50000)) (PreH36 : (0 <= second_value)) (PreH37 : (second_value <= 50000)) (PreH38 : (has_main = 1)) (PreH39 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH40 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH41 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH42 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH43 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (ShoppingGroupMaximum (Znth item table inhabitant) money (1 + 1 ) main_cost main_value first_cost first_value second_cost second_value best )
.

Definition maximize_shopping_value_entail_wit_10_8 :=
(
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : ((main_value + ((@Znth Z) ((money - main_cost )) ((Znth item table inhabitant)) (0)) ) <= best)) (PreH2 : (main_cost <= money)) (PreH3 : (option_2 <> 3)) (PreH4 : (option_2 <> 2)) (PreH5 : (option_2 <> 3)) (PreH6 : (option_2 <> 1)) (PreH7 : (option_2 < 4)) (PreH8 : (1 <= budget)) (PreH9 : (budget <= 32000)) (PreH10 : (1 <= item_count)) (PreH11 : (item_count <= 60)) (PreH12 : (capacity = (budget ÷ 10 ))) (PreH13 : (0 <= capacity)) (PreH14 : (capacity <= 3200)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH16 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH17 : (0 <= item)) (PreH18 : (item < item_count)) (PreH19 : (0 <= money)) (PreH20 : (money <= capacity)) (PreH21 : (0 <= option_2)) (PreH22 : (option_2 <= 4)) (PreH23 : (0 <= best)) (PreH24 : (best <= (150000 * (item + 1 ) ))) (PreH25 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH26 : (0 <= main_cost)) (PreH27 : (main_cost <= 1000)) (PreH28 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH29 : (0 <= main_value)) (PreH30 : (main_value <= 50000)) (PreH31 : (0 <= first_cost)) (PreH32 : (first_cost <= 3201)) (PreH33 : (0 <= second_cost)) (PreH34 : (second_cost <= 3201)) (PreH35 : (0 <= first_value)) (PreH36 : (first_value <= 50000)) (PreH37 : (0 <= second_value)) (PreH38 : (second_value <= 50000)) (PreH39 : (has_main = 1)) (PreH40 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH41 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH42 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH43 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH44 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full dp 61 3201 table )
  **  (IntArray2.full items 60 3 data )
|--
  EX (table_2: (@list (@list Z))) ,
  “ (1 <= budget) ”
  &&  “ (budget <= 32000) ”
  &&  “ (1 <= item_count) ”
  &&  “ (item_count <= 60) ”
  &&  “ (capacity = (budget ÷ 10 )) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 3200) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0)))) ”
  &&  “ forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0)) ”
  &&  “ (0 <= item) ”
  &&  “ (item < item_count) ”
  &&  “ (0 <= money) ”
  &&  “ (money <= capacity) ”
  &&  “ (0 <= (option_2 + 1 )) ”
  &&  “ ((option_2 + 1 ) <= 4) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= (150000 * (item + 1 ) )) ”
  &&  “ (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 )) ”
  &&  “ (0 <= main_cost) ”
  &&  “ (main_cost <= 1000) ”
  &&  “ (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) )) ”
  &&  “ (0 <= main_value) ”
  &&  “ (main_value <= 50000) ”
  &&  “ (0 <= first_cost) ”
  &&  “ (first_cost <= 3201) ”
  &&  “ (0 <= second_cost) ”
  &&  “ (second_cost <= 3201) ”
  &&  “ (0 <= first_value) ”
  &&  “ (first_value <= 50000) ”
  &&  “ (0 <= second_value) ”
  &&  “ (second_value <= 50000) ”
  &&  “ (has_main = 1) ”
  &&  “ ((Znth 2 (Znth item data inhabitant) 0) = 0) ”
  &&  “ (ShoppingAttachments data item item_count first_cost first_value second_cost second_value ) ”
  &&  “ (ShoppingGroupMaximum (Znth item table_2 inhabitant) money (option_2 + 1 ) main_cost main_value first_cost first_value second_cost second_value best ) ”
  &&  “ (ShoppingTable data table_2 item_count capacity (item + 1 ) money ) ”
  &&  “ forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table_2 inhabitant) 0)) /\ ((Znth m (Znth r table_2 inhabitant) 0) <= (150000 * r )))) ”
  &&  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table_2 )
) \/
(
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : ((main_value + ((@Znth Z) ((money - main_cost )) ((Znth item table inhabitant)) (0)) ) <= best)) (PreH2 : (main_cost <= money)) (PreH3 : (option_2 <> 3)) (PreH4 : (option_2 <> 2)) (PreH5 : (option_2 <> 3)) (PreH6 : (option_2 <> 1)) (PreH7 : (option_2 < 4)) (PreH8 : (1 <= budget)) (PreH9 : (budget <= 32000)) (PreH10 : (1 <= item_count)) (PreH11 : (item_count <= 60)) (PreH12 : (capacity = (budget ÷ 10 ))) (PreH13 : (0 <= capacity)) (PreH14 : (capacity <= 3200)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH16 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH17 : (0 <= item)) (PreH18 : (item < item_count)) (PreH19 : (0 <= money)) (PreH20 : (money <= capacity)) (PreH21 : (0 <= option_2)) (PreH22 : (option_2 <= 4)) (PreH23 : (0 <= best)) (PreH24 : (best <= (150000 * (item + 1 ) ))) (PreH25 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH26 : (0 <= main_cost)) (PreH27 : (main_cost <= 1000)) (PreH28 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH29 : (0 <= main_value)) (PreH30 : (main_value <= 50000)) (PreH31 : (0 <= first_cost)) (PreH32 : (first_cost <= 3201)) (PreH33 : (0 <= second_cost)) (PreH34 : (second_cost <= 3201)) (PreH35 : (0 <= first_value)) (PreH36 : (first_value <= 50000)) (PreH37 : (0 <= second_value)) (PreH38 : (second_value <= 50000)) (PreH39 : (has_main = 1)) (PreH40 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH41 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH42 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH43 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH44 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  TT && emp 
|--
  “ (ShoppingGroupMaximum (Znth item table inhabitant) money (option_2 + 1 ) main_cost main_value first_cost first_value second_cost second_value best ) ”
  &&  emp
).

Definition maximize_shopping_value_entail_wit_10_8_split_goal_1 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : ((main_value + ((@Znth Z) ((money - main_cost )) ((Znth item table inhabitant)) (0)) ) <= best)) (PreH2 : (main_cost <= money)) (PreH3 : (option_2 <> 3)) (PreH4 : (option_2 <> 2)) (PreH5 : (option_2 <> 3)) (PreH6 : (option_2 <> 1)) (PreH7 : (option_2 < 4)) (PreH8 : (1 <= budget)) (PreH9 : (budget <= 32000)) (PreH10 : (1 <= item_count)) (PreH11 : (item_count <= 60)) (PreH12 : (capacity = (budget ÷ 10 ))) (PreH13 : (0 <= capacity)) (PreH14 : (capacity <= 3200)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH16 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH17 : (0 <= item)) (PreH18 : (item < item_count)) (PreH19 : (0 <= money)) (PreH20 : (money <= capacity)) (PreH21 : (0 <= option_2)) (PreH22 : (option_2 <= 4)) (PreH23 : (0 <= best)) (PreH24 : (best <= (150000 * (item + 1 ) ))) (PreH25 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH26 : (0 <= main_cost)) (PreH27 : (main_cost <= 1000)) (PreH28 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH29 : (0 <= main_value)) (PreH30 : (main_value <= 50000)) (PreH31 : (0 <= first_cost)) (PreH32 : (first_cost <= 3201)) (PreH33 : (0 <= second_cost)) (PreH34 : (second_cost <= 3201)) (PreH35 : (0 <= first_value)) (PreH36 : (first_value <= 50000)) (PreH37 : (0 <= second_value)) (PreH38 : (second_value <= 50000)) (PreH39 : (has_main = 1)) (PreH40 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH41 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH42 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH43 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH44 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (ShoppingGroupMaximum (Znth item table inhabitant) money (option_2 + 1 ) main_cost main_value first_cost first_value second_cost second_value best )
.

Definition maximize_shopping_value_entail_wit_10_9 :=
(
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : ((main_cost + second_cost ) > money)) (PreH2 : (option_2 = 2)) (PreH3 : (option_2 <> 3)) (PreH4 : (option_2 <> 1)) (PreH5 : (option_2 < 4)) (PreH6 : (1 <= budget)) (PreH7 : (budget <= 32000)) (PreH8 : (1 <= item_count)) (PreH9 : (item_count <= 60)) (PreH10 : (capacity = (budget ÷ 10 ))) (PreH11 : (0 <= capacity)) (PreH12 : (capacity <= 3200)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH14 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH15 : (0 <= item)) (PreH16 : (item < item_count)) (PreH17 : (0 <= money)) (PreH18 : (money <= capacity)) (PreH19 : (0 <= option_2)) (PreH20 : (option_2 <= 4)) (PreH21 : (0 <= best)) (PreH22 : (best <= (150000 * (item + 1 ) ))) (PreH23 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH24 : (0 <= main_cost)) (PreH25 : (main_cost <= 1000)) (PreH26 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH27 : (0 <= main_value)) (PreH28 : (main_value <= 50000)) (PreH29 : (0 <= first_cost)) (PreH30 : (first_cost <= 3201)) (PreH31 : (0 <= second_cost)) (PreH32 : (second_cost <= 3201)) (PreH33 : (0 <= first_value)) (PreH34 : (first_value <= 50000)) (PreH35 : (0 <= second_value)) (PreH36 : (second_value <= 50000)) (PreH37 : (has_main = 1)) (PreH38 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH39 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH40 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH41 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH42 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  EX (table_2: (@list (@list Z))) ,
  “ (1 <= budget) ”
  &&  “ (budget <= 32000) ”
  &&  “ (1 <= item_count) ”
  &&  “ (item_count <= 60) ”
  &&  “ (capacity = (budget ÷ 10 )) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 3200) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0)))) ”
  &&  “ forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0)) ”
  &&  “ (0 <= item) ”
  &&  “ (item < item_count) ”
  &&  “ (0 <= money) ”
  &&  “ (money <= capacity) ”
  &&  “ (0 <= (option_2 + 1 )) ”
  &&  “ ((option_2 + 1 ) <= 4) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= (150000 * (item + 1 ) )) ”
  &&  “ (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 )) ”
  &&  “ (0 <= main_cost) ”
  &&  “ (main_cost <= 1000) ”
  &&  “ (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) )) ”
  &&  “ (0 <= main_value) ”
  &&  “ (main_value <= 50000) ”
  &&  “ (0 <= first_cost) ”
  &&  “ (first_cost <= 3201) ”
  &&  “ (0 <= second_cost) ”
  &&  “ (second_cost <= 3201) ”
  &&  “ (0 <= first_value) ”
  &&  “ (first_value <= 50000) ”
  &&  “ (0 <= second_value) ”
  &&  “ (second_value <= 50000) ”
  &&  “ (has_main = 1) ”
  &&  “ ((Znth 2 (Znth item data inhabitant) 0) = 0) ”
  &&  “ (ShoppingAttachments data item item_count first_cost first_value second_cost second_value ) ”
  &&  “ (ShoppingGroupMaximum (Znth item table_2 inhabitant) money (option_2 + 1 ) main_cost main_value first_cost first_value second_cost second_value best ) ”
  &&  “ (ShoppingTable data table_2 item_count capacity (item + 1 ) money ) ”
  &&  “ forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table_2 inhabitant) 0)) /\ ((Znth m (Znth r table_2 inhabitant) 0) <= (150000 * r )))) ”
  &&  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table_2 )
) \/
(
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : ((main_cost + second_cost ) > money)) (PreH2 : (option_2 = 2)) (PreH3 : (option_2 <> 3)) (PreH4 : (option_2 <> 1)) (PreH5 : (option_2 < 4)) (PreH6 : (1 <= budget)) (PreH7 : (budget <= 32000)) (PreH8 : (1 <= item_count)) (PreH9 : (item_count <= 60)) (PreH10 : (capacity = (budget ÷ 10 ))) (PreH11 : (0 <= capacity)) (PreH12 : (capacity <= 3200)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH14 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH15 : (0 <= item)) (PreH16 : (item < item_count)) (PreH17 : (0 <= money)) (PreH18 : (money <= capacity)) (PreH19 : (0 <= option_2)) (PreH20 : (option_2 <= 4)) (PreH21 : (0 <= best)) (PreH22 : (best <= (150000 * (item + 1 ) ))) (PreH23 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH24 : (0 <= main_cost)) (PreH25 : (main_cost <= 1000)) (PreH26 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH27 : (0 <= main_value)) (PreH28 : (main_value <= 50000)) (PreH29 : (0 <= first_cost)) (PreH30 : (first_cost <= 3201)) (PreH31 : (0 <= second_cost)) (PreH32 : (second_cost <= 3201)) (PreH33 : (0 <= first_value)) (PreH34 : (first_value <= 50000)) (PreH35 : (0 <= second_value)) (PreH36 : (second_value <= 50000)) (PreH37 : (has_main = 1)) (PreH38 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH39 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH40 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH41 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH42 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  TT && emp 
|--
  “ (ShoppingGroupMaximum (Znth item table inhabitant) money (2 + 1 ) main_cost main_value first_cost first_value second_cost second_value best ) ”
  &&  emp
).

Definition maximize_shopping_value_entail_wit_10_9_split_goal_1 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : ((main_cost + second_cost ) > money)) (PreH2 : (option_2 = 2)) (PreH3 : (option_2 <> 3)) (PreH4 : (option_2 <> 1)) (PreH5 : (option_2 < 4)) (PreH6 : (1 <= budget)) (PreH7 : (budget <= 32000)) (PreH8 : (1 <= item_count)) (PreH9 : (item_count <= 60)) (PreH10 : (capacity = (budget ÷ 10 ))) (PreH11 : (0 <= capacity)) (PreH12 : (capacity <= 3200)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH14 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH15 : (0 <= item)) (PreH16 : (item < item_count)) (PreH17 : (0 <= money)) (PreH18 : (money <= capacity)) (PreH19 : (0 <= option_2)) (PreH20 : (option_2 <= 4)) (PreH21 : (0 <= best)) (PreH22 : (best <= (150000 * (item + 1 ) ))) (PreH23 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH24 : (0 <= main_cost)) (PreH25 : (main_cost <= 1000)) (PreH26 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH27 : (0 <= main_value)) (PreH28 : (main_value <= 50000)) (PreH29 : (0 <= first_cost)) (PreH30 : (first_cost <= 3201)) (PreH31 : (0 <= second_cost)) (PreH32 : (second_cost <= 3201)) (PreH33 : (0 <= first_value)) (PreH34 : (first_value <= 50000)) (PreH35 : (0 <= second_value)) (PreH36 : (second_value <= 50000)) (PreH37 : (has_main = 1)) (PreH38 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH39 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH40 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH41 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH42 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (ShoppingGroupMaximum (Znth item table inhabitant) money (2 + 1 ) main_cost main_value first_cost first_value second_cost second_value best )
.

Definition maximize_shopping_value_entail_wit_10_10 :=
(
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (((main_cost + first_cost ) + second_cost ) > money)) (PreH2 : (option_2 = 3)) (PreH3 : (option_2 <> 2)) (PreH4 : (option_2 = 3)) (PreH5 : (option_2 <> 1)) (PreH6 : (option_2 < 4)) (PreH7 : (1 <= budget)) (PreH8 : (budget <= 32000)) (PreH9 : (1 <= item_count)) (PreH10 : (item_count <= 60)) (PreH11 : (capacity = (budget ÷ 10 ))) (PreH12 : (0 <= capacity)) (PreH13 : (capacity <= 3200)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH15 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH16 : (0 <= item)) (PreH17 : (item < item_count)) (PreH18 : (0 <= money)) (PreH19 : (money <= capacity)) (PreH20 : (0 <= option_2)) (PreH21 : (option_2 <= 4)) (PreH22 : (0 <= best)) (PreH23 : (best <= (150000 * (item + 1 ) ))) (PreH24 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH25 : (0 <= main_cost)) (PreH26 : (main_cost <= 1000)) (PreH27 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH28 : (0 <= main_value)) (PreH29 : (main_value <= 50000)) (PreH30 : (0 <= first_cost)) (PreH31 : (first_cost <= 3201)) (PreH32 : (0 <= second_cost)) (PreH33 : (second_cost <= 3201)) (PreH34 : (0 <= first_value)) (PreH35 : (first_value <= 50000)) (PreH36 : (0 <= second_value)) (PreH37 : (second_value <= 50000)) (PreH38 : (has_main = 1)) (PreH39 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH40 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH41 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH42 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH43 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  EX (table_2: (@list (@list Z))) ,
  “ (1 <= budget) ”
  &&  “ (budget <= 32000) ”
  &&  “ (1 <= item_count) ”
  &&  “ (item_count <= 60) ”
  &&  “ (capacity = (budget ÷ 10 )) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 3200) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0)))) ”
  &&  “ forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0)) ”
  &&  “ (0 <= item) ”
  &&  “ (item < item_count) ”
  &&  “ (0 <= money) ”
  &&  “ (money <= capacity) ”
  &&  “ (0 <= (option_2 + 1 )) ”
  &&  “ ((option_2 + 1 ) <= 4) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= (150000 * (item + 1 ) )) ”
  &&  “ (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 )) ”
  &&  “ (0 <= main_cost) ”
  &&  “ (main_cost <= 1000) ”
  &&  “ (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) )) ”
  &&  “ (0 <= main_value) ”
  &&  “ (main_value <= 50000) ”
  &&  “ (0 <= first_cost) ”
  &&  “ (first_cost <= 3201) ”
  &&  “ (0 <= second_cost) ”
  &&  “ (second_cost <= 3201) ”
  &&  “ (0 <= first_value) ”
  &&  “ (first_value <= 50000) ”
  &&  “ (0 <= second_value) ”
  &&  “ (second_value <= 50000) ”
  &&  “ (has_main = 1) ”
  &&  “ ((Znth 2 (Znth item data inhabitant) 0) = 0) ”
  &&  “ (ShoppingAttachments data item item_count first_cost first_value second_cost second_value ) ”
  &&  “ (ShoppingGroupMaximum (Znth item table_2 inhabitant) money (option_2 + 1 ) main_cost main_value first_cost first_value second_cost second_value best ) ”
  &&  “ (ShoppingTable data table_2 item_count capacity (item + 1 ) money ) ”
  &&  “ forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table_2 inhabitant) 0)) /\ ((Znth m (Znth r table_2 inhabitant) 0) <= (150000 * r )))) ”
  &&  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table_2 )
) \/
(
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (((main_cost + first_cost ) + second_cost ) > money)) (PreH2 : (option_2 = 3)) (PreH3 : (option_2 <> 2)) (PreH4 : (option_2 = 3)) (PreH5 : (option_2 <> 1)) (PreH6 : (option_2 < 4)) (PreH7 : (1 <= budget)) (PreH8 : (budget <= 32000)) (PreH9 : (1 <= item_count)) (PreH10 : (item_count <= 60)) (PreH11 : (capacity = (budget ÷ 10 ))) (PreH12 : (0 <= capacity)) (PreH13 : (capacity <= 3200)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH15 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH16 : (0 <= item)) (PreH17 : (item < item_count)) (PreH18 : (0 <= money)) (PreH19 : (money <= capacity)) (PreH20 : (0 <= option_2)) (PreH21 : (option_2 <= 4)) (PreH22 : (0 <= best)) (PreH23 : (best <= (150000 * (item + 1 ) ))) (PreH24 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH25 : (0 <= main_cost)) (PreH26 : (main_cost <= 1000)) (PreH27 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH28 : (0 <= main_value)) (PreH29 : (main_value <= 50000)) (PreH30 : (0 <= first_cost)) (PreH31 : (first_cost <= 3201)) (PreH32 : (0 <= second_cost)) (PreH33 : (second_cost <= 3201)) (PreH34 : (0 <= first_value)) (PreH35 : (first_value <= 50000)) (PreH36 : (0 <= second_value)) (PreH37 : (second_value <= 50000)) (PreH38 : (has_main = 1)) (PreH39 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH40 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH41 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH42 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH43 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  TT && emp 
|--
  “ (ShoppingGroupMaximum (Znth item table inhabitant) money (3 + 1 ) main_cost main_value first_cost first_value second_cost second_value best ) ”
  &&  emp
).

Definition maximize_shopping_value_entail_wit_10_10_split_goal_1 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (((main_cost + first_cost ) + second_cost ) > money)) (PreH2 : (option_2 = 3)) (PreH3 : (option_2 <> 2)) (PreH4 : (option_2 = 3)) (PreH5 : (option_2 <> 1)) (PreH6 : (option_2 < 4)) (PreH7 : (1 <= budget)) (PreH8 : (budget <= 32000)) (PreH9 : (1 <= item_count)) (PreH10 : (item_count <= 60)) (PreH11 : (capacity = (budget ÷ 10 ))) (PreH12 : (0 <= capacity)) (PreH13 : (capacity <= 3200)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH15 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH16 : (0 <= item)) (PreH17 : (item < item_count)) (PreH18 : (0 <= money)) (PreH19 : (money <= capacity)) (PreH20 : (0 <= option_2)) (PreH21 : (option_2 <= 4)) (PreH22 : (0 <= best)) (PreH23 : (best <= (150000 * (item + 1 ) ))) (PreH24 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH25 : (0 <= main_cost)) (PreH26 : (main_cost <= 1000)) (PreH27 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH28 : (0 <= main_value)) (PreH29 : (main_value <= 50000)) (PreH30 : (0 <= first_cost)) (PreH31 : (first_cost <= 3201)) (PreH32 : (0 <= second_cost)) (PreH33 : (second_cost <= 3201)) (PreH34 : (0 <= first_value)) (PreH35 : (first_value <= 50000)) (PreH36 : (0 <= second_value)) (PreH37 : (second_value <= 50000)) (PreH38 : (has_main = 1)) (PreH39 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH40 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH41 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH42 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH43 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (ShoppingGroupMaximum (Znth item table inhabitant) money (3 + 1 ) main_cost main_value first_cost first_value second_cost second_value best )
.

Definition maximize_shopping_value_entail_wit_10_11 :=
(
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : ((main_cost + first_cost ) > money)) (PreH2 : (option_2 <> 3)) (PreH3 : (option_2 <> 2)) (PreH4 : (option_2 = 1)) (PreH5 : (option_2 < 4)) (PreH6 : (1 <= budget)) (PreH7 : (budget <= 32000)) (PreH8 : (1 <= item_count)) (PreH9 : (item_count <= 60)) (PreH10 : (capacity = (budget ÷ 10 ))) (PreH11 : (0 <= capacity)) (PreH12 : (capacity <= 3200)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH14 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH15 : (0 <= item)) (PreH16 : (item < item_count)) (PreH17 : (0 <= money)) (PreH18 : (money <= capacity)) (PreH19 : (0 <= option_2)) (PreH20 : (option_2 <= 4)) (PreH21 : (0 <= best)) (PreH22 : (best <= (150000 * (item + 1 ) ))) (PreH23 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH24 : (0 <= main_cost)) (PreH25 : (main_cost <= 1000)) (PreH26 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH27 : (0 <= main_value)) (PreH28 : (main_value <= 50000)) (PreH29 : (0 <= first_cost)) (PreH30 : (first_cost <= 3201)) (PreH31 : (0 <= second_cost)) (PreH32 : (second_cost <= 3201)) (PreH33 : (0 <= first_value)) (PreH34 : (first_value <= 50000)) (PreH35 : (0 <= second_value)) (PreH36 : (second_value <= 50000)) (PreH37 : (has_main = 1)) (PreH38 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH39 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH40 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH41 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH42 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  EX (table_2: (@list (@list Z))) ,
  “ (1 <= budget) ”
  &&  “ (budget <= 32000) ”
  &&  “ (1 <= item_count) ”
  &&  “ (item_count <= 60) ”
  &&  “ (capacity = (budget ÷ 10 )) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 3200) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0)))) ”
  &&  “ forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0)) ”
  &&  “ (0 <= item) ”
  &&  “ (item < item_count) ”
  &&  “ (0 <= money) ”
  &&  “ (money <= capacity) ”
  &&  “ (0 <= (option_2 + 1 )) ”
  &&  “ ((option_2 + 1 ) <= 4) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= (150000 * (item + 1 ) )) ”
  &&  “ (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 )) ”
  &&  “ (0 <= main_cost) ”
  &&  “ (main_cost <= 1000) ”
  &&  “ (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) )) ”
  &&  “ (0 <= main_value) ”
  &&  “ (main_value <= 50000) ”
  &&  “ (0 <= first_cost) ”
  &&  “ (first_cost <= 3201) ”
  &&  “ (0 <= second_cost) ”
  &&  “ (second_cost <= 3201) ”
  &&  “ (0 <= first_value) ”
  &&  “ (first_value <= 50000) ”
  &&  “ (0 <= second_value) ”
  &&  “ (second_value <= 50000) ”
  &&  “ (has_main = 1) ”
  &&  “ ((Znth 2 (Znth item data inhabitant) 0) = 0) ”
  &&  “ (ShoppingAttachments data item item_count first_cost first_value second_cost second_value ) ”
  &&  “ (ShoppingGroupMaximum (Znth item table_2 inhabitant) money (option_2 + 1 ) main_cost main_value first_cost first_value second_cost second_value best ) ”
  &&  “ (ShoppingTable data table_2 item_count capacity (item + 1 ) money ) ”
  &&  “ forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table_2 inhabitant) 0)) /\ ((Znth m (Znth r table_2 inhabitant) 0) <= (150000 * r )))) ”
  &&  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table_2 )
) \/
(
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : ((main_cost + first_cost ) > money)) (PreH2 : (option_2 <> 3)) (PreH3 : (option_2 <> 2)) (PreH4 : (option_2 = 1)) (PreH5 : (option_2 < 4)) (PreH6 : (1 <= budget)) (PreH7 : (budget <= 32000)) (PreH8 : (1 <= item_count)) (PreH9 : (item_count <= 60)) (PreH10 : (capacity = (budget ÷ 10 ))) (PreH11 : (0 <= capacity)) (PreH12 : (capacity <= 3200)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH14 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH15 : (0 <= item)) (PreH16 : (item < item_count)) (PreH17 : (0 <= money)) (PreH18 : (money <= capacity)) (PreH19 : (0 <= option_2)) (PreH20 : (option_2 <= 4)) (PreH21 : (0 <= best)) (PreH22 : (best <= (150000 * (item + 1 ) ))) (PreH23 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH24 : (0 <= main_cost)) (PreH25 : (main_cost <= 1000)) (PreH26 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH27 : (0 <= main_value)) (PreH28 : (main_value <= 50000)) (PreH29 : (0 <= first_cost)) (PreH30 : (first_cost <= 3201)) (PreH31 : (0 <= second_cost)) (PreH32 : (second_cost <= 3201)) (PreH33 : (0 <= first_value)) (PreH34 : (first_value <= 50000)) (PreH35 : (0 <= second_value)) (PreH36 : (second_value <= 50000)) (PreH37 : (has_main = 1)) (PreH38 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH39 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH40 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH41 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH42 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  TT && emp 
|--
  “ (ShoppingGroupMaximum (Znth item table inhabitant) money (1 + 1 ) main_cost main_value first_cost first_value second_cost second_value best ) ”
  &&  emp
).

Definition maximize_shopping_value_entail_wit_10_11_split_goal_1 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : ((main_cost + first_cost ) > money)) (PreH2 : (option_2 <> 3)) (PreH3 : (option_2 <> 2)) (PreH4 : (option_2 = 1)) (PreH5 : (option_2 < 4)) (PreH6 : (1 <= budget)) (PreH7 : (budget <= 32000)) (PreH8 : (1 <= item_count)) (PreH9 : (item_count <= 60)) (PreH10 : (capacity = (budget ÷ 10 ))) (PreH11 : (0 <= capacity)) (PreH12 : (capacity <= 3200)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH14 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH15 : (0 <= item)) (PreH16 : (item < item_count)) (PreH17 : (0 <= money)) (PreH18 : (money <= capacity)) (PreH19 : (0 <= option_2)) (PreH20 : (option_2 <= 4)) (PreH21 : (0 <= best)) (PreH22 : (best <= (150000 * (item + 1 ) ))) (PreH23 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH24 : (0 <= main_cost)) (PreH25 : (main_cost <= 1000)) (PreH26 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH27 : (0 <= main_value)) (PreH28 : (main_value <= 50000)) (PreH29 : (0 <= first_cost)) (PreH30 : (first_cost <= 3201)) (PreH31 : (0 <= second_cost)) (PreH32 : (second_cost <= 3201)) (PreH33 : (0 <= first_value)) (PreH34 : (first_value <= 50000)) (PreH35 : (0 <= second_value)) (PreH36 : (second_value <= 50000)) (PreH37 : (has_main = 1)) (PreH38 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH39 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH40 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH41 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH42 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (ShoppingGroupMaximum (Znth item table inhabitant) money (1 + 1 ) main_cost main_value first_cost first_value second_cost second_value best )
.

Definition maximize_shopping_value_entail_wit_10_12 :=
(
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (main_cost > money)) (PreH2 : (option_2 <> 3)) (PreH3 : (option_2 <> 2)) (PreH4 : (option_2 <> 3)) (PreH5 : (option_2 <> 1)) (PreH6 : (option_2 < 4)) (PreH7 : (1 <= budget)) (PreH8 : (budget <= 32000)) (PreH9 : (1 <= item_count)) (PreH10 : (item_count <= 60)) (PreH11 : (capacity = (budget ÷ 10 ))) (PreH12 : (0 <= capacity)) (PreH13 : (capacity <= 3200)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH15 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH16 : (0 <= item)) (PreH17 : (item < item_count)) (PreH18 : (0 <= money)) (PreH19 : (money <= capacity)) (PreH20 : (0 <= option_2)) (PreH21 : (option_2 <= 4)) (PreH22 : (0 <= best)) (PreH23 : (best <= (150000 * (item + 1 ) ))) (PreH24 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH25 : (0 <= main_cost)) (PreH26 : (main_cost <= 1000)) (PreH27 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH28 : (0 <= main_value)) (PreH29 : (main_value <= 50000)) (PreH30 : (0 <= first_cost)) (PreH31 : (first_cost <= 3201)) (PreH32 : (0 <= second_cost)) (PreH33 : (second_cost <= 3201)) (PreH34 : (0 <= first_value)) (PreH35 : (first_value <= 50000)) (PreH36 : (0 <= second_value)) (PreH37 : (second_value <= 50000)) (PreH38 : (has_main = 1)) (PreH39 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH40 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH41 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH42 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH43 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  EX (table_2: (@list (@list Z))) ,
  “ (1 <= budget) ”
  &&  “ (budget <= 32000) ”
  &&  “ (1 <= item_count) ”
  &&  “ (item_count <= 60) ”
  &&  “ (capacity = (budget ÷ 10 )) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 3200) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0)))) ”
  &&  “ forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0)) ”
  &&  “ (0 <= item) ”
  &&  “ (item < item_count) ”
  &&  “ (0 <= money) ”
  &&  “ (money <= capacity) ”
  &&  “ (0 <= (option_2 + 1 )) ”
  &&  “ ((option_2 + 1 ) <= 4) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= (150000 * (item + 1 ) )) ”
  &&  “ (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 )) ”
  &&  “ (0 <= main_cost) ”
  &&  “ (main_cost <= 1000) ”
  &&  “ (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) )) ”
  &&  “ (0 <= main_value) ”
  &&  “ (main_value <= 50000) ”
  &&  “ (0 <= first_cost) ”
  &&  “ (first_cost <= 3201) ”
  &&  “ (0 <= second_cost) ”
  &&  “ (second_cost <= 3201) ”
  &&  “ (0 <= first_value) ”
  &&  “ (first_value <= 50000) ”
  &&  “ (0 <= second_value) ”
  &&  “ (second_value <= 50000) ”
  &&  “ (has_main = 1) ”
  &&  “ ((Znth 2 (Znth item data inhabitant) 0) = 0) ”
  &&  “ (ShoppingAttachments data item item_count first_cost first_value second_cost second_value ) ”
  &&  “ (ShoppingGroupMaximum (Znth item table_2 inhabitant) money (option_2 + 1 ) main_cost main_value first_cost first_value second_cost second_value best ) ”
  &&  “ (ShoppingTable data table_2 item_count capacity (item + 1 ) money ) ”
  &&  “ forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table_2 inhabitant) 0)) /\ ((Znth m (Znth r table_2 inhabitant) 0) <= (150000 * r )))) ”
  &&  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table_2 )
) \/
(
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (main_cost > money)) (PreH2 : (option_2 <> 3)) (PreH3 : (option_2 <> 2)) (PreH4 : (option_2 <> 3)) (PreH5 : (option_2 <> 1)) (PreH6 : (option_2 < 4)) (PreH7 : (1 <= budget)) (PreH8 : (budget <= 32000)) (PreH9 : (1 <= item_count)) (PreH10 : (item_count <= 60)) (PreH11 : (capacity = (budget ÷ 10 ))) (PreH12 : (0 <= capacity)) (PreH13 : (capacity <= 3200)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH15 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH16 : (0 <= item)) (PreH17 : (item < item_count)) (PreH18 : (0 <= money)) (PreH19 : (money <= capacity)) (PreH20 : (0 <= option_2)) (PreH21 : (option_2 <= 4)) (PreH22 : (0 <= best)) (PreH23 : (best <= (150000 * (item + 1 ) ))) (PreH24 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH25 : (0 <= main_cost)) (PreH26 : (main_cost <= 1000)) (PreH27 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH28 : (0 <= main_value)) (PreH29 : (main_value <= 50000)) (PreH30 : (0 <= first_cost)) (PreH31 : (first_cost <= 3201)) (PreH32 : (0 <= second_cost)) (PreH33 : (second_cost <= 3201)) (PreH34 : (0 <= first_value)) (PreH35 : (first_value <= 50000)) (PreH36 : (0 <= second_value)) (PreH37 : (second_value <= 50000)) (PreH38 : (has_main = 1)) (PreH39 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH40 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH41 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH42 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH43 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  TT && emp 
|--
  “ (ShoppingGroupMaximum (Znth item table inhabitant) money (option_2 + 1 ) main_cost main_value first_cost first_value second_cost second_value best ) ”
  &&  emp
).

Definition maximize_shopping_value_entail_wit_10_12_split_goal_1 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (main_cost > money)) (PreH2 : (option_2 <> 3)) (PreH3 : (option_2 <> 2)) (PreH4 : (option_2 <> 3)) (PreH5 : (option_2 <> 1)) (PreH6 : (option_2 < 4)) (PreH7 : (1 <= budget)) (PreH8 : (budget <= 32000)) (PreH9 : (1 <= item_count)) (PreH10 : (item_count <= 60)) (PreH11 : (capacity = (budget ÷ 10 ))) (PreH12 : (0 <= capacity)) (PreH13 : (capacity <= 3200)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH15 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH16 : (0 <= item)) (PreH17 : (item < item_count)) (PreH18 : (0 <= money)) (PreH19 : (money <= capacity)) (PreH20 : (0 <= option_2)) (PreH21 : (option_2 <= 4)) (PreH22 : (0 <= best)) (PreH23 : (best <= (150000 * (item + 1 ) ))) (PreH24 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH25 : (0 <= main_cost)) (PreH26 : (main_cost <= 1000)) (PreH27 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH28 : (0 <= main_value)) (PreH29 : (main_value <= 50000)) (PreH30 : (0 <= first_cost)) (PreH31 : (first_cost <= 3201)) (PreH32 : (0 <= second_cost)) (PreH33 : (second_cost <= 3201)) (PreH34 : (0 <= first_value)) (PreH35 : (first_value <= 50000)) (PreH36 : (0 <= second_value)) (PreH37 : (second_value <= 50000)) (PreH38 : (has_main = 1)) (PreH39 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH40 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH41 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH42 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH43 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (ShoppingGroupMaximum (Znth item table inhabitant) money (option_2 + 1 ) main_cost main_value first_cost first_value second_cost second_value best )
.

Definition maximize_shopping_value_entail_wit_11_1 :=
(
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (option_2 >= 4)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item < item_count)) (PreH13 : (0 <= money)) (PreH14 : (money <= capacity)) (PreH15 : (0 <= option_2)) (PreH16 : (option_2 <= 4)) (PreH17 : (0 <= best)) (PreH18 : (best <= (150000 * (item + 1 ) ))) (PreH19 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH20 : (0 <= main_cost)) (PreH21 : (main_cost <= 1000)) (PreH22 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH23 : (0 <= main_value)) (PreH24 : (main_value <= 50000)) (PreH25 : (0 <= first_cost)) (PreH26 : (first_cost <= 3201)) (PreH27 : (0 <= second_cost)) (PreH28 : (second_cost <= 3201)) (PreH29 : (0 <= first_value)) (PreH30 : (first_value <= 50000)) (PreH31 : (0 <= second_value)) (PreH32 : (second_value <= 50000)) (PreH33 : (has_main = 1)) (PreH34 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH35 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH36 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH37 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH38 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full dp 61 3201 ((@replace_Znth (@list Z)) ((item + 1 )) (((@replace_Znth Z) (money) (best) ((Znth (item + 1 ) table inhabitant)))) (table)) )
  **  (IntArray2.full items 60 3 data )
|--
  EX (table_2: (@list (@list Z))) ,
  “ (1 <= budget) ”
  &&  “ (budget <= 32000) ”
  &&  “ (1 <= item_count) ”
  &&  “ (item_count <= 60) ”
  &&  “ (capacity = (budget ÷ 10 )) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 3200) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0)))) ”
  &&  “ forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0)) ”
  &&  “ (0 <= item) ”
  &&  “ (item < item_count) ”
  &&  “ (0 <= (money + 1 )) ”
  &&  “ ((money + 1 ) <= (capacity + 1 )) ”
  &&  “ (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 )) ”
  &&  “ (0 <= main_cost) ”
  &&  “ (main_cost <= 1000) ”
  &&  “ (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) )) ”
  &&  “ (0 <= main_value) ”
  &&  “ (main_value <= 50000) ”
  &&  “ (0 <= first_cost) ”
  &&  “ (first_cost <= 3201) ”
  &&  “ (0 <= second_cost) ”
  &&  “ (second_cost <= 3201) ”
  &&  “ (0 <= first_value) ”
  &&  “ (first_value <= 50000) ”
  &&  “ (0 <= second_value) ”
  &&  “ (second_value <= 50000) ”
  &&  “ (has_main = 1) ”
  &&  “ ((Znth 2 (Znth item data inhabitant) 0) = 0) ”
  &&  “ (ShoppingAttachments data item item_count first_cost first_value second_cost second_value ) ”
  &&  “ (ShoppingTable data table_2 item_count capacity (item + 1 ) (money + 1 ) ) ”
  &&  “ forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < (money + 1 )))) -> ((0 <= (Znth m (Znth r table_2 inhabitant) 0)) /\ ((Znth m (Znth r table_2 inhabitant) 0) <= (150000 * r )))) ”
  &&  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table_2 )
) \/
(
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (option_2 >= 4)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item < item_count)) (PreH13 : (0 <= money)) (PreH14 : (money <= capacity)) (PreH15 : (0 <= option_2)) (PreH16 : (option_2 <= 4)) (PreH17 : (0 <= best)) (PreH18 : (best <= (150000 * (item + 1 ) ))) (PreH19 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH20 : (0 <= main_cost)) (PreH21 : (main_cost <= 1000)) (PreH22 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH23 : (0 <= main_value)) (PreH24 : (main_value <= 50000)) (PreH25 : (0 <= first_cost)) (PreH26 : (first_cost <= 3201)) (PreH27 : (0 <= second_cost)) (PreH28 : (second_cost <= 3201)) (PreH29 : (0 <= first_value)) (PreH30 : (first_value <= 50000)) (PreH31 : (0 <= second_value)) (PreH32 : (second_value <= 50000)) (PreH33 : (has_main = 1)) (PreH34 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH35 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH36 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH37 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH38 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  TT && emp 
|--
  “ forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < (money + 1 )))) -> ((0 <= (Znth m (Znth r ((@replace_Znth (@list Z)) ((item + 1 )) (((@replace_Znth Z) (money) (best) ((Znth (item + 1 ) table inhabitant)))) (table)) inhabitant) 0)) /\ ((Znth m (Znth r ((@replace_Znth (@list Z)) ((item + 1 )) (((@replace_Znth Z) (money) (best) ((Znth (item + 1 ) table inhabitant)))) (table)) inhabitant) 0) <= (150000 * r )))) ”
  &&  “ (ShoppingTable data ((@replace_Znth (@list Z)) ((item + 1 )) (((@replace_Znth Z) (money) (best) ((Znth (item + 1 ) table inhabitant)))) (table)) item_count (budget ÷ 10 ) (item + 1 ) (money + 1 ) ) ”
  &&  emp
).

Definition maximize_shopping_value_entail_wit_11_1_split_goal_1 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (option_2 >= 4)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item < item_count)) (PreH13 : (0 <= money)) (PreH14 : (money <= capacity)) (PreH15 : (0 <= option_2)) (PreH16 : (option_2 <= 4)) (PreH17 : (0 <= best)) (PreH18 : (best <= (150000 * (item + 1 ) ))) (PreH19 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH20 : (0 <= main_cost)) (PreH21 : (main_cost <= 1000)) (PreH22 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH23 : (0 <= main_value)) (PreH24 : (main_value <= 50000)) (PreH25 : (0 <= first_cost)) (PreH26 : (first_cost <= 3201)) (PreH27 : (0 <= second_cost)) (PreH28 : (second_cost <= 3201)) (PreH29 : (0 <= first_value)) (PreH30 : (first_value <= 50000)) (PreH31 : (0 <= second_value)) (PreH32 : (second_value <= 50000)) (PreH33 : (has_main = 1)) (PreH34 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH35 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH36 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH37 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH38 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < (money + 1 )))) -> ((0 <= (Znth m (Znth r ((@replace_Znth (@list Z)) ((item + 1 )) (((@replace_Znth Z) (money) (best) ((Znth (item + 1 ) table inhabitant)))) (table)) inhabitant) 0)) /\ ((Znth m (Znth r ((@replace_Znth (@list Z)) ((item + 1 )) (((@replace_Znth Z) (money) (best) ((Znth (item + 1 ) table inhabitant)))) (table)) inhabitant) 0) <= (150000 * r ))))
.

Definition maximize_shopping_value_entail_wit_11_1_split_goal_2 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (option_2 >= 4)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item < item_count)) (PreH13 : (0 <= money)) (PreH14 : (money <= capacity)) (PreH15 : (0 <= option_2)) (PreH16 : (option_2 <= 4)) (PreH17 : (0 <= best)) (PreH18 : (best <= (150000 * (item + 1 ) ))) (PreH19 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH20 : (0 <= main_cost)) (PreH21 : (main_cost <= 1000)) (PreH22 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH23 : (0 <= main_value)) (PreH24 : (main_value <= 50000)) (PreH25 : (0 <= first_cost)) (PreH26 : (first_cost <= 3201)) (PreH27 : (0 <= second_cost)) (PreH28 : (second_cost <= 3201)) (PreH29 : (0 <= first_value)) (PreH30 : (first_value <= 50000)) (PreH31 : (0 <= second_value)) (PreH32 : (second_value <= 50000)) (PreH33 : (has_main = 1)) (PreH34 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH35 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH36 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH37 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH38 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (ShoppingTable data ((@replace_Znth (@list Z)) ((item + 1 )) (((@replace_Znth Z) (money) (best) ((Znth (item + 1 ) table inhabitant)))) (table)) item_count (budget ÷ 10 ) (item + 1 ) (money + 1 ) )
.

Definition maximize_shopping_value_entail_wit_11_2 :=
(
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (money <= capacity)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item < item_count)) (PreH13 : (0 <= money)) (PreH14 : (money <= (capacity + 1 ))) (PreH15 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH16 : (0 <= main_cost)) (PreH17 : (main_cost <= 1000)) (PreH18 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH19 : (0 <= main_value)) (PreH20 : (main_value <= 50000)) (PreH21 : (0 <= first_cost)) (PreH22 : (first_cost <= 3201)) (PreH23 : (0 <= second_cost)) (PreH24 : (second_cost <= 3201)) (PreH25 : (0 <= first_value)) (PreH26 : (first_value <= 50000)) (PreH27 : (0 <= second_value)) (PreH28 : (second_value <= 50000)) (PreH29 : (has_main = 0)) (PreH30 : ((Znth 2 (Znth item data inhabitant) 0) <> 0)) (PreH31 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH32 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))) (PreH33 : (has_main = 0)),
  (IntArray2.full dp 61 3201 ((@replace_Znth (@list Z)) ((item + 1 )) (((@replace_Znth Z) (money) (((@Znth Z) (money) ((Znth item table inhabitant)) (0))) ((Znth (item + 1 ) table inhabitant)))) (table)) )
  **  (IntArray2.full items 60 3 data )
|--
  EX (table_2: (@list (@list Z))) ,
  “ (1 <= budget) ”
  &&  “ (budget <= 32000) ”
  &&  “ (1 <= item_count) ”
  &&  “ (item_count <= 60) ”
  &&  “ (capacity = (budget ÷ 10 )) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 3200) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0)))) ”
  &&  “ forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0)) ”
  &&  “ (0 <= item) ”
  &&  “ (item < item_count) ”
  &&  “ (0 <= (money + 1 )) ”
  &&  “ ((money + 1 ) <= (capacity + 1 )) ”
  &&  “ (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 )) ”
  &&  “ (0 <= main_cost) ”
  &&  “ (main_cost <= 1000) ”
  &&  “ (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) )) ”
  &&  “ (0 <= main_value) ”
  &&  “ (main_value <= 50000) ”
  &&  “ (0 <= first_cost) ”
  &&  “ (first_cost <= 3201) ”
  &&  “ (0 <= second_cost) ”
  &&  “ (second_cost <= 3201) ”
  &&  “ (0 <= first_value) ”
  &&  “ (first_value <= 50000) ”
  &&  “ (0 <= second_value) ”
  &&  “ (second_value <= 50000) ”
  &&  “ (has_main = 0) ”
  &&  “ ((Znth 2 (Znth item data inhabitant) 0) <> 0) ”
  &&  “ (ShoppingTable data table_2 item_count capacity (item + 1 ) (money + 1 ) ) ”
  &&  “ forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < (money + 1 )))) -> ((0 <= (Znth m (Znth r table_2 inhabitant) 0)) /\ ((Znth m (Znth r table_2 inhabitant) 0) <= (150000 * r )))) ”
  &&  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table_2 )
) \/
(
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (money <= capacity)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item < item_count)) (PreH13 : (0 <= money)) (PreH14 : (money <= (capacity + 1 ))) (PreH15 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH16 : (0 <= main_cost)) (PreH17 : (main_cost <= 1000)) (PreH18 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH19 : (0 <= main_value)) (PreH20 : (main_value <= 50000)) (PreH21 : (0 <= first_cost)) (PreH22 : (first_cost <= 3201)) (PreH23 : (0 <= second_cost)) (PreH24 : (second_cost <= 3201)) (PreH25 : (0 <= first_value)) (PreH26 : (first_value <= 50000)) (PreH27 : (0 <= second_value)) (PreH28 : (second_value <= 50000)) (PreH29 : (has_main = 0)) (PreH30 : ((Znth 2 (Znth item data inhabitant) 0) <> 0)) (PreH31 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH32 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))) (PreH33 : (has_main = 0)),
  TT && emp 
|--
  “ forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < (money + 1 )))) -> ((0 <= (Znth m (Znth r ((@replace_Znth (@list Z)) ((item + 1 )) (((@replace_Znth Z) (money) (((@Znth Z) (money) ((Znth item table inhabitant)) (0))) ((Znth (item + 1 ) table inhabitant)))) (table)) inhabitant) 0)) /\ ((Znth m (Znth r ((@replace_Znth (@list Z)) ((item + 1 )) (((@replace_Znth Z) (money) (((@Znth Z) (money) ((Znth item table inhabitant)) (0))) ((Znth (item + 1 ) table inhabitant)))) (table)) inhabitant) 0) <= (150000 * r )))) ”
  &&  “ (ShoppingTable data ((@replace_Znth (@list Z)) ((item + 1 )) (((@replace_Znth Z) (money) (((@Znth Z) (money) ((Znth item table inhabitant)) (0))) ((Znth (item + 1 ) table inhabitant)))) (table)) item_count (budget ÷ 10 ) (item + 1 ) (money + 1 ) ) ”
  &&  emp
).

Definition maximize_shopping_value_entail_wit_11_2_split_goal_1 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (money <= capacity)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item < item_count)) (PreH13 : (0 <= money)) (PreH14 : (money <= (capacity + 1 ))) (PreH15 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH16 : (0 <= main_cost)) (PreH17 : (main_cost <= 1000)) (PreH18 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH19 : (0 <= main_value)) (PreH20 : (main_value <= 50000)) (PreH21 : (0 <= first_cost)) (PreH22 : (first_cost <= 3201)) (PreH23 : (0 <= second_cost)) (PreH24 : (second_cost <= 3201)) (PreH25 : (0 <= first_value)) (PreH26 : (first_value <= 50000)) (PreH27 : (0 <= second_value)) (PreH28 : (second_value <= 50000)) (PreH29 : (has_main = 0)) (PreH30 : ((Znth 2 (Znth item data inhabitant) 0) <> 0)) (PreH31 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH32 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))) (PreH33 : (has_main = 0)),
  forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < (money + 1 )))) -> ((0 <= (Znth m (Znth r ((@replace_Znth (@list Z)) ((item + 1 )) (((@replace_Znth Z) (money) (((@Znth Z) (money) ((Znth item table inhabitant)) (0))) ((Znth (item + 1 ) table inhabitant)))) (table)) inhabitant) 0)) /\ ((Znth m (Znth r ((@replace_Znth (@list Z)) ((item + 1 )) (((@replace_Znth Z) (money) (((@Znth Z) (money) ((Znth item table inhabitant)) (0))) ((Znth (item + 1 ) table inhabitant)))) (table)) inhabitant) 0) <= (150000 * r ))))
.

Definition maximize_shopping_value_entail_wit_11_2_split_goal_2 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (money <= capacity)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item < item_count)) (PreH13 : (0 <= money)) (PreH14 : (money <= (capacity + 1 ))) (PreH15 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH16 : (0 <= main_cost)) (PreH17 : (main_cost <= 1000)) (PreH18 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH19 : (0 <= main_value)) (PreH20 : (main_value <= 50000)) (PreH21 : (0 <= first_cost)) (PreH22 : (first_cost <= 3201)) (PreH23 : (0 <= second_cost)) (PreH24 : (second_cost <= 3201)) (PreH25 : (0 <= first_value)) (PreH26 : (first_value <= 50000)) (PreH27 : (0 <= second_value)) (PreH28 : (second_value <= 50000)) (PreH29 : (has_main = 0)) (PreH30 : ((Znth 2 (Znth item data inhabitant) 0) <> 0)) (PreH31 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH32 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))) (PreH33 : (has_main = 0)),
  (ShoppingTable data ((@replace_Znth (@list Z)) ((item + 1 )) (((@replace_Znth Z) (money) (((@Znth Z) (money) ((Znth item table inhabitant)) (0))) ((Znth (item + 1 ) table inhabitant)))) (table)) item_count (budget ÷ 10 ) (item + 1 ) (money + 1 ) )
.

Definition maximize_shopping_value_entail_wit_12_1 :=
(
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (money > capacity)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item < item_count)) (PreH13 : (0 <= money)) (PreH14 : (money <= (capacity + 1 ))) (PreH15 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH16 : (0 <= main_cost)) (PreH17 : (main_cost <= 1000)) (PreH18 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH19 : (0 <= main_value)) (PreH20 : (main_value <= 50000)) (PreH21 : (0 <= first_cost)) (PreH22 : (first_cost <= 3201)) (PreH23 : (0 <= second_cost)) (PreH24 : (second_cost <= 3201)) (PreH25 : (0 <= first_value)) (PreH26 : (first_value <= 50000)) (PreH27 : (0 <= second_value)) (PreH28 : (second_value <= 50000)) (PreH29 : (has_main = 0)) (PreH30 : ((Znth 2 (Znth item data inhabitant) 0) <> 0)) (PreH31 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH32 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  EX (table_2: (@list (@list Z))) ,
  “ (1 <= budget) ”
  &&  “ (budget <= 32000) ”
  &&  “ (1 <= item_count) ”
  &&  “ (item_count <= 60) ”
  &&  “ (capacity = (budget ÷ 10 )) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 3200) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0)))) ”
  &&  “ forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0)) ”
  &&  “ (0 <= (item + 1 )) ”
  &&  “ ((item + 1 ) <= item_count) ”
  &&  “ (ShoppingTable data table_2 item_count capacity (item + 1 ) (capacity + 1 ) ) ”
  &&  “ forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table_2 inhabitant) 0)) /\ ((Znth m (Znth r table_2 inhabitant) 0) <= (150000 * r )))) ”
  &&  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table_2 )
) \/
(
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (money > capacity)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item < item_count)) (PreH13 : (0 <= money)) (PreH14 : (money <= (capacity + 1 ))) (PreH15 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH16 : (0 <= main_cost)) (PreH17 : (main_cost <= 1000)) (PreH18 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH19 : (0 <= main_value)) (PreH20 : (main_value <= 50000)) (PreH21 : (0 <= first_cost)) (PreH22 : (first_cost <= 3201)) (PreH23 : (0 <= second_cost)) (PreH24 : (second_cost <= 3201)) (PreH25 : (0 <= first_value)) (PreH26 : (first_value <= 50000)) (PreH27 : (0 <= second_value)) (PreH28 : (second_value <= 50000)) (PreH29 : (has_main = 0)) (PreH30 : ((Znth 2 (Znth item data inhabitant) 0) <> 0)) (PreH31 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH32 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  TT && emp 
|--
  “ forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r )))) ”
  &&  “ (ShoppingTable data table item_count (budget ÷ 10 ) (item + 1 ) ((budget ÷ 10 ) + 1 ) ) ”
  &&  emp
).

Definition maximize_shopping_value_entail_wit_12_1_split_goal_1 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (money > capacity)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item < item_count)) (PreH13 : (0 <= money)) (PreH14 : (money <= (capacity + 1 ))) (PreH15 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH16 : (0 <= main_cost)) (PreH17 : (main_cost <= 1000)) (PreH18 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH19 : (0 <= main_value)) (PreH20 : (main_value <= 50000)) (PreH21 : (0 <= first_cost)) (PreH22 : (first_cost <= 3201)) (PreH23 : (0 <= second_cost)) (PreH24 : (second_cost <= 3201)) (PreH25 : (0 <= first_value)) (PreH26 : (first_value <= 50000)) (PreH27 : (0 <= second_value)) (PreH28 : (second_value <= 50000)) (PreH29 : (has_main = 0)) (PreH30 : ((Znth 2 (Znth item data inhabitant) 0) <> 0)) (PreH31 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH32 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))
.

Definition maximize_shopping_value_entail_wit_12_1_split_goal_2 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (money > capacity)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item < item_count)) (PreH13 : (0 <= money)) (PreH14 : (money <= (capacity + 1 ))) (PreH15 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH16 : (0 <= main_cost)) (PreH17 : (main_cost <= 1000)) (PreH18 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH19 : (0 <= main_value)) (PreH20 : (main_value <= 50000)) (PreH21 : (0 <= first_cost)) (PreH22 : (first_cost <= 3201)) (PreH23 : (0 <= second_cost)) (PreH24 : (second_cost <= 3201)) (PreH25 : (0 <= first_value)) (PreH26 : (first_value <= 50000)) (PreH27 : (0 <= second_value)) (PreH28 : (second_value <= 50000)) (PreH29 : (has_main = 0)) (PreH30 : ((Znth 2 (Znth item data inhabitant) 0) <> 0)) (PreH31 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH32 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (ShoppingTable data table item_count (budget ÷ 10 ) (item + 1 ) ((budget ÷ 10 ) + 1 ) )
.

Definition maximize_shopping_value_entail_wit_12_2 :=
(
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (money > capacity)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item < item_count)) (PreH13 : (0 <= money)) (PreH14 : (money <= (capacity + 1 ))) (PreH15 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH16 : (0 <= main_cost)) (PreH17 : (main_cost <= 1000)) (PreH18 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH19 : (0 <= main_value)) (PreH20 : (main_value <= 50000)) (PreH21 : (0 <= first_cost)) (PreH22 : (first_cost <= 3201)) (PreH23 : (0 <= second_cost)) (PreH24 : (second_cost <= 3201)) (PreH25 : (0 <= first_value)) (PreH26 : (first_value <= 50000)) (PreH27 : (0 <= second_value)) (PreH28 : (second_value <= 50000)) (PreH29 : (has_main = 1)) (PreH30 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH31 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH32 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH33 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  EX (table_2: (@list (@list Z))) ,
  “ (1 <= budget) ”
  &&  “ (budget <= 32000) ”
  &&  “ (1 <= item_count) ”
  &&  “ (item_count <= 60) ”
  &&  “ (capacity = (budget ÷ 10 )) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 3200) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0)))) ”
  &&  “ forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0)) ”
  &&  “ (0 <= (item + 1 )) ”
  &&  “ ((item + 1 ) <= item_count) ”
  &&  “ (ShoppingTable data table_2 item_count capacity (item + 1 ) (capacity + 1 ) ) ”
  &&  “ forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table_2 inhabitant) 0)) /\ ((Znth m (Znth r table_2 inhabitant) 0) <= (150000 * r )))) ”
  &&  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table_2 )
) \/
(
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (money > capacity)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item < item_count)) (PreH13 : (0 <= money)) (PreH14 : (money <= (capacity + 1 ))) (PreH15 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH16 : (0 <= main_cost)) (PreH17 : (main_cost <= 1000)) (PreH18 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH19 : (0 <= main_value)) (PreH20 : (main_value <= 50000)) (PreH21 : (0 <= first_cost)) (PreH22 : (first_cost <= 3201)) (PreH23 : (0 <= second_cost)) (PreH24 : (second_cost <= 3201)) (PreH25 : (0 <= first_value)) (PreH26 : (first_value <= 50000)) (PreH27 : (0 <= second_value)) (PreH28 : (second_value <= 50000)) (PreH29 : (has_main = 1)) (PreH30 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH31 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH32 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH33 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  TT && emp 
|--
  “ forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r )))) ”
  &&  “ (ShoppingTable data table item_count (budget ÷ 10 ) (item + 1 ) ((budget ÷ 10 ) + 1 ) ) ”
  &&  emp
).

Definition maximize_shopping_value_entail_wit_12_2_split_goal_1 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (money > capacity)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item < item_count)) (PreH13 : (0 <= money)) (PreH14 : (money <= (capacity + 1 ))) (PreH15 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH16 : (0 <= main_cost)) (PreH17 : (main_cost <= 1000)) (PreH18 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH19 : (0 <= main_value)) (PreH20 : (main_value <= 50000)) (PreH21 : (0 <= first_cost)) (PreH22 : (first_cost <= 3201)) (PreH23 : (0 <= second_cost)) (PreH24 : (second_cost <= 3201)) (PreH25 : (0 <= first_value)) (PreH26 : (first_value <= 50000)) (PreH27 : (0 <= second_value)) (PreH28 : (second_value <= 50000)) (PreH29 : (has_main = 1)) (PreH30 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH31 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH32 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH33 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))
.

Definition maximize_shopping_value_entail_wit_12_2_split_goal_2 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (money > capacity)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item < item_count)) (PreH13 : (0 <= money)) (PreH14 : (money <= (capacity + 1 ))) (PreH15 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH16 : (0 <= main_cost)) (PreH17 : (main_cost <= 1000)) (PreH18 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH19 : (0 <= main_value)) (PreH20 : (main_value <= 50000)) (PreH21 : (0 <= first_cost)) (PreH22 : (first_cost <= 3201)) (PreH23 : (0 <= second_cost)) (PreH24 : (second_cost <= 3201)) (PreH25 : (0 <= first_value)) (PreH26 : (first_value <= 50000)) (PreH27 : (0 <= second_value)) (PreH28 : (second_value <= 50000)) (PreH29 : (has_main = 1)) (PreH30 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH31 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH32 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH33 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (ShoppingTable data table item_count (budget ÷ 10 ) (item + 1 ) ((budget ÷ 10 ) + 1 ) )
.

Definition maximize_shopping_value_return_wit_1 :=
(
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z)  `(Inhabited (@list Z)) (PreH1 : (item >= item_count)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item <= item_count)) (PreH13 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH14 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full dp 61 3201 table )
  **  (IntArray2.full items 60 3 data )
|--
  EX (table_out: (@list (@list Z))) ,
  “ (ShoppingMaximum data item_count item_count budget ((@Znth Z) (capacity) ((Znth item_count table inhabitant)) (0)) ) ”
  &&  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table_out )
) \/
(
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z)  `(Inhabited (@list Z)) (PreH1 : (item >= item_count)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item <= item_count)) (PreH13 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH14 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  TT && emp 
|--
  “ (ShoppingMaximum data item_count item_count budget ((@Znth Z) ((budget ÷ 10 )) ((Znth item_count table inhabitant)) (0)) ) ”
  &&  emp
).

Definition maximize_shopping_value_return_wit_1_split_goal_1 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z)  `(Inhabited (@list Z)) (PreH1 : (item >= item_count)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item <= item_count)) (PreH13 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH14 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (ShoppingMaximum data item_count item_count budget ((@Znth Z) ((budget ÷ 10 )) ((Znth item_count table inhabitant)) (0)) )
.

Definition maximize_shopping_value_partial_solve_wit_1 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (money: Z)  `(Inhabited (@list Z)) (PreH1 : (money <= capacity)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= money)) (PreH12 : (money <= (capacity + 1 ))) (PreH13 : (ShoppingTable data table item_count capacity 0 money )) (PreH14 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= 0)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < 0) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (money <= capacity) ”
  &&  “ (1 <= budget) ”
  &&  “ (budget <= 32000) ”
  &&  “ (1 <= item_count) ”
  &&  “ (item_count <= 60) ”
  &&  “ (capacity = (budget ÷ 10 )) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 3200) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0)))) ”
  &&  “ forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0)) ”
  &&  “ (0 <= money) ”
  &&  “ (money <= (capacity + 1 )) ”
  &&  “ (ShoppingTable data table item_count capacity 0 money ) ”
  &&  “ forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= 0)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < 0) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r )))) ”
  &&  ((((dp + (0 * (3201 * sizeof(INT)))) + (money * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i (dp + (0 * (3201 * sizeof(INT)))) money 0 3201 (Znth 0 table inhabitant) )
  **  (IntArray2.missing_i dp 0 0 61 3201 table )
  **  (IntArray2.full items 60 3 data )
.

Definition maximize_shopping_value_partial_solve_wit_2 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z)  `(Inhabited (@list Z)) (PreH1 : (item < item_count)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item <= item_count)) (PreH13 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH14 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (item < item_count) ”
  &&  “ (1 <= budget) ”
  &&  “ (budget <= 32000) ”
  &&  “ (1 <= item_count) ”
  &&  “ (item_count <= 60) ”
  &&  “ (capacity = (budget ÷ 10 )) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 3200) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0)))) ”
  &&  “ forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0)) ”
  &&  “ (0 <= item) ”
  &&  “ (item <= item_count) ”
  &&  “ (ShoppingTable data table item_count capacity item (capacity + 1 ) ) ”
  &&  “ forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r )))) ”
  &&  ((((items + (item * (3 * sizeof(INT)))) + (0 * sizeof(INT)))) # Int  |-> ((@Znth Z) (0) ((Znth item data inhabitant)) (0)))
  **  (IntArray.missing_i (items + (item * (3 * sizeof(INT)))) 0 0 3 (Znth item data inhabitant) )
  **  (IntArray2.missing_i items item 0 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
.

Definition maximize_shopping_value_partial_solve_wit_3 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z)  `(Inhabited (@list Z)) (PreH1 : (item < item_count)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item <= item_count)) (PreH13 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH14 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (item < item_count) ”
  &&  “ (1 <= budget) ”
  &&  “ (budget <= 32000) ”
  &&  “ (1 <= item_count) ”
  &&  “ (item_count <= 60) ”
  &&  “ (capacity = (budget ÷ 10 )) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 3200) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0)))) ”
  &&  “ forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0)) ”
  &&  “ (0 <= item) ”
  &&  “ (item <= item_count) ”
  &&  “ (ShoppingTable data table item_count capacity item (capacity + 1 ) ) ”
  &&  “ forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r )))) ”
  &&  ((((items + (item * (3 * sizeof(INT)))) + (0 * sizeof(INT)))) # Int  |-> ((@Znth Z) (0) ((Znth item data inhabitant)) (0)))
  **  (IntArray.missing_i (items + (item * (3 * sizeof(INT)))) 0 0 3 (Znth item data inhabitant) )
  **  (IntArray2.missing_i items item 0 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
.

Definition maximize_shopping_value_partial_solve_wit_4 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z)  `(Inhabited (@list Z)) (PreH1 : (item < item_count)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item <= item_count)) (PreH13 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH14 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (item < item_count) ”
  &&  “ (1 <= budget) ”
  &&  “ (budget <= 32000) ”
  &&  “ (1 <= item_count) ”
  &&  “ (item_count <= 60) ”
  &&  “ (capacity = (budget ÷ 10 )) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 3200) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0)))) ”
  &&  “ forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0)) ”
  &&  “ (0 <= item) ”
  &&  “ (item <= item_count) ”
  &&  “ (ShoppingTable data table item_count capacity item (capacity + 1 ) ) ”
  &&  “ forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r )))) ”
  &&  ((((items + (item * (3 * sizeof(INT)))) + (1 * sizeof(INT)))) # Int  |-> ((@Znth Z) (1) ((Znth item data inhabitant)) (0)))
  **  (IntArray.missing_i (items + (item * (3 * sizeof(INT)))) 1 0 3 (Znth item data inhabitant) )
  **  (IntArray2.missing_i items item 0 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
.

Definition maximize_shopping_value_partial_solve_wit_5 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z)  `(Inhabited (@list Z)) (PreH1 : (item < item_count)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item <= item_count)) (PreH13 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH14 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (item < item_count) ”
  &&  “ (1 <= budget) ”
  &&  “ (budget <= 32000) ”
  &&  “ (1 <= item_count) ”
  &&  “ (item_count <= 60) ”
  &&  “ (capacity = (budget ÷ 10 )) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 3200) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0)))) ”
  &&  “ forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0)) ”
  &&  “ (0 <= item) ”
  &&  “ (item <= item_count) ”
  &&  “ (ShoppingTable data table item_count capacity item (capacity + 1 ) ) ”
  &&  “ forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r )))) ”
  &&  ((((items + (item * (3 * sizeof(INT)))) + (2 * sizeof(INT)))) # Int  |-> ((@Znth Z) (2) ((Znth item data inhabitant)) (0)))
  **  (IntArray.missing_i (items + (item * (3 * sizeof(INT)))) 2 0 3 (Znth item data inhabitant) )
  **  (IntArray2.missing_i items item 0 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
.

Definition maximize_shopping_value_partial_solve_wit_6 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (attachment: Z) (has_main: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z)  `(Inhabited (@list Z)) (PreH1 : (attachment < item_count)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item < item_count)) (PreH13 : (0 <= attachment)) (PreH14 : (attachment <= item_count)) (PreH15 : (has_main = 1)) (PreH16 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH17 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH18 : (0 <= main_cost)) (PreH19 : (main_cost <= 1000)) (PreH20 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH21 : (0 <= main_value)) (PreH22 : (main_value <= 50000)) (PreH23 : (0 <= first_cost)) (PreH24 : (first_cost <= 3201)) (PreH25 : (0 <= second_cost)) (PreH26 : (second_cost <= 3201)) (PreH27 : (0 <= first_value)) (PreH28 : (first_value <= 50000)) (PreH29 : (0 <= second_value)) (PreH30 : (second_value <= 50000)) (PreH31 : (ShoppingAttachments data item attachment first_cost first_value second_cost second_value )) (PreH32 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH33 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (attachment < item_count) ”
  &&  “ (1 <= budget) ”
  &&  “ (budget <= 32000) ”
  &&  “ (1 <= item_count) ”
  &&  “ (item_count <= 60) ”
  &&  “ (capacity = (budget ÷ 10 )) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 3200) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0)))) ”
  &&  “ forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0)) ”
  &&  “ (0 <= item) ”
  &&  “ (item < item_count) ”
  &&  “ (0 <= attachment) ”
  &&  “ (attachment <= item_count) ”
  &&  “ (has_main = 1) ”
  &&  “ ((Znth 2 (Znth item data inhabitant) 0) = 0) ”
  &&  “ (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 )) ”
  &&  “ (0 <= main_cost) ”
  &&  “ (main_cost <= 1000) ”
  &&  “ (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) )) ”
  &&  “ (0 <= main_value) ”
  &&  “ (main_value <= 50000) ”
  &&  “ (0 <= first_cost) ”
  &&  “ (first_cost <= 3201) ”
  &&  “ (0 <= second_cost) ”
  &&  “ (second_cost <= 3201) ”
  &&  “ (0 <= first_value) ”
  &&  “ (first_value <= 50000) ”
  &&  “ (0 <= second_value) ”
  &&  “ (second_value <= 50000) ”
  &&  “ (ShoppingAttachments data item attachment first_cost first_value second_cost second_value ) ”
  &&  “ (ShoppingTable data table item_count capacity item (capacity + 1 ) ) ”
  &&  “ forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r )))) ”
  &&  ((((items + (attachment * (3 * sizeof(INT)))) + (2 * sizeof(INT)))) # Int  |-> ((@Znth Z) (2) ((Znth attachment data inhabitant)) (0)))
  **  (IntArray.missing_i (items + (attachment * (3 * sizeof(INT)))) 2 0 3 (Znth attachment data inhabitant) )
  **  (IntArray2.missing_i items attachment 0 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
.

Definition maximize_shopping_value_partial_solve_wit_7 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (attachment: Z) (has_main: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z)  `(Inhabited (@list Z)) (PreH1 : (first_cost = 3201)) (PreH2 : (((@Znth Z) (2) ((Znth attachment data inhabitant)) (0)) = (item + 1 ))) (PreH3 : (attachment < item_count)) (PreH4 : (1 <= budget)) (PreH5 : (budget <= 32000)) (PreH6 : (1 <= item_count)) (PreH7 : (item_count <= 60)) (PreH8 : (capacity = (budget ÷ 10 ))) (PreH9 : (0 <= capacity)) (PreH10 : (capacity <= 3200)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH12 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH13 : (0 <= item)) (PreH14 : (item < item_count)) (PreH15 : (0 <= attachment)) (PreH16 : (attachment <= item_count)) (PreH17 : (has_main = 1)) (PreH18 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH19 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH20 : (0 <= main_cost)) (PreH21 : (main_cost <= 1000)) (PreH22 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH23 : (0 <= main_value)) (PreH24 : (main_value <= 50000)) (PreH25 : (0 <= first_cost)) (PreH26 : (first_cost <= 3201)) (PreH27 : (0 <= second_cost)) (PreH28 : (second_cost <= 3201)) (PreH29 : (0 <= first_value)) (PreH30 : (first_value <= 50000)) (PreH31 : (0 <= second_value)) (PreH32 : (second_value <= 50000)) (PreH33 : (ShoppingAttachments data item attachment first_cost first_value second_cost second_value )) (PreH34 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH35 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (first_cost = 3201) ”
  &&  “ (((@Znth Z) (2) ((Znth attachment data inhabitant)) (0)) = (item + 1 )) ”
  &&  “ (attachment < item_count) ”
  &&  “ (1 <= budget) ”
  &&  “ (budget <= 32000) ”
  &&  “ (1 <= item_count) ”
  &&  “ (item_count <= 60) ”
  &&  “ (capacity = (budget ÷ 10 )) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 3200) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0)))) ”
  &&  “ forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0)) ”
  &&  “ (0 <= item) ”
  &&  “ (item < item_count) ”
  &&  “ (0 <= attachment) ”
  &&  “ (attachment <= item_count) ”
  &&  “ (has_main = 1) ”
  &&  “ ((Znth 2 (Znth item data inhabitant) 0) = 0) ”
  &&  “ (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 )) ”
  &&  “ (0 <= main_cost) ”
  &&  “ (main_cost <= 1000) ”
  &&  “ (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) )) ”
  &&  “ (0 <= main_value) ”
  &&  “ (main_value <= 50000) ”
  &&  “ (0 <= first_cost) ”
  &&  “ (first_cost <= 3201) ”
  &&  “ (0 <= second_cost) ”
  &&  “ (second_cost <= 3201) ”
  &&  “ (0 <= first_value) ”
  &&  “ (first_value <= 50000) ”
  &&  “ (0 <= second_value) ”
  &&  “ (second_value <= 50000) ”
  &&  “ (ShoppingAttachments data item attachment first_cost first_value second_cost second_value ) ”
  &&  “ (ShoppingTable data table item_count capacity item (capacity + 1 ) ) ”
  &&  “ forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r )))) ”
  &&  ((((items + (attachment * (3 * sizeof(INT)))) + (0 * sizeof(INT)))) # Int  |-> ((@Znth Z) (0) ((Znth attachment data inhabitant)) (0)))
  **  (IntArray.missing_i (items + (attachment * (3 * sizeof(INT)))) 0 0 3 (Znth attachment data inhabitant) )
  **  (IntArray2.missing_i items attachment 0 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
.

Definition maximize_shopping_value_partial_solve_wit_8 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (attachment: Z) (has_main: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z)  `(Inhabited (@list Z)) (PreH1 : (first_cost = 3201)) (PreH2 : (((@Znth Z) (2) ((Znth attachment data inhabitant)) (0)) = (item + 1 ))) (PreH3 : (attachment < item_count)) (PreH4 : (1 <= budget)) (PreH5 : (budget <= 32000)) (PreH6 : (1 <= item_count)) (PreH7 : (item_count <= 60)) (PreH8 : (capacity = (budget ÷ 10 ))) (PreH9 : (0 <= capacity)) (PreH10 : (capacity <= 3200)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH12 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH13 : (0 <= item)) (PreH14 : (item < item_count)) (PreH15 : (0 <= attachment)) (PreH16 : (attachment <= item_count)) (PreH17 : (has_main = 1)) (PreH18 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH19 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH20 : (0 <= main_cost)) (PreH21 : (main_cost <= 1000)) (PreH22 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH23 : (0 <= main_value)) (PreH24 : (main_value <= 50000)) (PreH25 : (0 <= first_cost)) (PreH26 : (first_cost <= 3201)) (PreH27 : (0 <= second_cost)) (PreH28 : (second_cost <= 3201)) (PreH29 : (0 <= first_value)) (PreH30 : (first_value <= 50000)) (PreH31 : (0 <= second_value)) (PreH32 : (second_value <= 50000)) (PreH33 : (ShoppingAttachments data item attachment first_cost first_value second_cost second_value )) (PreH34 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH35 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (first_cost = 3201) ”
  &&  “ (((@Znth Z) (2) ((Znth attachment data inhabitant)) (0)) = (item + 1 )) ”
  &&  “ (attachment < item_count) ”
  &&  “ (1 <= budget) ”
  &&  “ (budget <= 32000) ”
  &&  “ (1 <= item_count) ”
  &&  “ (item_count <= 60) ”
  &&  “ (capacity = (budget ÷ 10 )) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 3200) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0)))) ”
  &&  “ forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0)) ”
  &&  “ (0 <= item) ”
  &&  “ (item < item_count) ”
  &&  “ (0 <= attachment) ”
  &&  “ (attachment <= item_count) ”
  &&  “ (has_main = 1) ”
  &&  “ ((Znth 2 (Znth item data inhabitant) 0) = 0) ”
  &&  “ (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 )) ”
  &&  “ (0 <= main_cost) ”
  &&  “ (main_cost <= 1000) ”
  &&  “ (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) )) ”
  &&  “ (0 <= main_value) ”
  &&  “ (main_value <= 50000) ”
  &&  “ (0 <= first_cost) ”
  &&  “ (first_cost <= 3201) ”
  &&  “ (0 <= second_cost) ”
  &&  “ (second_cost <= 3201) ”
  &&  “ (0 <= first_value) ”
  &&  “ (first_value <= 50000) ”
  &&  “ (0 <= second_value) ”
  &&  “ (second_value <= 50000) ”
  &&  “ (ShoppingAttachments data item attachment first_cost first_value second_cost second_value ) ”
  &&  “ (ShoppingTable data table item_count capacity item (capacity + 1 ) ) ”
  &&  “ forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r )))) ”
  &&  ((((items + (attachment * (3 * sizeof(INT)))) + (0 * sizeof(INT)))) # Int  |-> ((@Znth Z) (0) ((Znth attachment data inhabitant)) (0)))
  **  (IntArray.missing_i (items + (attachment * (3 * sizeof(INT)))) 0 0 3 (Znth attachment data inhabitant) )
  **  (IntArray2.missing_i items attachment 0 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
.

Definition maximize_shopping_value_partial_solve_wit_9 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (attachment: Z) (has_main: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z)  `(Inhabited (@list Z)) (PreH1 : (first_cost = 3201)) (PreH2 : (((@Znth Z) (2) ((Znth attachment data inhabitant)) (0)) = (item + 1 ))) (PreH3 : (attachment < item_count)) (PreH4 : (1 <= budget)) (PreH5 : (budget <= 32000)) (PreH6 : (1 <= item_count)) (PreH7 : (item_count <= 60)) (PreH8 : (capacity = (budget ÷ 10 ))) (PreH9 : (0 <= capacity)) (PreH10 : (capacity <= 3200)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH12 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH13 : (0 <= item)) (PreH14 : (item < item_count)) (PreH15 : (0 <= attachment)) (PreH16 : (attachment <= item_count)) (PreH17 : (has_main = 1)) (PreH18 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH19 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH20 : (0 <= main_cost)) (PreH21 : (main_cost <= 1000)) (PreH22 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH23 : (0 <= main_value)) (PreH24 : (main_value <= 50000)) (PreH25 : (0 <= first_cost)) (PreH26 : (first_cost <= 3201)) (PreH27 : (0 <= second_cost)) (PreH28 : (second_cost <= 3201)) (PreH29 : (0 <= first_value)) (PreH30 : (first_value <= 50000)) (PreH31 : (0 <= second_value)) (PreH32 : (second_value <= 50000)) (PreH33 : (ShoppingAttachments data item attachment first_cost first_value second_cost second_value )) (PreH34 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH35 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (first_cost = 3201) ”
  &&  “ (((@Znth Z) (2) ((Znth attachment data inhabitant)) (0)) = (item + 1 )) ”
  &&  “ (attachment < item_count) ”
  &&  “ (1 <= budget) ”
  &&  “ (budget <= 32000) ”
  &&  “ (1 <= item_count) ”
  &&  “ (item_count <= 60) ”
  &&  “ (capacity = (budget ÷ 10 )) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 3200) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0)))) ”
  &&  “ forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0)) ”
  &&  “ (0 <= item) ”
  &&  “ (item < item_count) ”
  &&  “ (0 <= attachment) ”
  &&  “ (attachment <= item_count) ”
  &&  “ (has_main = 1) ”
  &&  “ ((Znth 2 (Znth item data inhabitant) 0) = 0) ”
  &&  “ (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 )) ”
  &&  “ (0 <= main_cost) ”
  &&  “ (main_cost <= 1000) ”
  &&  “ (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) )) ”
  &&  “ (0 <= main_value) ”
  &&  “ (main_value <= 50000) ”
  &&  “ (0 <= first_cost) ”
  &&  “ (first_cost <= 3201) ”
  &&  “ (0 <= second_cost) ”
  &&  “ (second_cost <= 3201) ”
  &&  “ (0 <= first_value) ”
  &&  “ (first_value <= 50000) ”
  &&  “ (0 <= second_value) ”
  &&  “ (second_value <= 50000) ”
  &&  “ (ShoppingAttachments data item attachment first_cost first_value second_cost second_value ) ”
  &&  “ (ShoppingTable data table item_count capacity item (capacity + 1 ) ) ”
  &&  “ forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r )))) ”
  &&  ((((items + (attachment * (3 * sizeof(INT)))) + (1 * sizeof(INT)))) # Int  |-> ((@Znth Z) (1) ((Znth attachment data inhabitant)) (0)))
  **  (IntArray.missing_i (items + (attachment * (3 * sizeof(INT)))) 1 0 3 (Znth attachment data inhabitant) )
  **  (IntArray2.missing_i items attachment 0 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
.

Definition maximize_shopping_value_partial_solve_wit_10 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (attachment: Z) (has_main: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z)  `(Inhabited (@list Z)) (PreH1 : (first_cost <> 3201)) (PreH2 : (((@Znth Z) (2) ((Znth attachment data inhabitant)) (0)) = (item + 1 ))) (PreH3 : (attachment < item_count)) (PreH4 : (1 <= budget)) (PreH5 : (budget <= 32000)) (PreH6 : (1 <= item_count)) (PreH7 : (item_count <= 60)) (PreH8 : (capacity = (budget ÷ 10 ))) (PreH9 : (0 <= capacity)) (PreH10 : (capacity <= 3200)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH12 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH13 : (0 <= item)) (PreH14 : (item < item_count)) (PreH15 : (0 <= attachment)) (PreH16 : (attachment <= item_count)) (PreH17 : (has_main = 1)) (PreH18 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH19 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH20 : (0 <= main_cost)) (PreH21 : (main_cost <= 1000)) (PreH22 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH23 : (0 <= main_value)) (PreH24 : (main_value <= 50000)) (PreH25 : (0 <= first_cost)) (PreH26 : (first_cost <= 3201)) (PreH27 : (0 <= second_cost)) (PreH28 : (second_cost <= 3201)) (PreH29 : (0 <= first_value)) (PreH30 : (first_value <= 50000)) (PreH31 : (0 <= second_value)) (PreH32 : (second_value <= 50000)) (PreH33 : (ShoppingAttachments data item attachment first_cost first_value second_cost second_value )) (PreH34 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH35 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (first_cost <> 3201) ”
  &&  “ (((@Znth Z) (2) ((Znth attachment data inhabitant)) (0)) = (item + 1 )) ”
  &&  “ (attachment < item_count) ”
  &&  “ (1 <= budget) ”
  &&  “ (budget <= 32000) ”
  &&  “ (1 <= item_count) ”
  &&  “ (item_count <= 60) ”
  &&  “ (capacity = (budget ÷ 10 )) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 3200) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0)))) ”
  &&  “ forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0)) ”
  &&  “ (0 <= item) ”
  &&  “ (item < item_count) ”
  &&  “ (0 <= attachment) ”
  &&  “ (attachment <= item_count) ”
  &&  “ (has_main = 1) ”
  &&  “ ((Znth 2 (Znth item data inhabitant) 0) = 0) ”
  &&  “ (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 )) ”
  &&  “ (0 <= main_cost) ”
  &&  “ (main_cost <= 1000) ”
  &&  “ (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) )) ”
  &&  “ (0 <= main_value) ”
  &&  “ (main_value <= 50000) ”
  &&  “ (0 <= first_cost) ”
  &&  “ (first_cost <= 3201) ”
  &&  “ (0 <= second_cost) ”
  &&  “ (second_cost <= 3201) ”
  &&  “ (0 <= first_value) ”
  &&  “ (first_value <= 50000) ”
  &&  “ (0 <= second_value) ”
  &&  “ (second_value <= 50000) ”
  &&  “ (ShoppingAttachments data item attachment first_cost first_value second_cost second_value ) ”
  &&  “ (ShoppingTable data table item_count capacity item (capacity + 1 ) ) ”
  &&  “ forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r )))) ”
  &&  ((((items + (attachment * (3 * sizeof(INT)))) + (0 * sizeof(INT)))) # Int  |-> ((@Znth Z) (0) ((Znth attachment data inhabitant)) (0)))
  **  (IntArray.missing_i (items + (attachment * (3 * sizeof(INT)))) 0 0 3 (Znth attachment data inhabitant) )
  **  (IntArray2.missing_i items attachment 0 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
.

Definition maximize_shopping_value_partial_solve_wit_11 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (attachment: Z) (has_main: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z)  `(Inhabited (@list Z)) (PreH1 : (first_cost <> 3201)) (PreH2 : (((@Znth Z) (2) ((Znth attachment data inhabitant)) (0)) = (item + 1 ))) (PreH3 : (attachment < item_count)) (PreH4 : (1 <= budget)) (PreH5 : (budget <= 32000)) (PreH6 : (1 <= item_count)) (PreH7 : (item_count <= 60)) (PreH8 : (capacity = (budget ÷ 10 ))) (PreH9 : (0 <= capacity)) (PreH10 : (capacity <= 3200)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH12 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH13 : (0 <= item)) (PreH14 : (item < item_count)) (PreH15 : (0 <= attachment)) (PreH16 : (attachment <= item_count)) (PreH17 : (has_main = 1)) (PreH18 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH19 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH20 : (0 <= main_cost)) (PreH21 : (main_cost <= 1000)) (PreH22 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH23 : (0 <= main_value)) (PreH24 : (main_value <= 50000)) (PreH25 : (0 <= first_cost)) (PreH26 : (first_cost <= 3201)) (PreH27 : (0 <= second_cost)) (PreH28 : (second_cost <= 3201)) (PreH29 : (0 <= first_value)) (PreH30 : (first_value <= 50000)) (PreH31 : (0 <= second_value)) (PreH32 : (second_value <= 50000)) (PreH33 : (ShoppingAttachments data item attachment first_cost first_value second_cost second_value )) (PreH34 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH35 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (first_cost <> 3201) ”
  &&  “ (((@Znth Z) (2) ((Znth attachment data inhabitant)) (0)) = (item + 1 )) ”
  &&  “ (attachment < item_count) ”
  &&  “ (1 <= budget) ”
  &&  “ (budget <= 32000) ”
  &&  “ (1 <= item_count) ”
  &&  “ (item_count <= 60) ”
  &&  “ (capacity = (budget ÷ 10 )) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 3200) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0)))) ”
  &&  “ forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0)) ”
  &&  “ (0 <= item) ”
  &&  “ (item < item_count) ”
  &&  “ (0 <= attachment) ”
  &&  “ (attachment <= item_count) ”
  &&  “ (has_main = 1) ”
  &&  “ ((Znth 2 (Znth item data inhabitant) 0) = 0) ”
  &&  “ (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 )) ”
  &&  “ (0 <= main_cost) ”
  &&  “ (main_cost <= 1000) ”
  &&  “ (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) )) ”
  &&  “ (0 <= main_value) ”
  &&  “ (main_value <= 50000) ”
  &&  “ (0 <= first_cost) ”
  &&  “ (first_cost <= 3201) ”
  &&  “ (0 <= second_cost) ”
  &&  “ (second_cost <= 3201) ”
  &&  “ (0 <= first_value) ”
  &&  “ (first_value <= 50000) ”
  &&  “ (0 <= second_value) ”
  &&  “ (second_value <= 50000) ”
  &&  “ (ShoppingAttachments data item attachment first_cost first_value second_cost second_value ) ”
  &&  “ (ShoppingTable data table item_count capacity item (capacity + 1 ) ) ”
  &&  “ forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r )))) ”
  &&  ((((items + (attachment * (3 * sizeof(INT)))) + (0 * sizeof(INT)))) # Int  |-> ((@Znth Z) (0) ((Znth attachment data inhabitant)) (0)))
  **  (IntArray.missing_i (items + (attachment * (3 * sizeof(INT)))) 0 0 3 (Znth attachment data inhabitant) )
  **  (IntArray2.missing_i items attachment 0 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
.

Definition maximize_shopping_value_partial_solve_wit_12 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (attachment: Z) (has_main: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z)  `(Inhabited (@list Z)) (PreH1 : (first_cost <> 3201)) (PreH2 : (((@Znth Z) (2) ((Znth attachment data inhabitant)) (0)) = (item + 1 ))) (PreH3 : (attachment < item_count)) (PreH4 : (1 <= budget)) (PreH5 : (budget <= 32000)) (PreH6 : (1 <= item_count)) (PreH7 : (item_count <= 60)) (PreH8 : (capacity = (budget ÷ 10 ))) (PreH9 : (0 <= capacity)) (PreH10 : (capacity <= 3200)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH12 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH13 : (0 <= item)) (PreH14 : (item < item_count)) (PreH15 : (0 <= attachment)) (PreH16 : (attachment <= item_count)) (PreH17 : (has_main = 1)) (PreH18 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH19 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH20 : (0 <= main_cost)) (PreH21 : (main_cost <= 1000)) (PreH22 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH23 : (0 <= main_value)) (PreH24 : (main_value <= 50000)) (PreH25 : (0 <= first_cost)) (PreH26 : (first_cost <= 3201)) (PreH27 : (0 <= second_cost)) (PreH28 : (second_cost <= 3201)) (PreH29 : (0 <= first_value)) (PreH30 : (first_value <= 50000)) (PreH31 : (0 <= second_value)) (PreH32 : (second_value <= 50000)) (PreH33 : (ShoppingAttachments data item attachment first_cost first_value second_cost second_value )) (PreH34 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH35 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (first_cost <> 3201) ”
  &&  “ (((@Znth Z) (2) ((Znth attachment data inhabitant)) (0)) = (item + 1 )) ”
  &&  “ (attachment < item_count) ”
  &&  “ (1 <= budget) ”
  &&  “ (budget <= 32000) ”
  &&  “ (1 <= item_count) ”
  &&  “ (item_count <= 60) ”
  &&  “ (capacity = (budget ÷ 10 )) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 3200) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0)))) ”
  &&  “ forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0)) ”
  &&  “ (0 <= item) ”
  &&  “ (item < item_count) ”
  &&  “ (0 <= attachment) ”
  &&  “ (attachment <= item_count) ”
  &&  “ (has_main = 1) ”
  &&  “ ((Znth 2 (Znth item data inhabitant) 0) = 0) ”
  &&  “ (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 )) ”
  &&  “ (0 <= main_cost) ”
  &&  “ (main_cost <= 1000) ”
  &&  “ (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) )) ”
  &&  “ (0 <= main_value) ”
  &&  “ (main_value <= 50000) ”
  &&  “ (0 <= first_cost) ”
  &&  “ (first_cost <= 3201) ”
  &&  “ (0 <= second_cost) ”
  &&  “ (second_cost <= 3201) ”
  &&  “ (0 <= first_value) ”
  &&  “ (first_value <= 50000) ”
  &&  “ (0 <= second_value) ”
  &&  “ (second_value <= 50000) ”
  &&  “ (ShoppingAttachments data item attachment first_cost first_value second_cost second_value ) ”
  &&  “ (ShoppingTable data table item_count capacity item (capacity + 1 ) ) ”
  &&  “ forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r )))) ”
  &&  ((((items + (attachment * (3 * sizeof(INT)))) + (1 * sizeof(INT)))) # Int  |-> ((@Znth Z) (1) ((Znth attachment data inhabitant)) (0)))
  **  (IntArray.missing_i (items + (attachment * (3 * sizeof(INT)))) 1 0 3 (Znth attachment data inhabitant) )
  **  (IntArray2.missing_i items attachment 0 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
.

Definition maximize_shopping_value_partial_solve_wit_13 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (money <= capacity)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item < item_count)) (PreH13 : (0 <= money)) (PreH14 : (money <= (capacity + 1 ))) (PreH15 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH16 : (0 <= main_cost)) (PreH17 : (main_cost <= 1000)) (PreH18 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH19 : (0 <= main_value)) (PreH20 : (main_value <= 50000)) (PreH21 : (0 <= first_cost)) (PreH22 : (first_cost <= 3201)) (PreH23 : (0 <= second_cost)) (PreH24 : (second_cost <= 3201)) (PreH25 : (0 <= first_value)) (PreH26 : (first_value <= 50000)) (PreH27 : (0 <= second_value)) (PreH28 : (second_value <= 50000)) (PreH29 : (has_main = 0)) (PreH30 : ((Znth 2 (Znth item data inhabitant) 0) <> 0)) (PreH31 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH32 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (money <= capacity) ”
  &&  “ (1 <= budget) ”
  &&  “ (budget <= 32000) ”
  &&  “ (1 <= item_count) ”
  &&  “ (item_count <= 60) ”
  &&  “ (capacity = (budget ÷ 10 )) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 3200) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0)))) ”
  &&  “ forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0)) ”
  &&  “ (0 <= item) ”
  &&  “ (item < item_count) ”
  &&  “ (0 <= money) ”
  &&  “ (money <= (capacity + 1 )) ”
  &&  “ (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 )) ”
  &&  “ (0 <= main_cost) ”
  &&  “ (main_cost <= 1000) ”
  &&  “ (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) )) ”
  &&  “ (0 <= main_value) ”
  &&  “ (main_value <= 50000) ”
  &&  “ (0 <= first_cost) ”
  &&  “ (first_cost <= 3201) ”
  &&  “ (0 <= second_cost) ”
  &&  “ (second_cost <= 3201) ”
  &&  “ (0 <= first_value) ”
  &&  “ (first_value <= 50000) ”
  &&  “ (0 <= second_value) ”
  &&  “ (second_value <= 50000) ”
  &&  “ (has_main = 0) ”
  &&  “ ((Znth 2 (Znth item data inhabitant) 0) <> 0) ”
  &&  “ (ShoppingTable data table item_count capacity (item + 1 ) money ) ”
  &&  “ forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r )))) ”
  &&  ((((dp + (item * (3201 * sizeof(INT)))) + (money * sizeof(INT)))) # Int  |-> ((@Znth Z) (money) ((Znth item table inhabitant)) (0)))
  **  (IntArray.missing_i (dp + (item * (3201 * sizeof(INT)))) money 0 3201 (Znth item table inhabitant) )
  **  (IntArray2.missing_i dp item 0 61 3201 table )
  **  (IntArray2.full items 60 3 data )
.

Definition maximize_shopping_value_partial_solve_wit_14 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (money <= capacity)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item < item_count)) (PreH13 : (0 <= money)) (PreH14 : (money <= (capacity + 1 ))) (PreH15 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH16 : (0 <= main_cost)) (PreH17 : (main_cost <= 1000)) (PreH18 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH19 : (0 <= main_value)) (PreH20 : (main_value <= 50000)) (PreH21 : (0 <= first_cost)) (PreH22 : (first_cost <= 3201)) (PreH23 : (0 <= second_cost)) (PreH24 : (second_cost <= 3201)) (PreH25 : (0 <= first_value)) (PreH26 : (first_value <= 50000)) (PreH27 : (0 <= second_value)) (PreH28 : (second_value <= 50000)) (PreH29 : (has_main = 1)) (PreH30 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH31 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH32 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH33 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (money <= capacity) ”
  &&  “ (1 <= budget) ”
  &&  “ (budget <= 32000) ”
  &&  “ (1 <= item_count) ”
  &&  “ (item_count <= 60) ”
  &&  “ (capacity = (budget ÷ 10 )) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 3200) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0)))) ”
  &&  “ forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0)) ”
  &&  “ (0 <= item) ”
  &&  “ (item < item_count) ”
  &&  “ (0 <= money) ”
  &&  “ (money <= (capacity + 1 )) ”
  &&  “ (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 )) ”
  &&  “ (0 <= main_cost) ”
  &&  “ (main_cost <= 1000) ”
  &&  “ (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) )) ”
  &&  “ (0 <= main_value) ”
  &&  “ (main_value <= 50000) ”
  &&  “ (0 <= first_cost) ”
  &&  “ (first_cost <= 3201) ”
  &&  “ (0 <= second_cost) ”
  &&  “ (second_cost <= 3201) ”
  &&  “ (0 <= first_value) ”
  &&  “ (first_value <= 50000) ”
  &&  “ (0 <= second_value) ”
  &&  “ (second_value <= 50000) ”
  &&  “ (has_main = 1) ”
  &&  “ ((Znth 2 (Znth item data inhabitant) 0) = 0) ”
  &&  “ (ShoppingAttachments data item item_count first_cost first_value second_cost second_value ) ”
  &&  “ (ShoppingTable data table item_count capacity (item + 1 ) money ) ”
  &&  “ forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r )))) ”
  &&  ((((dp + (item * (3201 * sizeof(INT)))) + (money * sizeof(INT)))) # Int  |-> ((@Znth Z) (money) ((Znth item table inhabitant)) (0)))
  **  (IntArray.missing_i (dp + (item * (3201 * sizeof(INT)))) money 0 3201 (Znth item table inhabitant) )
  **  (IntArray2.missing_i dp item 0 61 3201 table )
  **  (IntArray2.full items 60 3 data )
.

Definition maximize_shopping_value_partial_solve_wit_15 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : ((main_cost + second_cost ) <= money)) (PreH2 : (option_2 = 2)) (PreH3 : (option_2 <> 3)) (PreH4 : (option_2 <> 1)) (PreH5 : (option_2 < 4)) (PreH6 : (1 <= budget)) (PreH7 : (budget <= 32000)) (PreH8 : (1 <= item_count)) (PreH9 : (item_count <= 60)) (PreH10 : (capacity = (budget ÷ 10 ))) (PreH11 : (0 <= capacity)) (PreH12 : (capacity <= 3200)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH14 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH15 : (0 <= item)) (PreH16 : (item < item_count)) (PreH17 : (0 <= money)) (PreH18 : (money <= capacity)) (PreH19 : (0 <= option_2)) (PreH20 : (option_2 <= 4)) (PreH21 : (0 <= best)) (PreH22 : (best <= (150000 * (item + 1 ) ))) (PreH23 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH24 : (0 <= main_cost)) (PreH25 : (main_cost <= 1000)) (PreH26 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH27 : (0 <= main_value)) (PreH28 : (main_value <= 50000)) (PreH29 : (0 <= first_cost)) (PreH30 : (first_cost <= 3201)) (PreH31 : (0 <= second_cost)) (PreH32 : (second_cost <= 3201)) (PreH33 : (0 <= first_value)) (PreH34 : (first_value <= 50000)) (PreH35 : (0 <= second_value)) (PreH36 : (second_value <= 50000)) (PreH37 : (has_main = 1)) (PreH38 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH39 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH40 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH41 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH42 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ ((main_cost + second_cost ) <= money) ”
  &&  “ (option_2 = 2) ”
  &&  “ (option_2 <> 3) ”
  &&  “ (option_2 <> 1) ”
  &&  “ (option_2 < 4) ”
  &&  “ (1 <= budget) ”
  &&  “ (budget <= 32000) ”
  &&  “ (1 <= item_count) ”
  &&  “ (item_count <= 60) ”
  &&  “ (capacity = (budget ÷ 10 )) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 3200) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0)))) ”
  &&  “ forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0)) ”
  &&  “ (0 <= item) ”
  &&  “ (item < item_count) ”
  &&  “ (0 <= money) ”
  &&  “ (money <= capacity) ”
  &&  “ (0 <= option_2) ”
  &&  “ (option_2 <= 4) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= (150000 * (item + 1 ) )) ”
  &&  “ (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 )) ”
  &&  “ (0 <= main_cost) ”
  &&  “ (main_cost <= 1000) ”
  &&  “ (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) )) ”
  &&  “ (0 <= main_value) ”
  &&  “ (main_value <= 50000) ”
  &&  “ (0 <= first_cost) ”
  &&  “ (first_cost <= 3201) ”
  &&  “ (0 <= second_cost) ”
  &&  “ (second_cost <= 3201) ”
  &&  “ (0 <= first_value) ”
  &&  “ (first_value <= 50000) ”
  &&  “ (0 <= second_value) ”
  &&  “ (second_value <= 50000) ”
  &&  “ (has_main = 1) ”
  &&  “ ((Znth 2 (Znth item data inhabitant) 0) = 0) ”
  &&  “ (ShoppingAttachments data item item_count first_cost first_value second_cost second_value ) ”
  &&  “ (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best ) ”
  &&  “ (ShoppingTable data table item_count capacity (item + 1 ) money ) ”
  &&  “ forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r )))) ”
  &&  ((((dp + (item * (3201 * sizeof(INT)))) + ((money - (main_cost + second_cost ) ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((money - (main_cost + second_cost ) )) ((Znth item table inhabitant)) (0)))
  **  (IntArray.missing_i (dp + (item * (3201 * sizeof(INT)))) (money - (main_cost + second_cost ) ) 0 3201 (Znth item table inhabitant) )
  **  (IntArray2.missing_i dp item 0 61 3201 table )
  **  (IntArray2.full items 60 3 data )
.

Definition maximize_shopping_value_partial_solve_wit_16 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (((main_cost + first_cost ) + second_cost ) <= money)) (PreH2 : (option_2 = 3)) (PreH3 : (option_2 <> 2)) (PreH4 : (option_2 = 3)) (PreH5 : (option_2 <> 1)) (PreH6 : (option_2 < 4)) (PreH7 : (1 <= budget)) (PreH8 : (budget <= 32000)) (PreH9 : (1 <= item_count)) (PreH10 : (item_count <= 60)) (PreH11 : (capacity = (budget ÷ 10 ))) (PreH12 : (0 <= capacity)) (PreH13 : (capacity <= 3200)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH15 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH16 : (0 <= item)) (PreH17 : (item < item_count)) (PreH18 : (0 <= money)) (PreH19 : (money <= capacity)) (PreH20 : (0 <= option_2)) (PreH21 : (option_2 <= 4)) (PreH22 : (0 <= best)) (PreH23 : (best <= (150000 * (item + 1 ) ))) (PreH24 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH25 : (0 <= main_cost)) (PreH26 : (main_cost <= 1000)) (PreH27 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH28 : (0 <= main_value)) (PreH29 : (main_value <= 50000)) (PreH30 : (0 <= first_cost)) (PreH31 : (first_cost <= 3201)) (PreH32 : (0 <= second_cost)) (PreH33 : (second_cost <= 3201)) (PreH34 : (0 <= first_value)) (PreH35 : (first_value <= 50000)) (PreH36 : (0 <= second_value)) (PreH37 : (second_value <= 50000)) (PreH38 : (has_main = 1)) (PreH39 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH40 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH41 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH42 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH43 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (((main_cost + first_cost ) + second_cost ) <= money) ”
  &&  “ (option_2 = 3) ”
  &&  “ (option_2 <> 2) ”
  &&  “ (option_2 = 3) ”
  &&  “ (option_2 <> 1) ”
  &&  “ (option_2 < 4) ”
  &&  “ (1 <= budget) ”
  &&  “ (budget <= 32000) ”
  &&  “ (1 <= item_count) ”
  &&  “ (item_count <= 60) ”
  &&  “ (capacity = (budget ÷ 10 )) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 3200) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0)))) ”
  &&  “ forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0)) ”
  &&  “ (0 <= item) ”
  &&  “ (item < item_count) ”
  &&  “ (0 <= money) ”
  &&  “ (money <= capacity) ”
  &&  “ (0 <= option_2) ”
  &&  “ (option_2 <= 4) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= (150000 * (item + 1 ) )) ”
  &&  “ (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 )) ”
  &&  “ (0 <= main_cost) ”
  &&  “ (main_cost <= 1000) ”
  &&  “ (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) )) ”
  &&  “ (0 <= main_value) ”
  &&  “ (main_value <= 50000) ”
  &&  “ (0 <= first_cost) ”
  &&  “ (first_cost <= 3201) ”
  &&  “ (0 <= second_cost) ”
  &&  “ (second_cost <= 3201) ”
  &&  “ (0 <= first_value) ”
  &&  “ (first_value <= 50000) ”
  &&  “ (0 <= second_value) ”
  &&  “ (second_value <= 50000) ”
  &&  “ (has_main = 1) ”
  &&  “ ((Znth 2 (Znth item data inhabitant) 0) = 0) ”
  &&  “ (ShoppingAttachments data item item_count first_cost first_value second_cost second_value ) ”
  &&  “ (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best ) ”
  &&  “ (ShoppingTable data table item_count capacity (item + 1 ) money ) ”
  &&  “ forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r )))) ”
  &&  ((((dp + (item * (3201 * sizeof(INT)))) + ((money - ((main_cost + first_cost ) + second_cost ) ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((money - ((main_cost + first_cost ) + second_cost ) )) ((Znth item table inhabitant)) (0)))
  **  (IntArray.missing_i (dp + (item * (3201 * sizeof(INT)))) (money - ((main_cost + first_cost ) + second_cost ) ) 0 3201 (Znth item table inhabitant) )
  **  (IntArray2.missing_i dp item 0 61 3201 table )
  **  (IntArray2.full items 60 3 data )
.

Definition maximize_shopping_value_partial_solve_wit_17 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : ((main_cost + first_cost ) <= money)) (PreH2 : (option_2 <> 3)) (PreH3 : (option_2 <> 2)) (PreH4 : (option_2 = 1)) (PreH5 : (option_2 < 4)) (PreH6 : (1 <= budget)) (PreH7 : (budget <= 32000)) (PreH8 : (1 <= item_count)) (PreH9 : (item_count <= 60)) (PreH10 : (capacity = (budget ÷ 10 ))) (PreH11 : (0 <= capacity)) (PreH12 : (capacity <= 3200)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH14 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH15 : (0 <= item)) (PreH16 : (item < item_count)) (PreH17 : (0 <= money)) (PreH18 : (money <= capacity)) (PreH19 : (0 <= option_2)) (PreH20 : (option_2 <= 4)) (PreH21 : (0 <= best)) (PreH22 : (best <= (150000 * (item + 1 ) ))) (PreH23 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH24 : (0 <= main_cost)) (PreH25 : (main_cost <= 1000)) (PreH26 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH27 : (0 <= main_value)) (PreH28 : (main_value <= 50000)) (PreH29 : (0 <= first_cost)) (PreH30 : (first_cost <= 3201)) (PreH31 : (0 <= second_cost)) (PreH32 : (second_cost <= 3201)) (PreH33 : (0 <= first_value)) (PreH34 : (first_value <= 50000)) (PreH35 : (0 <= second_value)) (PreH36 : (second_value <= 50000)) (PreH37 : (has_main = 1)) (PreH38 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH39 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH40 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH41 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH42 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ ((main_cost + first_cost ) <= money) ”
  &&  “ (option_2 <> 3) ”
  &&  “ (option_2 <> 2) ”
  &&  “ (option_2 = 1) ”
  &&  “ (option_2 < 4) ”
  &&  “ (1 <= budget) ”
  &&  “ (budget <= 32000) ”
  &&  “ (1 <= item_count) ”
  &&  “ (item_count <= 60) ”
  &&  “ (capacity = (budget ÷ 10 )) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 3200) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0)))) ”
  &&  “ forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0)) ”
  &&  “ (0 <= item) ”
  &&  “ (item < item_count) ”
  &&  “ (0 <= money) ”
  &&  “ (money <= capacity) ”
  &&  “ (0 <= option_2) ”
  &&  “ (option_2 <= 4) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= (150000 * (item + 1 ) )) ”
  &&  “ (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 )) ”
  &&  “ (0 <= main_cost) ”
  &&  “ (main_cost <= 1000) ”
  &&  “ (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) )) ”
  &&  “ (0 <= main_value) ”
  &&  “ (main_value <= 50000) ”
  &&  “ (0 <= first_cost) ”
  &&  “ (first_cost <= 3201) ”
  &&  “ (0 <= second_cost) ”
  &&  “ (second_cost <= 3201) ”
  &&  “ (0 <= first_value) ”
  &&  “ (first_value <= 50000) ”
  &&  “ (0 <= second_value) ”
  &&  “ (second_value <= 50000) ”
  &&  “ (has_main = 1) ”
  &&  “ ((Znth 2 (Znth item data inhabitant) 0) = 0) ”
  &&  “ (ShoppingAttachments data item item_count first_cost first_value second_cost second_value ) ”
  &&  “ (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best ) ”
  &&  “ (ShoppingTable data table item_count capacity (item + 1 ) money ) ”
  &&  “ forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r )))) ”
  &&  ((((dp + (item * (3201 * sizeof(INT)))) + ((money - (main_cost + first_cost ) ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((money - (main_cost + first_cost ) )) ((Znth item table inhabitant)) (0)))
  **  (IntArray.missing_i (dp + (item * (3201 * sizeof(INT)))) (money - (main_cost + first_cost ) ) 0 3201 (Znth item table inhabitant) )
  **  (IntArray2.missing_i dp item 0 61 3201 table )
  **  (IntArray2.full items 60 3 data )
.

Definition maximize_shopping_value_partial_solve_wit_18 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (main_cost <= money)) (PreH2 : (option_2 <> 3)) (PreH3 : (option_2 <> 2)) (PreH4 : (option_2 <> 3)) (PreH5 : (option_2 <> 1)) (PreH6 : (option_2 < 4)) (PreH7 : (1 <= budget)) (PreH8 : (budget <= 32000)) (PreH9 : (1 <= item_count)) (PreH10 : (item_count <= 60)) (PreH11 : (capacity = (budget ÷ 10 ))) (PreH12 : (0 <= capacity)) (PreH13 : (capacity <= 3200)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH15 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH16 : (0 <= item)) (PreH17 : (item < item_count)) (PreH18 : (0 <= money)) (PreH19 : (money <= capacity)) (PreH20 : (0 <= option_2)) (PreH21 : (option_2 <= 4)) (PreH22 : (0 <= best)) (PreH23 : (best <= (150000 * (item + 1 ) ))) (PreH24 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH25 : (0 <= main_cost)) (PreH26 : (main_cost <= 1000)) (PreH27 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH28 : (0 <= main_value)) (PreH29 : (main_value <= 50000)) (PreH30 : (0 <= first_cost)) (PreH31 : (first_cost <= 3201)) (PreH32 : (0 <= second_cost)) (PreH33 : (second_cost <= 3201)) (PreH34 : (0 <= first_value)) (PreH35 : (first_value <= 50000)) (PreH36 : (0 <= second_value)) (PreH37 : (second_value <= 50000)) (PreH38 : (has_main = 1)) (PreH39 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH40 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH41 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH42 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH43 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (main_cost <= money) ”
  &&  “ (option_2 <> 3) ”
  &&  “ (option_2 <> 2) ”
  &&  “ (option_2 <> 3) ”
  &&  “ (option_2 <> 1) ”
  &&  “ (option_2 < 4) ”
  &&  “ (1 <= budget) ”
  &&  “ (budget <= 32000) ”
  &&  “ (1 <= item_count) ”
  &&  “ (item_count <= 60) ”
  &&  “ (capacity = (budget ÷ 10 )) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 3200) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0)))) ”
  &&  “ forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0)) ”
  &&  “ (0 <= item) ”
  &&  “ (item < item_count) ”
  &&  “ (0 <= money) ”
  &&  “ (money <= capacity) ”
  &&  “ (0 <= option_2) ”
  &&  “ (option_2 <= 4) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= (150000 * (item + 1 ) )) ”
  &&  “ (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 )) ”
  &&  “ (0 <= main_cost) ”
  &&  “ (main_cost <= 1000) ”
  &&  “ (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) )) ”
  &&  “ (0 <= main_value) ”
  &&  “ (main_value <= 50000) ”
  &&  “ (0 <= first_cost) ”
  &&  “ (first_cost <= 3201) ”
  &&  “ (0 <= second_cost) ”
  &&  “ (second_cost <= 3201) ”
  &&  “ (0 <= first_value) ”
  &&  “ (first_value <= 50000) ”
  &&  “ (0 <= second_value) ”
  &&  “ (second_value <= 50000) ”
  &&  “ (has_main = 1) ”
  &&  “ ((Znth 2 (Znth item data inhabitant) 0) = 0) ”
  &&  “ (ShoppingAttachments data item item_count first_cost first_value second_cost second_value ) ”
  &&  “ (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best ) ”
  &&  “ (ShoppingTable data table item_count capacity (item + 1 ) money ) ”
  &&  “ forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r )))) ”
  &&  ((((dp + (item * (3201 * sizeof(INT)))) + ((money - main_cost ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((money - main_cost )) ((Znth item table inhabitant)) (0)))
  **  (IntArray.missing_i (dp + (item * (3201 * sizeof(INT)))) (money - main_cost ) 0 3201 (Znth item table inhabitant) )
  **  (IntArray2.missing_i dp item 0 61 3201 table )
  **  (IntArray2.full items 60 3 data )
.

Definition maximize_shopping_value_partial_solve_wit_19 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (option_2: Z) (best: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (option_2 >= 4)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item < item_count)) (PreH13 : (0 <= money)) (PreH14 : (money <= capacity)) (PreH15 : (0 <= option_2)) (PreH16 : (option_2 <= 4)) (PreH17 : (0 <= best)) (PreH18 : (best <= (150000 * (item + 1 ) ))) (PreH19 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH20 : (0 <= main_cost)) (PreH21 : (main_cost <= 1000)) (PreH22 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH23 : (0 <= main_value)) (PreH24 : (main_value <= 50000)) (PreH25 : (0 <= first_cost)) (PreH26 : (first_cost <= 3201)) (PreH27 : (0 <= second_cost)) (PreH28 : (second_cost <= 3201)) (PreH29 : (0 <= first_value)) (PreH30 : (first_value <= 50000)) (PreH31 : (0 <= second_value)) (PreH32 : (second_value <= 50000)) (PreH33 : (has_main = 1)) (PreH34 : ((Znth 2 (Znth item data inhabitant) 0) = 0)) (PreH35 : (ShoppingAttachments data item item_count first_cost first_value second_cost second_value )) (PreH36 : (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best )) (PreH37 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH38 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (option_2 >= 4) ”
  &&  “ (1 <= budget) ”
  &&  “ (budget <= 32000) ”
  &&  “ (1 <= item_count) ”
  &&  “ (item_count <= 60) ”
  &&  “ (capacity = (budget ÷ 10 )) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 3200) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0)))) ”
  &&  “ forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0)) ”
  &&  “ (0 <= item) ”
  &&  “ (item < item_count) ”
  &&  “ (0 <= money) ”
  &&  “ (money <= capacity) ”
  &&  “ (0 <= option_2) ”
  &&  “ (option_2 <= 4) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= (150000 * (item + 1 ) )) ”
  &&  “ (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 )) ”
  &&  “ (0 <= main_cost) ”
  &&  “ (main_cost <= 1000) ”
  &&  “ (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) )) ”
  &&  “ (0 <= main_value) ”
  &&  “ (main_value <= 50000) ”
  &&  “ (0 <= first_cost) ”
  &&  “ (first_cost <= 3201) ”
  &&  “ (0 <= second_cost) ”
  &&  “ (second_cost <= 3201) ”
  &&  “ (0 <= first_value) ”
  &&  “ (first_value <= 50000) ”
  &&  “ (0 <= second_value) ”
  &&  “ (second_value <= 50000) ”
  &&  “ (has_main = 1) ”
  &&  “ ((Znth 2 (Znth item data inhabitant) 0) = 0) ”
  &&  “ (ShoppingAttachments data item item_count first_cost first_value second_cost second_value ) ”
  &&  “ (ShoppingGroupMaximum (Znth item table inhabitant) money option_2 main_cost main_value first_cost first_value second_cost second_value best ) ”
  &&  “ (ShoppingTable data table item_count capacity (item + 1 ) money ) ”
  &&  “ forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r )))) ”
  &&  ((((dp + ((item + 1 ) * (3201 * sizeof(INT)))) + (money * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i (dp + ((item + 1 ) * (3201 * sizeof(INT)))) money 0 3201 (Znth (item + 1 ) table inhabitant) )
  **  (IntArray2.missing_i dp (item + 1 ) 0 61 3201 table )
  **  (IntArray2.full items 60 3 data )
.

Definition maximize_shopping_value_partial_solve_wit_20 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z) (money: Z) (main_cost: Z) (main_value: Z) (first_cost: Z) (second_cost: Z) (first_value: Z) (second_value: Z) (has_main: Z)  `(Inhabited (@list Z)) (PreH1 : (money <= capacity)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item < item_count)) (PreH13 : (0 <= money)) (PreH14 : (money <= (capacity + 1 ))) (PreH15 : (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 ))) (PreH16 : (0 <= main_cost)) (PreH17 : (main_cost <= 1000)) (PreH18 : (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) ))) (PreH19 : (0 <= main_value)) (PreH20 : (main_value <= 50000)) (PreH21 : (0 <= first_cost)) (PreH22 : (first_cost <= 3201)) (PreH23 : (0 <= second_cost)) (PreH24 : (second_cost <= 3201)) (PreH25 : (0 <= first_value)) (PreH26 : (first_value <= 50000)) (PreH27 : (0 <= second_value)) (PreH28 : (second_value <= 50000)) (PreH29 : (has_main = 0)) (PreH30 : ((Znth 2 (Znth item data inhabitant) 0) <> 0)) (PreH31 : (ShoppingTable data table item_count capacity (item + 1 ) money )) (PreH32 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))) (PreH33 : (has_main = 0)),
  (IntArray2.full dp 61 3201 table )
  **  (IntArray2.full items 60 3 data )
|--
  “ (money <= capacity) ”
  &&  “ (1 <= budget) ”
  &&  “ (budget <= 32000) ”
  &&  “ (1 <= item_count) ”
  &&  “ (item_count <= 60) ”
  &&  “ (capacity = (budget ÷ 10 )) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 3200) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0)))) ”
  &&  “ forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0)) ”
  &&  “ (0 <= item) ”
  &&  “ (item < item_count) ”
  &&  “ (0 <= money) ”
  &&  “ (money <= (capacity + 1 )) ”
  &&  “ (main_cost = ((Znth 0 (Znth item data inhabitant) 0) ÷ 10 )) ”
  &&  “ (0 <= main_cost) ”
  &&  “ (main_cost <= 1000) ”
  &&  “ (main_value = ((Znth 0 (Znth item data inhabitant) 0) * (Znth 1 (Znth item data inhabitant) 0) )) ”
  &&  “ (0 <= main_value) ”
  &&  “ (main_value <= 50000) ”
  &&  “ (0 <= first_cost) ”
  &&  “ (first_cost <= 3201) ”
  &&  “ (0 <= second_cost) ”
  &&  “ (second_cost <= 3201) ”
  &&  “ (0 <= first_value) ”
  &&  “ (first_value <= 50000) ”
  &&  “ (0 <= second_value) ”
  &&  “ (second_value <= 50000) ”
  &&  “ (has_main = 0) ”
  &&  “ ((Znth 2 (Znth item data inhabitant) 0) <> 0) ”
  &&  “ (ShoppingTable data table item_count capacity (item + 1 ) money ) ”
  &&  “ forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= (item + 1 ))) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < (item + 1 )) \/ (m < money))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r )))) ”
  &&  “ (has_main = 0) ”
  &&  ((((dp + ((item + 1 ) * (3201 * sizeof(INT)))) + (money * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i (dp + ((item + 1 ) * (3201 * sizeof(INT)))) money 0 3201 (Znth (item + 1 ) table inhabitant) )
  **  (IntArray2.missing_i dp (item + 1 ) 0 61 3201 table )
  **  (IntArray2.full items 60 3 data )
.

Definition maximize_shopping_value_partial_solve_wit_21 :=
forall (data: (@list (@list Z))) (budget: Z) (item_count: Z) (items: Z) (dp: Z) (table: (@list (@list Z))) (capacity: Z) (item: Z)  `(Inhabited (@list Z)) (PreH1 : (item >= item_count)) (PreH2 : (1 <= budget)) (PreH3 : (budget <= 32000)) (PreH4 : (1 <= item_count)) (PreH5 : (item_count <= 60)) (PreH6 : (capacity = (budget ÷ 10 ))) (PreH7 : (0 <= capacity)) (PreH8 : (capacity <= 3200)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0))))) (PreH10 : forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0))) (PreH11 : (0 <= item)) (PreH12 : (item <= item_count)) (PreH13 : (ShoppingTable data table item_count capacity item (capacity + 1 ) )) (PreH14 : forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r ))))),
  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )
|--
  “ (item >= item_count) ”
  &&  “ (1 <= budget) ”
  &&  “ (budget <= 32000) ”
  &&  “ (1 <= item_count) ”
  &&  “ (item_count <= 60) ”
  &&  “ (capacity = (budget ÷ 10 )) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 3200) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0)))) ”
  &&  “ forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0)) ”
  &&  “ (0 <= item) ”
  &&  “ (item <= item_count) ”
  &&  “ (ShoppingTable data table item_count capacity item (capacity + 1 ) ) ”
  &&  “ forall (r : Z), forall (m : Z), ((((((0 <= r) /\ (r <= item)) /\ (0 <= m)) /\ (m <= capacity)) /\ ((r < item) \/ (m < (capacity + 1 )))) -> ((0 <= (Znth m (Znth r table inhabitant) 0)) /\ ((Znth m (Znth r table inhabitant) 0) <= (150000 * r )))) ”
  &&  ((((dp + (item_count * (3201 * sizeof(INT)))) + (capacity * sizeof(INT)))) # Int  |-> ((@Znth Z) (capacity) ((Znth item_count table inhabitant)) (0)))
  **  (IntArray.missing_i (dp + (item_count * (3201 * sizeof(INT)))) capacity 0 3201 (Znth item_count table inhabitant) )
  **  (IntArray2.missing_i dp item_count 0 61 3201 table )
  **  (IntArray2.full items 60 3 data )
.

Module Type VC_Correct.

Include array2_Strategy_Correct.

Axiom proof_of_maximize_shopping_value_safety_wit_1 : maximize_shopping_value_safety_wit_1.
Axiom proof_of_maximize_shopping_value_safety_wit_2 : maximize_shopping_value_safety_wit_2.
Axiom proof_of_maximize_shopping_value_safety_wit_3 : maximize_shopping_value_safety_wit_3.
Axiom proof_of_maximize_shopping_value_safety_wit_4 : maximize_shopping_value_safety_wit_4.
Axiom proof_of_maximize_shopping_value_safety_wit_5 : maximize_shopping_value_safety_wit_5.
Axiom proof_of_maximize_shopping_value_safety_wit_6 : maximize_shopping_value_safety_wit_6.
Axiom proof_of_maximize_shopping_value_safety_wit_7 : maximize_shopping_value_safety_wit_7.
Axiom proof_of_maximize_shopping_value_safety_wit_8 : maximize_shopping_value_safety_wit_8.
Axiom proof_of_maximize_shopping_value_safety_wit_9 : maximize_shopping_value_safety_wit_9.
Axiom proof_of_maximize_shopping_value_safety_wit_10 : maximize_shopping_value_safety_wit_10.
Axiom proof_of_maximize_shopping_value_safety_wit_11 : maximize_shopping_value_safety_wit_11.
Axiom proof_of_maximize_shopping_value_safety_wit_12 : maximize_shopping_value_safety_wit_12.
Axiom proof_of_maximize_shopping_value_safety_wit_13 : maximize_shopping_value_safety_wit_13.
Axiom proof_of_maximize_shopping_value_safety_wit_14 : maximize_shopping_value_safety_wit_14.
Axiom proof_of_maximize_shopping_value_safety_wit_15 : maximize_shopping_value_safety_wit_15.
Axiom proof_of_maximize_shopping_value_safety_wit_16 : maximize_shopping_value_safety_wit_16.
Axiom proof_of_maximize_shopping_value_safety_wit_17 : maximize_shopping_value_safety_wit_17.
Axiom proof_of_maximize_shopping_value_safety_wit_18 : maximize_shopping_value_safety_wit_18.
Axiom proof_of_maximize_shopping_value_safety_wit_19 : maximize_shopping_value_safety_wit_19.
Axiom proof_of_maximize_shopping_value_safety_wit_20 : maximize_shopping_value_safety_wit_20.
Axiom proof_of_maximize_shopping_value_safety_wit_21 : maximize_shopping_value_safety_wit_21.
Axiom proof_of_maximize_shopping_value_safety_wit_22 : maximize_shopping_value_safety_wit_22.
Axiom proof_of_maximize_shopping_value_safety_wit_23 : maximize_shopping_value_safety_wit_23.
Axiom proof_of_maximize_shopping_value_safety_wit_24 : maximize_shopping_value_safety_wit_24.
Axiom proof_of_maximize_shopping_value_safety_wit_25 : maximize_shopping_value_safety_wit_25.
Axiom proof_of_maximize_shopping_value_safety_wit_26 : maximize_shopping_value_safety_wit_26.
Axiom proof_of_maximize_shopping_value_safety_wit_27 : maximize_shopping_value_safety_wit_27.
Axiom proof_of_maximize_shopping_value_safety_wit_28 : maximize_shopping_value_safety_wit_28.
Axiom proof_of_maximize_shopping_value_safety_wit_29 : maximize_shopping_value_safety_wit_29.
Axiom proof_of_maximize_shopping_value_safety_wit_30 : maximize_shopping_value_safety_wit_30.
Axiom proof_of_maximize_shopping_value_safety_wit_31 : maximize_shopping_value_safety_wit_31.
Axiom proof_of_maximize_shopping_value_safety_wit_32 : maximize_shopping_value_safety_wit_32.
Axiom proof_of_maximize_shopping_value_safety_wit_33 : maximize_shopping_value_safety_wit_33.
Axiom proof_of_maximize_shopping_value_safety_wit_34 : maximize_shopping_value_safety_wit_34.
Axiom proof_of_maximize_shopping_value_safety_wit_35 : maximize_shopping_value_safety_wit_35.
Axiom proof_of_maximize_shopping_value_safety_wit_36 : maximize_shopping_value_safety_wit_36.
Axiom proof_of_maximize_shopping_value_safety_wit_37 : maximize_shopping_value_safety_wit_37.
Axiom proof_of_maximize_shopping_value_safety_wit_38 : maximize_shopping_value_safety_wit_38.
Axiom proof_of_maximize_shopping_value_safety_wit_39 : maximize_shopping_value_safety_wit_39.
Axiom proof_of_maximize_shopping_value_safety_wit_40 : maximize_shopping_value_safety_wit_40.
Axiom proof_of_maximize_shopping_value_safety_wit_41 : maximize_shopping_value_safety_wit_41.
Axiom proof_of_maximize_shopping_value_safety_wit_42 : maximize_shopping_value_safety_wit_42.
Axiom proof_of_maximize_shopping_value_safety_wit_43 : maximize_shopping_value_safety_wit_43.
Axiom proof_of_maximize_shopping_value_safety_wit_44 : maximize_shopping_value_safety_wit_44.
Axiom proof_of_maximize_shopping_value_safety_wit_45 : maximize_shopping_value_safety_wit_45.
Axiom proof_of_maximize_shopping_value_safety_wit_46 : maximize_shopping_value_safety_wit_46.
Axiom proof_of_maximize_shopping_value_safety_wit_47 : maximize_shopping_value_safety_wit_47.
Axiom proof_of_maximize_shopping_value_safety_wit_48 : maximize_shopping_value_safety_wit_48.
Axiom proof_of_maximize_shopping_value_safety_wit_49 : maximize_shopping_value_safety_wit_49.
Axiom proof_of_maximize_shopping_value_safety_wit_50 : maximize_shopping_value_safety_wit_50.
Axiom proof_of_maximize_shopping_value_safety_wit_51 : maximize_shopping_value_safety_wit_51.
Axiom proof_of_maximize_shopping_value_safety_wit_52 : maximize_shopping_value_safety_wit_52.
Axiom proof_of_maximize_shopping_value_safety_wit_53 : maximize_shopping_value_safety_wit_53.
Axiom proof_of_maximize_shopping_value_safety_wit_54 : maximize_shopping_value_safety_wit_54.
Axiom proof_of_maximize_shopping_value_safety_wit_55 : maximize_shopping_value_safety_wit_55.
Axiom proof_of_maximize_shopping_value_safety_wit_56 : maximize_shopping_value_safety_wit_56.
Axiom proof_of_maximize_shopping_value_safety_wit_57 : maximize_shopping_value_safety_wit_57.
Axiom proof_of_maximize_shopping_value_safety_wit_58 : maximize_shopping_value_safety_wit_58.
Axiom proof_of_maximize_shopping_value_safety_wit_59 : maximize_shopping_value_safety_wit_59.
Axiom proof_of_maximize_shopping_value_safety_wit_60 : maximize_shopping_value_safety_wit_60.
Axiom proof_of_maximize_shopping_value_safety_wit_61 : maximize_shopping_value_safety_wit_61.
Axiom proof_of_maximize_shopping_value_safety_wit_62 : maximize_shopping_value_safety_wit_62.
Axiom proof_of_maximize_shopping_value_safety_wit_63 : maximize_shopping_value_safety_wit_63.
Axiom proof_of_maximize_shopping_value_safety_wit_64 : maximize_shopping_value_safety_wit_64.
Axiom proof_of_maximize_shopping_value_safety_wit_65 : maximize_shopping_value_safety_wit_65.
Axiom proof_of_maximize_shopping_value_safety_wit_66 : maximize_shopping_value_safety_wit_66.
Axiom proof_of_maximize_shopping_value_safety_wit_67 : maximize_shopping_value_safety_wit_67.
Axiom proof_of_maximize_shopping_value_safety_wit_68 : maximize_shopping_value_safety_wit_68.
Axiom proof_of_maximize_shopping_value_safety_wit_69 : maximize_shopping_value_safety_wit_69.
Axiom proof_of_maximize_shopping_value_safety_wit_70 : maximize_shopping_value_safety_wit_70.
Axiom proof_of_maximize_shopping_value_safety_wit_71 : maximize_shopping_value_safety_wit_71.
Axiom proof_of_maximize_shopping_value_safety_wit_72 : maximize_shopping_value_safety_wit_72.
Axiom proof_of_maximize_shopping_value_safety_wit_73 : maximize_shopping_value_safety_wit_73.
Axiom proof_of_maximize_shopping_value_safety_wit_74 : maximize_shopping_value_safety_wit_74.
Axiom proof_of_maximize_shopping_value_safety_wit_75 : maximize_shopping_value_safety_wit_75.
Axiom proof_of_maximize_shopping_value_safety_wit_76 : maximize_shopping_value_safety_wit_76.
Axiom proof_of_maximize_shopping_value_safety_wit_77 : maximize_shopping_value_safety_wit_77.
Axiom proof_of_maximize_shopping_value_safety_wit_78 : maximize_shopping_value_safety_wit_78.
Axiom proof_of_maximize_shopping_value_safety_wit_79 : maximize_shopping_value_safety_wit_79.
Axiom proof_of_maximize_shopping_value_safety_wit_80 : maximize_shopping_value_safety_wit_80.
Axiom proof_of_maximize_shopping_value_safety_wit_81 : maximize_shopping_value_safety_wit_81.
Axiom proof_of_maximize_shopping_value_safety_wit_82 : maximize_shopping_value_safety_wit_82.
Axiom proof_of_maximize_shopping_value_safety_wit_83 : maximize_shopping_value_safety_wit_83.
Axiom proof_of_maximize_shopping_value_safety_wit_84 : maximize_shopping_value_safety_wit_84.
Axiom proof_of_maximize_shopping_value_safety_wit_85 : maximize_shopping_value_safety_wit_85.
Axiom proof_of_maximize_shopping_value_safety_wit_86 : maximize_shopping_value_safety_wit_86.
Axiom proof_of_maximize_shopping_value_safety_wit_87 : maximize_shopping_value_safety_wit_87.
Axiom proof_of_maximize_shopping_value_safety_wit_88 : maximize_shopping_value_safety_wit_88.
Axiom proof_of_maximize_shopping_value_safety_wit_89 : maximize_shopping_value_safety_wit_89.
Axiom proof_of_maximize_shopping_value_safety_wit_90 : maximize_shopping_value_safety_wit_90.
Axiom proof_of_maximize_shopping_value_safety_wit_91 : maximize_shopping_value_safety_wit_91.
Axiom proof_of_maximize_shopping_value_safety_wit_92 : maximize_shopping_value_safety_wit_92.
Axiom proof_of_maximize_shopping_value_safety_wit_93 : maximize_shopping_value_safety_wit_93.
Axiom proof_of_maximize_shopping_value_safety_wit_94 : maximize_shopping_value_safety_wit_94.
Axiom proof_of_maximize_shopping_value_safety_wit_95 : maximize_shopping_value_safety_wit_95.
Axiom proof_of_maximize_shopping_value_safety_wit_96 : maximize_shopping_value_safety_wit_96.
Axiom proof_of_maximize_shopping_value_safety_wit_97 : maximize_shopping_value_safety_wit_97.
Axiom proof_of_maximize_shopping_value_safety_wit_98 : maximize_shopping_value_safety_wit_98.
Axiom proof_of_maximize_shopping_value_safety_wit_99 : maximize_shopping_value_safety_wit_99.
Axiom proof_of_maximize_shopping_value_safety_wit_100 : maximize_shopping_value_safety_wit_100.
Axiom proof_of_maximize_shopping_value_safety_wit_101 : maximize_shopping_value_safety_wit_101.
Axiom proof_of_maximize_shopping_value_safety_wit_102 : maximize_shopping_value_safety_wit_102.
Axiom proof_of_maximize_shopping_value_safety_wit_103 : maximize_shopping_value_safety_wit_103.
Axiom proof_of_maximize_shopping_value_safety_wit_104 : maximize_shopping_value_safety_wit_104.
Axiom proof_of_maximize_shopping_value_safety_wit_105 : maximize_shopping_value_safety_wit_105.
Axiom proof_of_maximize_shopping_value_safety_wit_106 : maximize_shopping_value_safety_wit_106.
Axiom proof_of_maximize_shopping_value_safety_wit_107 : maximize_shopping_value_safety_wit_107.
Axiom proof_of_maximize_shopping_value_safety_wit_108 : maximize_shopping_value_safety_wit_108.
Axiom proof_of_maximize_shopping_value_safety_wit_109 : maximize_shopping_value_safety_wit_109.
Axiom proof_of_maximize_shopping_value_safety_wit_110 : maximize_shopping_value_safety_wit_110.
Axiom proof_of_maximize_shopping_value_safety_wit_111 : maximize_shopping_value_safety_wit_111.
Axiom proof_of_maximize_shopping_value_safety_wit_112 : maximize_shopping_value_safety_wit_112.
Axiom proof_of_maximize_shopping_value_safety_wit_113 : maximize_shopping_value_safety_wit_113.
Axiom proof_of_maximize_shopping_value_safety_wit_114 : maximize_shopping_value_safety_wit_114.
Axiom proof_of_maximize_shopping_value_entail_wit_1 : maximize_shopping_value_entail_wit_1.
Axiom proof_of_maximize_shopping_value_entail_wit_2 : maximize_shopping_value_entail_wit_2.
Axiom proof_of_maximize_shopping_value_entail_wit_3 : maximize_shopping_value_entail_wit_3.
Axiom proof_of_maximize_shopping_value_entail_wit_4 : maximize_shopping_value_entail_wit_4.
Axiom proof_of_maximize_shopping_value_entail_wit_5_1 : maximize_shopping_value_entail_wit_5_1.
Axiom proof_of_maximize_shopping_value_entail_wit_5_2 : maximize_shopping_value_entail_wit_5_2.
Axiom proof_of_maximize_shopping_value_entail_wit_5_3 : maximize_shopping_value_entail_wit_5_3.
Axiom proof_of_maximize_shopping_value_entail_wit_6_1 : maximize_shopping_value_entail_wit_6_1.
Axiom proof_of_maximize_shopping_value_entail_wit_6_2 : maximize_shopping_value_entail_wit_6_2.
Axiom proof_of_maximize_shopping_value_entail_wit_7_1 : maximize_shopping_value_entail_wit_7_1.
Axiom proof_of_maximize_shopping_value_entail_wit_7_2 : maximize_shopping_value_entail_wit_7_2.
Axiom proof_of_maximize_shopping_value_entail_wit_8_1 : maximize_shopping_value_entail_wit_8_1.
Axiom proof_of_maximize_shopping_value_entail_wit_8_2 : maximize_shopping_value_entail_wit_8_2.
Axiom proof_of_maximize_shopping_value_entail_wit_9 : maximize_shopping_value_entail_wit_9.
Axiom proof_of_maximize_shopping_value_entail_wit_10_1 : maximize_shopping_value_entail_wit_10_1.
Axiom proof_of_maximize_shopping_value_entail_wit_10_2 : maximize_shopping_value_entail_wit_10_2.
Axiom proof_of_maximize_shopping_value_entail_wit_10_3 : maximize_shopping_value_entail_wit_10_3.
Axiom proof_of_maximize_shopping_value_entail_wit_10_4 : maximize_shopping_value_entail_wit_10_4.
Axiom proof_of_maximize_shopping_value_entail_wit_10_5 : maximize_shopping_value_entail_wit_10_5.
Axiom proof_of_maximize_shopping_value_entail_wit_10_6 : maximize_shopping_value_entail_wit_10_6.
Axiom proof_of_maximize_shopping_value_entail_wit_10_7 : maximize_shopping_value_entail_wit_10_7.
Axiom proof_of_maximize_shopping_value_entail_wit_10_8 : maximize_shopping_value_entail_wit_10_8.
Axiom proof_of_maximize_shopping_value_entail_wit_10_9 : maximize_shopping_value_entail_wit_10_9.
Axiom proof_of_maximize_shopping_value_entail_wit_10_10 : maximize_shopping_value_entail_wit_10_10.
Axiom proof_of_maximize_shopping_value_entail_wit_10_11 : maximize_shopping_value_entail_wit_10_11.
Axiom proof_of_maximize_shopping_value_entail_wit_10_12 : maximize_shopping_value_entail_wit_10_12.
Axiom proof_of_maximize_shopping_value_entail_wit_11_1 : maximize_shopping_value_entail_wit_11_1.
Axiom proof_of_maximize_shopping_value_entail_wit_11_2 : maximize_shopping_value_entail_wit_11_2.
Axiom proof_of_maximize_shopping_value_entail_wit_12_1 : maximize_shopping_value_entail_wit_12_1.
Axiom proof_of_maximize_shopping_value_entail_wit_12_2 : maximize_shopping_value_entail_wit_12_2.
Axiom proof_of_maximize_shopping_value_return_wit_1 : maximize_shopping_value_return_wit_1.
Axiom proof_of_maximize_shopping_value_partial_solve_wit_1 : maximize_shopping_value_partial_solve_wit_1.
Axiom proof_of_maximize_shopping_value_partial_solve_wit_2 : maximize_shopping_value_partial_solve_wit_2.
Axiom proof_of_maximize_shopping_value_partial_solve_wit_3 : maximize_shopping_value_partial_solve_wit_3.
Axiom proof_of_maximize_shopping_value_partial_solve_wit_4 : maximize_shopping_value_partial_solve_wit_4.
Axiom proof_of_maximize_shopping_value_partial_solve_wit_5 : maximize_shopping_value_partial_solve_wit_5.
Axiom proof_of_maximize_shopping_value_partial_solve_wit_6 : maximize_shopping_value_partial_solve_wit_6.
Axiom proof_of_maximize_shopping_value_partial_solve_wit_7 : maximize_shopping_value_partial_solve_wit_7.
Axiom proof_of_maximize_shopping_value_partial_solve_wit_8 : maximize_shopping_value_partial_solve_wit_8.
Axiom proof_of_maximize_shopping_value_partial_solve_wit_9 : maximize_shopping_value_partial_solve_wit_9.
Axiom proof_of_maximize_shopping_value_partial_solve_wit_10 : maximize_shopping_value_partial_solve_wit_10.
Axiom proof_of_maximize_shopping_value_partial_solve_wit_11 : maximize_shopping_value_partial_solve_wit_11.
Axiom proof_of_maximize_shopping_value_partial_solve_wit_12 : maximize_shopping_value_partial_solve_wit_12.
Axiom proof_of_maximize_shopping_value_partial_solve_wit_13 : maximize_shopping_value_partial_solve_wit_13.
Axiom proof_of_maximize_shopping_value_partial_solve_wit_14 : maximize_shopping_value_partial_solve_wit_14.
Axiom proof_of_maximize_shopping_value_partial_solve_wit_15 : maximize_shopping_value_partial_solve_wit_15.
Axiom proof_of_maximize_shopping_value_partial_solve_wit_16 : maximize_shopping_value_partial_solve_wit_16.
Axiom proof_of_maximize_shopping_value_partial_solve_wit_17 : maximize_shopping_value_partial_solve_wit_17.
Axiom proof_of_maximize_shopping_value_partial_solve_wit_18 : maximize_shopping_value_partial_solve_wit_18.
Axiom proof_of_maximize_shopping_value_partial_solve_wit_19 : maximize_shopping_value_partial_solve_wit_19.
Axiom proof_of_maximize_shopping_value_partial_solve_wit_20 : maximize_shopping_value_partial_solve_wit_20.
Axiom proof_of_maximize_shopping_value_partial_solve_wit_21 : maximize_shopping_value_partial_solve_wit_21.

End VC_Correct.
