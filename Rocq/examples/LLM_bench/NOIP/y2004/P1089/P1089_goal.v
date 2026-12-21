From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2004.P1089 Require Import P1089_c_program.
From SimpleC.EE.LLM_bench.NOIP.y2004.P1089 Require Import P1089_c_program_spec.
Import P1089_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2004.P1089.P1089_lib.
Local Open Scope sac_scope.

(*----- Function savings_plan -----*)

Definition savings_plan_safety_wit_1 :=
forall (budgets: (@list Z)) (budget: Z)  (PreH1 : ((@Forall Z) (Z.le (0)) budgets )) (PreH2 : ((@Forall Z) (Z.ge (349)) budgets )),
  ((( &( "cash" ) )) # Int  |->_)
  **  ((( &( "budget" ) )) # Ptr  |-> budget)
  **  (IntArray.full budget 12 budgets )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition savings_plan_safety_wit_2 :=
forall (budgets: (@list Z)) (budget: Z)  (PreH1 : ((@Forall Z) (Z.le (0)) budgets )) (PreH2 : ((@Forall Z) (Z.ge (349)) budgets )),
  ((( &( "savings" ) )) # Int  |->_)
  **  ((( &( "cash" ) )) # Int  |-> 0)
  **  ((( &( "budget" ) )) # Ptr  |-> budget)
  **  (IntArray.full budget 12 budgets )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition savings_plan_safety_wit_3 :=
forall (budgets: (@list Z)) (budget: Z)  (PreH1 : ((@Forall Z) (Z.le (0)) budgets )) (PreH2 : ((@Forall Z) (Z.ge (349)) budgets )),
  ((( &( "month" ) )) # Int  |->_)
  **  ((( &( "savings" ) )) # Int  |-> 0)
  **  ((( &( "cash" ) )) # Int  |-> 0)
  **  ((( &( "budget" ) )) # Ptr  |-> budget)
  **  (IntArray.full budget 12 budgets )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition savings_plan_safety_wit_4 :=
forall (budgets: (@list Z)) (budget: Z) (month: Z) (cash: Z) (savings: Z)  (PreH1 : (0 <= month)) (PreH2 : (month <= 12)) (PreH3 : (0 <= cash)) (PreH4 : (cash < 100)) (PreH5 : (0 <= savings)) (PreH6 : (savings <= (3 * month ))) (PreH7 : ((@Forall Z) (Z.le (0)) budgets )) (PreH8 : ((@Forall Z) (Z.ge (349)) budgets )) (PreH9 : (SavingsPrefix budgets month cash savings )),
  ((( &( "budget" ) )) # Ptr  |-> budget)
  **  ((( &( "month" ) )) # Int  |-> month)
  **  ((( &( "cash" ) )) # Int  |-> cash)
  **  ((( &( "savings" ) )) # Int  |-> savings)
  **  (IntArray.full budget 12 budgets )
|--
  “ (12 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 12) ”
.

Definition savings_plan_safety_wit_5 :=
(
forall (budgets: (@list Z)) (budget: Z) (month: Z) (cash: Z) (savings: Z)  (PreH1 : (month < 12)) (PreH2 : (0 <= month)) (PreH3 : (month <= 12)) (PreH4 : (0 <= cash)) (PreH5 : (cash < 100)) (PreH6 : (0 <= savings)) (PreH7 : (savings <= (3 * month ))) (PreH8 : ((@Forall Z) (Z.le (0)) budgets )) (PreH9 : ((@Forall Z) (Z.ge (349)) budgets )) (PreH10 : (SavingsPrefix budgets month cash savings )),
  (IntArray.full budget 12 budgets )
  **  ((( &( "budget" ) )) # Ptr  |-> budget)
  **  ((( &( "month" ) )) # Int  |-> month)
  **  ((( &( "cash" ) )) # Int  |-> cash)
  **  ((( &( "savings" ) )) # Int  |-> savings)
|--
  “ ((cash + (300 - (Znth month budgets 0) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (cash + (300 - (Znth month budgets 0) ) )) ”
) \/
(
forall (budgets: (@list Z)) (budget: Z) (month: Z) (cash: Z) (savings: Z)  (PreH1 : (month < 12)) (PreH2 : (0 <= month)) (PreH3 : (month <= 12)) (PreH4 : (0 <= cash)) (PreH5 : (cash < 100)) (PreH6 : (0 <= savings)) (PreH7 : (savings <= (3 * month ))) (PreH8 : ((@Forall Z) (Z.le (0)) budgets )) (PreH9 : ((@Forall Z) (Z.ge (349)) budgets )) (PreH10 : (SavingsPrefix budgets month cash savings )),
  (IntArray.full budget 12 budgets )
  **  ((( &( "budget" ) )) # Ptr  |-> budget)
  **  ((( &( "month" ) )) # Int  |-> month)
  **  ((( &( "cash" ) )) # Int  |-> cash)
  **  ((( &( "savings" ) )) # Int  |-> savings)
|--
  “ ((cash + (300 - (Znth month budgets 0) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (cash + (300 - (Znth month budgets 0) ) )) ”
).

Definition savings_plan_safety_wit_5_split_goal_1 :=
forall (budgets: (@list Z)) (budget: Z) (month: Z) (cash: Z) (savings: Z)  (PreH1 : (month < 12)) (PreH2 : (0 <= month)) (PreH3 : (month <= 12)) (PreH4 : (0 <= cash)) (PreH5 : (cash < 100)) (PreH6 : (0 <= savings)) (PreH7 : (savings <= (3 * month ))) (PreH8 : ((@Forall Z) (Z.le (0)) budgets )) (PreH9 : ((@Forall Z) (Z.ge (349)) budgets )) (PreH10 : (SavingsPrefix budgets month cash savings )),
  (IntArray.full budget 12 budgets )
  **  ((( &( "budget" ) )) # Ptr  |-> budget)
  **  ((( &( "month" ) )) # Int  |-> month)
  **  ((( &( "cash" ) )) # Int  |-> cash)
  **  ((( &( "savings" ) )) # Int  |-> savings)
|--
  “ ((cash + (300 - (Znth month budgets 0) ) ) <= INT_MAX) ”
.

Definition savings_plan_safety_wit_5_split_goal_2 :=
forall (budgets: (@list Z)) (budget: Z) (month: Z) (cash: Z) (savings: Z)  (PreH1 : (month < 12)) (PreH2 : (0 <= month)) (PreH3 : (month <= 12)) (PreH4 : (0 <= cash)) (PreH5 : (cash < 100)) (PreH6 : (0 <= savings)) (PreH7 : (savings <= (3 * month ))) (PreH8 : ((@Forall Z) (Z.le (0)) budgets )) (PreH9 : ((@Forall Z) (Z.ge (349)) budgets )) (PreH10 : (SavingsPrefix budgets month cash savings )),
  (IntArray.full budget 12 budgets )
  **  ((( &( "budget" ) )) # Ptr  |-> budget)
  **  ((( &( "month" ) )) # Int  |-> month)
  **  ((( &( "cash" ) )) # Int  |-> cash)
  **  ((( &( "savings" ) )) # Int  |-> savings)
|--
  “ ((INT_MIN) <= (cash + (300 - (Znth month budgets 0) ) )) ”
.

Definition savings_plan_safety_wit_6 :=
(
forall (budgets: (@list Z)) (budget: Z) (month: Z) (cash: Z) (savings: Z)  (PreH1 : (month < 12)) (PreH2 : (0 <= month)) (PreH3 : (month <= 12)) (PreH4 : (0 <= cash)) (PreH5 : (cash < 100)) (PreH6 : (0 <= savings)) (PreH7 : (savings <= (3 * month ))) (PreH8 : ((@Forall Z) (Z.le (0)) budgets )) (PreH9 : ((@Forall Z) (Z.ge (349)) budgets )) (PreH10 : (SavingsPrefix budgets month cash savings )),
  (IntArray.full budget 12 budgets )
  **  ((( &( "budget" ) )) # Ptr  |-> budget)
  **  ((( &( "month" ) )) # Int  |-> month)
  **  ((( &( "cash" ) )) # Int  |-> cash)
  **  ((( &( "savings" ) )) # Int  |-> savings)
|--
  “ ((300 - (Znth month budgets 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (300 - (Znth month budgets 0) )) ”
) \/
(
forall (budgets: (@list Z)) (budget: Z) (month: Z) (cash: Z) (savings: Z)  (PreH1 : (month < 12)) (PreH2 : (0 <= month)) (PreH3 : (month <= 12)) (PreH4 : (0 <= cash)) (PreH5 : (cash < 100)) (PreH6 : (0 <= savings)) (PreH7 : (savings <= (3 * month ))) (PreH8 : ((@Forall Z) (Z.le (0)) budgets )) (PreH9 : ((@Forall Z) (Z.ge (349)) budgets )) (PreH10 : (SavingsPrefix budgets month cash savings )),
  (IntArray.full budget 12 budgets )
  **  ((( &( "budget" ) )) # Ptr  |-> budget)
  **  ((( &( "month" ) )) # Int  |-> month)
  **  ((( &( "cash" ) )) # Int  |-> cash)
  **  ((( &( "savings" ) )) # Int  |-> savings)
|--
  “ ((300 - (Znth month budgets 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (300 - (Znth month budgets 0) )) ”
).

Definition savings_plan_safety_wit_6_split_goal_1 :=
forall (budgets: (@list Z)) (budget: Z) (month: Z) (cash: Z) (savings: Z)  (PreH1 : (month < 12)) (PreH2 : (0 <= month)) (PreH3 : (month <= 12)) (PreH4 : (0 <= cash)) (PreH5 : (cash < 100)) (PreH6 : (0 <= savings)) (PreH7 : (savings <= (3 * month ))) (PreH8 : ((@Forall Z) (Z.le (0)) budgets )) (PreH9 : ((@Forall Z) (Z.ge (349)) budgets )) (PreH10 : (SavingsPrefix budgets month cash savings )),
  (IntArray.full budget 12 budgets )
  **  ((( &( "budget" ) )) # Ptr  |-> budget)
  **  ((( &( "month" ) )) # Int  |-> month)
  **  ((( &( "cash" ) )) # Int  |-> cash)
  **  ((( &( "savings" ) )) # Int  |-> savings)
|--
  “ ((300 - (Znth month budgets 0) ) <= INT_MAX) ”
.

Definition savings_plan_safety_wit_6_split_goal_2 :=
forall (budgets: (@list Z)) (budget: Z) (month: Z) (cash: Z) (savings: Z)  (PreH1 : (month < 12)) (PreH2 : (0 <= month)) (PreH3 : (month <= 12)) (PreH4 : (0 <= cash)) (PreH5 : (cash < 100)) (PreH6 : (0 <= savings)) (PreH7 : (savings <= (3 * month ))) (PreH8 : ((@Forall Z) (Z.le (0)) budgets )) (PreH9 : ((@Forall Z) (Z.ge (349)) budgets )) (PreH10 : (SavingsPrefix budgets month cash savings )),
  (IntArray.full budget 12 budgets )
  **  ((( &( "budget" ) )) # Ptr  |-> budget)
  **  ((( &( "month" ) )) # Int  |-> month)
  **  ((( &( "cash" ) )) # Int  |-> cash)
  **  ((( &( "savings" ) )) # Int  |-> savings)
|--
  “ ((INT_MIN) <= (300 - (Znth month budgets 0) )) ”
.

Definition savings_plan_safety_wit_7 :=
forall (budgets: (@list Z)) (budget: Z) (month: Z) (cash: Z) (savings: Z)  (PreH1 : (month < 12)) (PreH2 : (0 <= month)) (PreH3 : (month <= 12)) (PreH4 : (0 <= cash)) (PreH5 : (cash < 100)) (PreH6 : (0 <= savings)) (PreH7 : (savings <= (3 * month ))) (PreH8 : ((@Forall Z) (Z.le (0)) budgets )) (PreH9 : ((@Forall Z) (Z.ge (349)) budgets )) (PreH10 : (SavingsPrefix budgets month cash savings )),
  ((( &( "budget" ) )) # Ptr  |-> budget)
  **  ((( &( "month" ) )) # Int  |-> month)
  **  ((( &( "cash" ) )) # Int  |-> cash)
  **  ((( &( "savings" ) )) # Int  |-> savings)
  **  (IntArray.full budget 12 budgets )
|--
  “ (300 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 300) ”
.

Definition savings_plan_safety_wit_8 :=
forall (budgets: (@list Z)) (budget: Z) (month: Z) (cash: Z) (savings: Z)  (PreH1 : (month < 12)) (PreH2 : (0 <= month)) (PreH3 : (month <= 12)) (PreH4 : (0 <= cash)) (PreH5 : (cash < 100)) (PreH6 : (0 <= savings)) (PreH7 : (savings <= (3 * month ))) (PreH8 : ((@Forall Z) (Z.le (0)) budgets )) (PreH9 : ((@Forall Z) (Z.ge (349)) budgets )) (PreH10 : (SavingsPrefix budgets month cash savings )),
  (IntArray.full budget 12 budgets )
  **  ((( &( "budget" ) )) # Ptr  |-> budget)
  **  ((( &( "month" ) )) # Int  |-> month)
  **  ((( &( "cash" ) )) # Int  |-> (cash + (300 - (Znth month budgets 0) ) ))
  **  ((( &( "savings" ) )) # Int  |-> savings)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition savings_plan_safety_wit_9 :=
forall (budgets: (@list Z)) (budget: Z) (month: Z) (cash: Z) (savings: Z)  (PreH1 : ((cash + (300 - (Znth month budgets 0) ) ) < 0)) (PreH2 : (month < 12)) (PreH3 : (0 <= month)) (PreH4 : (month <= 12)) (PreH5 : (0 <= cash)) (PreH6 : (cash < 100)) (PreH7 : (0 <= savings)) (PreH8 : (savings <= (3 * month ))) (PreH9 : ((@Forall Z) (Z.le (0)) budgets )) (PreH10 : ((@Forall Z) (Z.ge (349)) budgets )) (PreH11 : (SavingsPrefix budgets month cash savings )),
  (IntArray.full budget 12 budgets )
  **  ((( &( "budget" ) )) # Ptr  |-> budget)
  **  ((( &( "month" ) )) # Int  |-> month)
  **  ((( &( "cash" ) )) # Int  |-> (cash + (300 - (Znth month budgets 0) ) ))
  **  ((( &( "savings" ) )) # Int  |-> savings)
|--
  “ ((month + 1 ) <> (INT_MIN)) ”
.

Definition savings_plan_safety_wit_10 :=
forall (budgets: (@list Z)) (budget: Z) (month: Z) (cash: Z) (savings: Z)  (PreH1 : ((cash + (300 - (Znth month budgets 0) ) ) < 0)) (PreH2 : (month < 12)) (PreH3 : (0 <= month)) (PreH4 : (month <= 12)) (PreH5 : (0 <= cash)) (PreH6 : (cash < 100)) (PreH7 : (0 <= savings)) (PreH8 : (savings <= (3 * month ))) (PreH9 : ((@Forall Z) (Z.le (0)) budgets )) (PreH10 : ((@Forall Z) (Z.ge (349)) budgets )) (PreH11 : (SavingsPrefix budgets month cash savings )),
  (IntArray.full budget 12 budgets )
  **  ((( &( "budget" ) )) # Ptr  |-> budget)
  **  ((( &( "month" ) )) # Int  |-> month)
  **  ((( &( "cash" ) )) # Int  |-> (cash + (300 - (Znth month budgets 0) ) ))
  **  ((( &( "savings" ) )) # Int  |-> savings)
|--
  “ ((month + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (month + 1 )) ”
.

Definition savings_plan_safety_wit_11 :=
forall (budgets: (@list Z)) (budget: Z) (month: Z) (cash: Z) (savings: Z)  (PreH1 : ((cash + (300 - (Znth month budgets 0) ) ) < 0)) (PreH2 : (month < 12)) (PreH3 : (0 <= month)) (PreH4 : (month <= 12)) (PreH5 : (0 <= cash)) (PreH6 : (cash < 100)) (PreH7 : (0 <= savings)) (PreH8 : (savings <= (3 * month ))) (PreH9 : ((@Forall Z) (Z.le (0)) budgets )) (PreH10 : ((@Forall Z) (Z.ge (349)) budgets )) (PreH11 : (SavingsPrefix budgets month cash savings )),
  (IntArray.full budget 12 budgets )
  **  ((( &( "budget" ) )) # Ptr  |-> budget)
  **  ((( &( "month" ) )) # Int  |-> month)
  **  ((( &( "cash" ) )) # Int  |-> (cash + (300 - (Znth month budgets 0) ) ))
  **  ((( &( "savings" ) )) # Int  |-> savings)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition savings_plan_safety_wit_12 :=
forall (budgets: (@list Z)) (budget: Z) (month: Z) (cash: Z) (savings: Z)  (PreH1 : ((cash + (300 - (Znth month budgets 0) ) ) >= 0)) (PreH2 : (month < 12)) (PreH3 : (0 <= month)) (PreH4 : (month <= 12)) (PreH5 : (0 <= cash)) (PreH6 : (cash < 100)) (PreH7 : (0 <= savings)) (PreH8 : (savings <= (3 * month ))) (PreH9 : ((@Forall Z) (Z.le (0)) budgets )) (PreH10 : ((@Forall Z) (Z.ge (349)) budgets )) (PreH11 : (SavingsPrefix budgets month cash savings )),
  ((( &( "deposit" ) )) # Int  |->_)
  **  (IntArray.full budget 12 budgets )
  **  ((( &( "budget" ) )) # Ptr  |-> budget)
  **  ((( &( "month" ) )) # Int  |-> month)
  **  ((( &( "cash" ) )) # Int  |-> (cash + (300 - (Znth month budgets 0) ) ))
  **  ((( &( "savings" ) )) # Int  |-> savings)
|--
  “ (((cash + (300 - (Znth month budgets 0) ) ) <> (INT_MIN)) \/ (100 <> (-1))) ”
  &&  “ (100 <> 0) ”
.

Definition savings_plan_safety_wit_13 :=
forall (budgets: (@list Z)) (budget: Z) (month: Z) (cash: Z) (savings: Z)  (PreH1 : ((cash + (300 - (Znth month budgets 0) ) ) >= 0)) (PreH2 : (month < 12)) (PreH3 : (0 <= month)) (PreH4 : (month <= 12)) (PreH5 : (0 <= cash)) (PreH6 : (cash < 100)) (PreH7 : (0 <= savings)) (PreH8 : (savings <= (3 * month ))) (PreH9 : ((@Forall Z) (Z.le (0)) budgets )) (PreH10 : ((@Forall Z) (Z.ge (349)) budgets )) (PreH11 : (SavingsPrefix budgets month cash savings )),
  ((( &( "deposit" ) )) # Int  |->_)
  **  (IntArray.full budget 12 budgets )
  **  ((( &( "budget" ) )) # Ptr  |-> budget)
  **  ((( &( "month" ) )) # Int  |-> month)
  **  ((( &( "cash" ) )) # Int  |-> (cash + (300 - (Znth month budgets 0) ) ))
  **  ((( &( "savings" ) )) # Int  |-> savings)
|--
  “ (100 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 100) ”
.

Definition savings_plan_safety_wit_14 :=
(
forall (budgets: (@list Z)) (budget: Z) (month: Z) (cash: Z) (savings: Z)  (PreH1 : ((cash + (300 - (Znth month budgets 0) ) ) >= 0)) (PreH2 : (month < 12)) (PreH3 : (0 <= month)) (PreH4 : (month <= 12)) (PreH5 : (0 <= cash)) (PreH6 : (cash < 100)) (PreH7 : (0 <= savings)) (PreH8 : (savings <= (3 * month ))) (PreH9 : ((@Forall Z) (Z.le (0)) budgets )) (PreH10 : ((@Forall Z) (Z.ge (349)) budgets )) (PreH11 : (SavingsPrefix budgets month cash savings )),
  ((( &( "deposit" ) )) # Int  |-> ((cash + (300 - (Znth month budgets 0) ) ) ÷ 100 ))
  **  (IntArray.full budget 12 budgets )
  **  ((( &( "budget" ) )) # Ptr  |-> budget)
  **  ((( &( "month" ) )) # Int  |-> month)
  **  ((( &( "cash" ) )) # Int  |-> (cash + (300 - (Znth month budgets 0) ) ))
  **  ((( &( "savings" ) )) # Int  |-> savings)
|--
  “ ((savings + ((cash + (300 - (Znth month budgets 0) ) ) ÷ 100 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (savings + ((cash + (300 - (Znth month budgets 0) ) ) ÷ 100 ) )) ”
) \/
(
forall (budgets: (@list Z)) (budget: Z) (month: Z) (cash: Z) (savings: Z)  (PreH1 : ((cash + (300 - (Znth month budgets 0) ) ) >= 0)) (PreH2 : (month < 12)) (PreH3 : (0 <= month)) (PreH4 : (month <= 12)) (PreH5 : (0 <= cash)) (PreH6 : (cash < 100)) (PreH7 : (0 <= savings)) (PreH8 : (savings <= (3 * month ))) (PreH9 : ((@Forall Z) (Z.le (0)) budgets )) (PreH10 : ((@Forall Z) (Z.ge (349)) budgets )) (PreH11 : (SavingsPrefix budgets month cash savings )),
  ((( &( "deposit" ) )) # Int  |-> ((cash + (300 - (Znth month budgets 0) ) ) ÷ 100 ))
  **  (IntArray.full budget 12 budgets )
  **  ((( &( "budget" ) )) # Ptr  |-> budget)
  **  ((( &( "month" ) )) # Int  |-> month)
  **  ((( &( "cash" ) )) # Int  |-> (cash + (300 - (Znth month budgets 0) ) ))
  **  ((( &( "savings" ) )) # Int  |-> savings)
|--
  “ ((savings + ((cash + (300 - (Znth month budgets 0) ) ) ÷ 100 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (savings + ((cash + (300 - (Znth month budgets 0) ) ) ÷ 100 ) )) ”
).

Definition savings_plan_safety_wit_14_split_goal_1 :=
forall (budgets: (@list Z)) (budget: Z) (month: Z) (cash: Z) (savings: Z)  (PreH1 : ((cash + (300 - (Znth month budgets 0) ) ) >= 0)) (PreH2 : (month < 12)) (PreH3 : (0 <= month)) (PreH4 : (month <= 12)) (PreH5 : (0 <= cash)) (PreH6 : (cash < 100)) (PreH7 : (0 <= savings)) (PreH8 : (savings <= (3 * month ))) (PreH9 : ((@Forall Z) (Z.le (0)) budgets )) (PreH10 : ((@Forall Z) (Z.ge (349)) budgets )) (PreH11 : (SavingsPrefix budgets month cash savings )),
  ((( &( "deposit" ) )) # Int  |-> ((cash + (300 - (Znth month budgets 0) ) ) ÷ 100 ))
  **  (IntArray.full budget 12 budgets )
  **  ((( &( "budget" ) )) # Ptr  |-> budget)
  **  ((( &( "month" ) )) # Int  |-> month)
  **  ((( &( "cash" ) )) # Int  |-> (cash + (300 - (Znth month budgets 0) ) ))
  **  ((( &( "savings" ) )) # Int  |-> savings)
|--
  “ ((savings + ((cash + (300 - (Znth month budgets 0) ) ) ÷ 100 ) ) <= INT_MAX) ”
.

Definition savings_plan_safety_wit_14_split_goal_2 :=
forall (budgets: (@list Z)) (budget: Z) (month: Z) (cash: Z) (savings: Z)  (PreH1 : ((cash + (300 - (Znth month budgets 0) ) ) >= 0)) (PreH2 : (month < 12)) (PreH3 : (0 <= month)) (PreH4 : (month <= 12)) (PreH5 : (0 <= cash)) (PreH6 : (cash < 100)) (PreH7 : (0 <= savings)) (PreH8 : (savings <= (3 * month ))) (PreH9 : ((@Forall Z) (Z.le (0)) budgets )) (PreH10 : ((@Forall Z) (Z.ge (349)) budgets )) (PreH11 : (SavingsPrefix budgets month cash savings )),
  ((( &( "deposit" ) )) # Int  |-> ((cash + (300 - (Znth month budgets 0) ) ) ÷ 100 ))
  **  (IntArray.full budget 12 budgets )
  **  ((( &( "budget" ) )) # Ptr  |-> budget)
  **  ((( &( "month" ) )) # Int  |-> month)
  **  ((( &( "cash" ) )) # Int  |-> (cash + (300 - (Znth month budgets 0) ) ))
  **  ((( &( "savings" ) )) # Int  |-> savings)
|--
  “ ((INT_MIN) <= (savings + ((cash + (300 - (Znth month budgets 0) ) ) ÷ 100 ) )) ”
.

Definition savings_plan_safety_wit_15 :=
(
forall (budgets: (@list Z)) (budget: Z) (month: Z) (cash: Z) (savings: Z)  (PreH1 : ((cash + (300 - (Znth month budgets 0) ) ) >= 0)) (PreH2 : (month < 12)) (PreH3 : (0 <= month)) (PreH4 : (month <= 12)) (PreH5 : (0 <= cash)) (PreH6 : (cash < 100)) (PreH7 : (0 <= savings)) (PreH8 : (savings <= (3 * month ))) (PreH9 : ((@Forall Z) (Z.le (0)) budgets )) (PreH10 : ((@Forall Z) (Z.ge (349)) budgets )) (PreH11 : (SavingsPrefix budgets month cash savings )),
  ((( &( "deposit" ) )) # Int  |-> ((cash + (300 - (Znth month budgets 0) ) ) ÷ 100 ))
  **  (IntArray.full budget 12 budgets )
  **  ((( &( "budget" ) )) # Ptr  |-> budget)
  **  ((( &( "month" ) )) # Int  |-> month)
  **  ((( &( "cash" ) )) # Int  |-> (cash + (300 - (Znth month budgets 0) ) ))
  **  ((( &( "savings" ) )) # Int  |-> (savings + ((cash + (300 - (Znth month budgets 0) ) ) ÷ 100 ) ))
|--
  “ (((cash + (300 - (Znth month budgets 0) ) ) - (100 * ((cash + (300 - (Znth month budgets 0) ) ) ÷ 100 ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((cash + (300 - (Znth month budgets 0) ) ) - (100 * ((cash + (300 - (Znth month budgets 0) ) ) ÷ 100 ) ) )) ”
) \/
(
forall (budgets: (@list Z)) (budget: Z) (month: Z) (cash: Z) (savings: Z)  (PreH1 : ((cash + (300 - (Znth month budgets 0) ) ) >= 0)) (PreH2 : (month < 12)) (PreH3 : (0 <= month)) (PreH4 : (month <= 12)) (PreH5 : (0 <= cash)) (PreH6 : (cash < 100)) (PreH7 : (0 <= savings)) (PreH8 : (savings <= (3 * month ))) (PreH9 : ((@Forall Z) (Z.le (0)) budgets )) (PreH10 : ((@Forall Z) (Z.ge (349)) budgets )) (PreH11 : (SavingsPrefix budgets month cash savings )),
  ((( &( "deposit" ) )) # Int  |-> ((cash + (300 - (Znth month budgets 0) ) ) ÷ 100 ))
  **  (IntArray.full budget 12 budgets )
  **  ((( &( "budget" ) )) # Ptr  |-> budget)
  **  ((( &( "month" ) )) # Int  |-> month)
  **  ((( &( "cash" ) )) # Int  |-> (cash + (300 - (Znth month budgets 0) ) ))
  **  ((( &( "savings" ) )) # Int  |-> (savings + ((cash + (300 - (Znth month budgets 0) ) ) ÷ 100 ) ))
|--
  “ (((cash + (300 - (Znth month budgets 0) ) ) - (100 * ((cash + (300 - (Znth month budgets 0) ) ) ÷ 100 ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((cash + (300 - (Znth month budgets 0) ) ) - (100 * ((cash + (300 - (Znth month budgets 0) ) ) ÷ 100 ) ) )) ”
).

Definition savings_plan_safety_wit_15_split_goal_1 :=
forall (budgets: (@list Z)) (budget: Z) (month: Z) (cash: Z) (savings: Z)  (PreH1 : ((cash + (300 - (Znth month budgets 0) ) ) >= 0)) (PreH2 : (month < 12)) (PreH3 : (0 <= month)) (PreH4 : (month <= 12)) (PreH5 : (0 <= cash)) (PreH6 : (cash < 100)) (PreH7 : (0 <= savings)) (PreH8 : (savings <= (3 * month ))) (PreH9 : ((@Forall Z) (Z.le (0)) budgets )) (PreH10 : ((@Forall Z) (Z.ge (349)) budgets )) (PreH11 : (SavingsPrefix budgets month cash savings )),
  ((( &( "deposit" ) )) # Int  |-> ((cash + (300 - (Znth month budgets 0) ) ) ÷ 100 ))
  **  (IntArray.full budget 12 budgets )
  **  ((( &( "budget" ) )) # Ptr  |-> budget)
  **  ((( &( "month" ) )) # Int  |-> month)
  **  ((( &( "cash" ) )) # Int  |-> (cash + (300 - (Znth month budgets 0) ) ))
  **  ((( &( "savings" ) )) # Int  |-> (savings + ((cash + (300 - (Znth month budgets 0) ) ) ÷ 100 ) ))
|--
  “ (((cash + (300 - (Znth month budgets 0) ) ) - (100 * ((cash + (300 - (Znth month budgets 0) ) ) ÷ 100 ) ) ) <= INT_MAX) ”
.

Definition savings_plan_safety_wit_15_split_goal_2 :=
forall (budgets: (@list Z)) (budget: Z) (month: Z) (cash: Z) (savings: Z)  (PreH1 : ((cash + (300 - (Znth month budgets 0) ) ) >= 0)) (PreH2 : (month < 12)) (PreH3 : (0 <= month)) (PreH4 : (month <= 12)) (PreH5 : (0 <= cash)) (PreH6 : (cash < 100)) (PreH7 : (0 <= savings)) (PreH8 : (savings <= (3 * month ))) (PreH9 : ((@Forall Z) (Z.le (0)) budgets )) (PreH10 : ((@Forall Z) (Z.ge (349)) budgets )) (PreH11 : (SavingsPrefix budgets month cash savings )),
  ((( &( "deposit" ) )) # Int  |-> ((cash + (300 - (Znth month budgets 0) ) ) ÷ 100 ))
  **  (IntArray.full budget 12 budgets )
  **  ((( &( "budget" ) )) # Ptr  |-> budget)
  **  ((( &( "month" ) )) # Int  |-> month)
  **  ((( &( "cash" ) )) # Int  |-> (cash + (300 - (Znth month budgets 0) ) ))
  **  ((( &( "savings" ) )) # Int  |-> (savings + ((cash + (300 - (Znth month budgets 0) ) ) ÷ 100 ) ))
|--
  “ ((INT_MIN) <= ((cash + (300 - (Znth month budgets 0) ) ) - (100 * ((cash + (300 - (Znth month budgets 0) ) ) ÷ 100 ) ) )) ”
.

Definition savings_plan_safety_wit_16 :=
(
forall (budgets: (@list Z)) (budget: Z) (month: Z) (cash: Z) (savings: Z)  (PreH1 : ((cash + (300 - (Znth month budgets 0) ) ) >= 0)) (PreH2 : (month < 12)) (PreH3 : (0 <= month)) (PreH4 : (month <= 12)) (PreH5 : (0 <= cash)) (PreH6 : (cash < 100)) (PreH7 : (0 <= savings)) (PreH8 : (savings <= (3 * month ))) (PreH9 : ((@Forall Z) (Z.le (0)) budgets )) (PreH10 : ((@Forall Z) (Z.ge (349)) budgets )) (PreH11 : (SavingsPrefix budgets month cash savings )),
  ((( &( "deposit" ) )) # Int  |-> ((cash + (300 - (Znth month budgets 0) ) ) ÷ 100 ))
  **  (IntArray.full budget 12 budgets )
  **  ((( &( "budget" ) )) # Ptr  |-> budget)
  **  ((( &( "month" ) )) # Int  |-> month)
  **  ((( &( "cash" ) )) # Int  |-> (cash + (300 - (Znth month budgets 0) ) ))
  **  ((( &( "savings" ) )) # Int  |-> (savings + ((cash + (300 - (Znth month budgets 0) ) ) ÷ 100 ) ))
|--
  “ ((100 * ((cash + (300 - (Znth month budgets 0) ) ) ÷ 100 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (100 * ((cash + (300 - (Znth month budgets 0) ) ) ÷ 100 ) )) ”
) \/
(
forall (budgets: (@list Z)) (budget: Z) (month: Z) (cash: Z) (savings: Z)  (PreH1 : ((cash + (300 - (Znth month budgets 0) ) ) >= 0)) (PreH2 : (month < 12)) (PreH3 : (0 <= month)) (PreH4 : (month <= 12)) (PreH5 : (0 <= cash)) (PreH6 : (cash < 100)) (PreH7 : (0 <= savings)) (PreH8 : (savings <= (3 * month ))) (PreH9 : ((@Forall Z) (Z.le (0)) budgets )) (PreH10 : ((@Forall Z) (Z.ge (349)) budgets )) (PreH11 : (SavingsPrefix budgets month cash savings )),
  ((( &( "deposit" ) )) # Int  |-> ((cash + (300 - (Znth month budgets 0) ) ) ÷ 100 ))
  **  (IntArray.full budget 12 budgets )
  **  ((( &( "budget" ) )) # Ptr  |-> budget)
  **  ((( &( "month" ) )) # Int  |-> month)
  **  ((( &( "cash" ) )) # Int  |-> (cash + (300 - (Znth month budgets 0) ) ))
  **  ((( &( "savings" ) )) # Int  |-> (savings + ((cash + (300 - (Znth month budgets 0) ) ) ÷ 100 ) ))
|--
  “ ((100 * ((cash + (300 - (Znth month budgets 0) ) ) ÷ 100 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (100 * ((cash + (300 - (Znth month budgets 0) ) ) ÷ 100 ) )) ”
).

Definition savings_plan_safety_wit_16_split_goal_1 :=
forall (budgets: (@list Z)) (budget: Z) (month: Z) (cash: Z) (savings: Z)  (PreH1 : ((cash + (300 - (Znth month budgets 0) ) ) >= 0)) (PreH2 : (month < 12)) (PreH3 : (0 <= month)) (PreH4 : (month <= 12)) (PreH5 : (0 <= cash)) (PreH6 : (cash < 100)) (PreH7 : (0 <= savings)) (PreH8 : (savings <= (3 * month ))) (PreH9 : ((@Forall Z) (Z.le (0)) budgets )) (PreH10 : ((@Forall Z) (Z.ge (349)) budgets )) (PreH11 : (SavingsPrefix budgets month cash savings )),
  ((( &( "deposit" ) )) # Int  |-> ((cash + (300 - (Znth month budgets 0) ) ) ÷ 100 ))
  **  (IntArray.full budget 12 budgets )
  **  ((( &( "budget" ) )) # Ptr  |-> budget)
  **  ((( &( "month" ) )) # Int  |-> month)
  **  ((( &( "cash" ) )) # Int  |-> (cash + (300 - (Znth month budgets 0) ) ))
  **  ((( &( "savings" ) )) # Int  |-> (savings + ((cash + (300 - (Znth month budgets 0) ) ) ÷ 100 ) ))
|--
  “ ((100 * ((cash + (300 - (Znth month budgets 0) ) ) ÷ 100 ) ) <= INT_MAX) ”
.

Definition savings_plan_safety_wit_16_split_goal_2 :=
forall (budgets: (@list Z)) (budget: Z) (month: Z) (cash: Z) (savings: Z)  (PreH1 : ((cash + (300 - (Znth month budgets 0) ) ) >= 0)) (PreH2 : (month < 12)) (PreH3 : (0 <= month)) (PreH4 : (month <= 12)) (PreH5 : (0 <= cash)) (PreH6 : (cash < 100)) (PreH7 : (0 <= savings)) (PreH8 : (savings <= (3 * month ))) (PreH9 : ((@Forall Z) (Z.le (0)) budgets )) (PreH10 : ((@Forall Z) (Z.ge (349)) budgets )) (PreH11 : (SavingsPrefix budgets month cash savings )),
  ((( &( "deposit" ) )) # Int  |-> ((cash + (300 - (Znth month budgets 0) ) ) ÷ 100 ))
  **  (IntArray.full budget 12 budgets )
  **  ((( &( "budget" ) )) # Ptr  |-> budget)
  **  ((( &( "month" ) )) # Int  |-> month)
  **  ((( &( "cash" ) )) # Int  |-> (cash + (300 - (Znth month budgets 0) ) ))
  **  ((( &( "savings" ) )) # Int  |-> (savings + ((cash + (300 - (Znth month budgets 0) ) ) ÷ 100 ) ))
|--
  “ ((INT_MIN) <= (100 * ((cash + (300 - (Znth month budgets 0) ) ) ÷ 100 ) )) ”
.

Definition savings_plan_safety_wit_17 :=
forall (budgets: (@list Z)) (budget: Z) (month: Z) (cash: Z) (savings: Z)  (PreH1 : ((cash + (300 - (Znth month budgets 0) ) ) >= 0)) (PreH2 : (month < 12)) (PreH3 : (0 <= month)) (PreH4 : (month <= 12)) (PreH5 : (0 <= cash)) (PreH6 : (cash < 100)) (PreH7 : (0 <= savings)) (PreH8 : (savings <= (3 * month ))) (PreH9 : ((@Forall Z) (Z.le (0)) budgets )) (PreH10 : ((@Forall Z) (Z.ge (349)) budgets )) (PreH11 : (SavingsPrefix budgets month cash savings )),
  ((( &( "deposit" ) )) # Int  |-> ((cash + (300 - (Znth month budgets 0) ) ) ÷ 100 ))
  **  (IntArray.full budget 12 budgets )
  **  ((( &( "budget" ) )) # Ptr  |-> budget)
  **  ((( &( "month" ) )) # Int  |-> month)
  **  ((( &( "cash" ) )) # Int  |-> (cash + (300 - (Znth month budgets 0) ) ))
  **  ((( &( "savings" ) )) # Int  |-> (savings + ((cash + (300 - (Znth month budgets 0) ) ) ÷ 100 ) ))
|--
  “ (100 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 100) ”
.

Definition savings_plan_safety_wit_18 :=
forall (budgets: (@list Z)) (budget: Z) (month: Z) (cash: Z) (savings: Z)  (PreH1 : ((cash + (300 - (Znth month budgets 0) ) ) >= 0)) (PreH2 : (month < 12)) (PreH3 : (0 <= month)) (PreH4 : (month <= 12)) (PreH5 : (0 <= cash)) (PreH6 : (cash < 100)) (PreH7 : (0 <= savings)) (PreH8 : (savings <= (3 * month ))) (PreH9 : ((@Forall Z) (Z.le (0)) budgets )) (PreH10 : ((@Forall Z) (Z.ge (349)) budgets )) (PreH11 : (SavingsPrefix budgets month cash savings )),
  (IntArray.full budget 12 budgets )
  **  ((( &( "budget" ) )) # Ptr  |-> budget)
  **  ((( &( "month" ) )) # Int  |-> month)
  **  ((( &( "cash" ) )) # Int  |-> ((cash + (300 - (Znth month budgets 0) ) ) - (100 * ((cash + (300 - (Znth month budgets 0) ) ) ÷ 100 ) ) ))
  **  ((( &( "savings" ) )) # Int  |-> (savings + ((cash + (300 - (Znth month budgets 0) ) ) ÷ 100 ) ))
|--
  “ ((month + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (month + 1 )) ”
.

Definition savings_plan_safety_wit_19 :=
forall (budgets: (@list Z)) (budget: Z) (month: Z) (cash: Z) (savings: Z)  (PreH1 : ((cash + (300 - (Znth month budgets 0) ) ) >= 0)) (PreH2 : (month < 12)) (PreH3 : (0 <= month)) (PreH4 : (month <= 12)) (PreH5 : (0 <= cash)) (PreH6 : (cash < 100)) (PreH7 : (0 <= savings)) (PreH8 : (savings <= (3 * month ))) (PreH9 : ((@Forall Z) (Z.le (0)) budgets )) (PreH10 : ((@Forall Z) (Z.ge (349)) budgets )) (PreH11 : (SavingsPrefix budgets month cash savings )),
  (IntArray.full budget 12 budgets )
  **  ((( &( "budget" ) )) # Ptr  |-> budget)
  **  ((( &( "month" ) )) # Int  |-> month)
  **  ((( &( "cash" ) )) # Int  |-> ((cash + (300 - (Znth month budgets 0) ) ) - (100 * ((cash + (300 - (Znth month budgets 0) ) ) ÷ 100 ) ) ))
  **  ((( &( "savings" ) )) # Int  |-> (savings + ((cash + (300 - (Znth month budgets 0) ) ) ÷ 100 ) ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition savings_plan_safety_wit_20 :=
forall (budgets: (@list Z)) (budget: Z) (month: Z) (cash: Z) (savings: Z)  (PreH1 : (month >= 12)) (PreH2 : (0 <= month)) (PreH3 : (month <= 12)) (PreH4 : (0 <= cash)) (PreH5 : (cash < 100)) (PreH6 : (0 <= savings)) (PreH7 : (savings <= (3 * month ))) (PreH8 : ((@Forall Z) (Z.le (0)) budgets )) (PreH9 : ((@Forall Z) (Z.ge (349)) budgets )) (PreH10 : (SavingsPrefix budgets month cash savings )),
  ((( &( "budget" ) )) # Ptr  |-> budget)
  **  ((( &( "cash" ) )) # Int  |-> cash)
  **  ((( &( "savings" ) )) # Int  |-> savings)
  **  (IntArray.full budget 12 budgets )
|--
  “ ((cash + (120 * savings ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (cash + (120 * savings ) )) ”
.

Definition savings_plan_safety_wit_21 :=
forall (budgets: (@list Z)) (budget: Z) (month: Z) (cash: Z) (savings: Z)  (PreH1 : (month >= 12)) (PreH2 : (0 <= month)) (PreH3 : (month <= 12)) (PreH4 : (0 <= cash)) (PreH5 : (cash < 100)) (PreH6 : (0 <= savings)) (PreH7 : (savings <= (3 * month ))) (PreH8 : ((@Forall Z) (Z.le (0)) budgets )) (PreH9 : ((@Forall Z) (Z.ge (349)) budgets )) (PreH10 : (SavingsPrefix budgets month cash savings )),
  ((( &( "budget" ) )) # Ptr  |-> budget)
  **  ((( &( "cash" ) )) # Int  |-> cash)
  **  ((( &( "savings" ) )) # Int  |-> savings)
  **  (IntArray.full budget 12 budgets )
|--
  “ ((120 * savings ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (120 * savings )) ”
.

Definition savings_plan_safety_wit_22 :=
forall (budgets: (@list Z)) (budget: Z) (month: Z) (cash: Z) (savings: Z)  (PreH1 : (month >= 12)) (PreH2 : (0 <= month)) (PreH3 : (month <= 12)) (PreH4 : (0 <= cash)) (PreH5 : (cash < 100)) (PreH6 : (0 <= savings)) (PreH7 : (savings <= (3 * month ))) (PreH8 : ((@Forall Z) (Z.le (0)) budgets )) (PreH9 : ((@Forall Z) (Z.ge (349)) budgets )) (PreH10 : (SavingsPrefix budgets month cash savings )),
  ((( &( "budget" ) )) # Ptr  |-> budget)
  **  ((( &( "cash" ) )) # Int  |-> cash)
  **  ((( &( "savings" ) )) # Int  |-> savings)
  **  (IntArray.full budget 12 budgets )
|--
  “ (120 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 120) ”
.

Definition savings_plan_entail_wit_1 :=
(
forall (budgets: (@list Z)) (budget: Z)  (PreH1 : ((@Forall Z) (Z.le (0)) budgets )) (PreH2 : ((@Forall Z) (Z.ge (349)) budgets )),
  (IntArray.full budget 12 budgets )
|--
  “ (0 <= 0) ”
  &&  “ (0 <= 12) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < 100) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (3 * 0 )) ”
  &&  “ ((@Forall Z) (Z.le (0)) budgets ) ”
  &&  “ ((@Forall Z) (Z.ge (349)) budgets ) ”
  &&  “ (SavingsPrefix budgets 0 0 0 ) ”
  &&  (IntArray.full budget 12 budgets )
) \/
(
forall (budgets: (@list Z))  (PreH1 : ((@Forall Z) (Z.le (0)) budgets )) (PreH2 : ((@Forall Z) (Z.ge (349)) budgets )),
  TT && emp 
|--
  “ (SavingsPrefix budgets 0 0 0 ) ”
  &&  emp
).

Definition savings_plan_entail_wit_1_split_goal_1 :=
forall (budgets: (@list Z))  (PreH1 : ((@Forall Z) (Z.le (0)) budgets )) (PreH2 : ((@Forall Z) (Z.ge (349)) budgets )),
  (SavingsPrefix budgets 0 0 0 )
.

Definition savings_plan_entail_wit_2 :=
(
forall (budgets: (@list Z)) (budget: Z) (month: Z) (cash: Z) (savings: Z)  (PreH1 : ((cash + (300 - (Znth month budgets 0) ) ) >= 0)) (PreH2 : (month < 12)) (PreH3 : (0 <= month)) (PreH4 : (month <= 12)) (PreH5 : (0 <= cash)) (PreH6 : (cash < 100)) (PreH7 : (0 <= savings)) (PreH8 : (savings <= (3 * month ))) (PreH9 : ((@Forall Z) (Z.le (0)) budgets )) (PreH10 : ((@Forall Z) (Z.ge (349)) budgets )) (PreH11 : (SavingsPrefix budgets month cash savings )),
  (IntArray.full budget 12 budgets )
|--
  “ (0 <= (month + 1 )) ”
  &&  “ ((month + 1 ) <= 12) ”
  &&  “ (0 <= ((cash + (300 - (Znth month budgets 0) ) ) - (100 * ((cash + (300 - (Znth month budgets 0) ) ) ÷ 100 ) ) )) ”
  &&  “ (((cash + (300 - (Znth month budgets 0) ) ) - (100 * ((cash + (300 - (Znth month budgets 0) ) ) ÷ 100 ) ) ) < 100) ”
  &&  “ (0 <= (savings + ((cash + (300 - (Znth month budgets 0) ) ) ÷ 100 ) )) ”
  &&  “ ((savings + ((cash + (300 - (Znth month budgets 0) ) ) ÷ 100 ) ) <= (3 * (month + 1 ) )) ”
  &&  “ ((@Forall Z) (Z.le (0)) budgets ) ”
  &&  “ ((@Forall Z) (Z.ge (349)) budgets ) ”
  &&  “ (SavingsPrefix budgets (month + 1 ) ((cash + (300 - (Znth month budgets 0) ) ) - (100 * ((cash + (300 - (Znth month budgets 0) ) ) ÷ 100 ) ) ) (savings + ((cash + (300 - (Znth month budgets 0) ) ) ÷ 100 ) ) ) ”
  &&  (IntArray.full budget 12 budgets )
) \/
(
forall (budgets: (@list Z)) (month: Z) (cash: Z) (savings: Z)  (PreH1 : ((cash + (300 - (Znth month budgets 0) ) ) >= 0)) (PreH2 : (month < 12)) (PreH3 : (0 <= month)) (PreH4 : (month <= 12)) (PreH5 : (0 <= cash)) (PreH6 : (cash < 100)) (PreH7 : (0 <= savings)) (PreH8 : (savings <= (3 * month ))) (PreH9 : ((@Forall Z) (Z.le (0)) budgets )) (PreH10 : ((@Forall Z) (Z.ge (349)) budgets )) (PreH11 : (SavingsPrefix budgets month cash savings )),
  TT && emp 
|--
  “ (SavingsPrefix budgets (month + 1 ) ((cash + (300 - (Znth month budgets 0) ) ) - (100 * ((cash + (300 - (Znth month budgets 0) ) ) ÷ 100 ) ) ) (savings + ((cash + (300 - (Znth month budgets 0) ) ) ÷ 100 ) ) ) ”
  &&  “ ((savings + ((cash + (300 - (Znth month budgets 0) ) ) ÷ 100 ) ) <= (3 * (month + 1 ) )) ”
  &&  “ (0 <= (savings + ((cash + (300 - (Znth month budgets 0) ) ) ÷ 100 ) )) ”
  &&  “ (((cash + (300 - (Znth month budgets 0) ) ) - (100 * ((cash + (300 - (Znth month budgets 0) ) ) ÷ 100 ) ) ) < 100) ”
  &&  “ (0 <= ((cash + (300 - (Znth month budgets 0) ) ) - (100 * ((cash + (300 - (Znth month budgets 0) ) ) ÷ 100 ) ) )) ”
  &&  emp
).

Definition savings_plan_entail_wit_2_split_goal_1 :=
forall (budgets: (@list Z)) (month: Z) (cash: Z) (savings: Z)  (PreH1 : ((cash + (300 - (Znth month budgets 0) ) ) >= 0)) (PreH2 : (month < 12)) (PreH3 : (0 <= month)) (PreH4 : (month <= 12)) (PreH5 : (0 <= cash)) (PreH6 : (cash < 100)) (PreH7 : (0 <= savings)) (PreH8 : (savings <= (3 * month ))) (PreH9 : ((@Forall Z) (Z.le (0)) budgets )) (PreH10 : ((@Forall Z) (Z.ge (349)) budgets )) (PreH11 : (SavingsPrefix budgets month cash savings )),
  (SavingsPrefix budgets (month + 1 ) ((cash + (300 - (Znth month budgets 0) ) ) - (100 * ((cash + (300 - (Znth month budgets 0) ) ) ÷ 100 ) ) ) (savings + ((cash + (300 - (Znth month budgets 0) ) ) ÷ 100 ) ) )
.

Definition savings_plan_entail_wit_2_split_goal_2 :=
forall (budgets: (@list Z)) (month: Z) (cash: Z) (savings: Z)  (PreH1 : ((cash + (300 - (Znth month budgets 0) ) ) >= 0)) (PreH2 : (month < 12)) (PreH3 : (0 <= month)) (PreH4 : (month <= 12)) (PreH5 : (0 <= cash)) (PreH6 : (cash < 100)) (PreH7 : (0 <= savings)) (PreH8 : (savings <= (3 * month ))) (PreH9 : ((@Forall Z) (Z.le (0)) budgets )) (PreH10 : ((@Forall Z) (Z.ge (349)) budgets )) (PreH11 : (SavingsPrefix budgets month cash savings )),
  ((savings + ((cash + (300 - (Znth month budgets 0) ) ) ÷ 100 ) ) <= (3 * (month + 1 ) ))
.

Definition savings_plan_entail_wit_2_split_goal_3 :=
forall (budgets: (@list Z)) (month: Z) (cash: Z) (savings: Z)  (PreH1 : ((cash + (300 - (Znth month budgets 0) ) ) >= 0)) (PreH2 : (month < 12)) (PreH3 : (0 <= month)) (PreH4 : (month <= 12)) (PreH5 : (0 <= cash)) (PreH6 : (cash < 100)) (PreH7 : (0 <= savings)) (PreH8 : (savings <= (3 * month ))) (PreH9 : ((@Forall Z) (Z.le (0)) budgets )) (PreH10 : ((@Forall Z) (Z.ge (349)) budgets )) (PreH11 : (SavingsPrefix budgets month cash savings )),
  (0 <= (savings + ((cash + (300 - (Znth month budgets 0) ) ) ÷ 100 ) ))
.

Definition savings_plan_entail_wit_2_split_goal_4 :=
forall (budgets: (@list Z)) (month: Z) (cash: Z) (savings: Z)  (PreH1 : ((cash + (300 - (Znth month budgets 0) ) ) >= 0)) (PreH2 : (month < 12)) (PreH3 : (0 <= month)) (PreH4 : (month <= 12)) (PreH5 : (0 <= cash)) (PreH6 : (cash < 100)) (PreH7 : (0 <= savings)) (PreH8 : (savings <= (3 * month ))) (PreH9 : ((@Forall Z) (Z.le (0)) budgets )) (PreH10 : ((@Forall Z) (Z.ge (349)) budgets )) (PreH11 : (SavingsPrefix budgets month cash savings )),
  (((cash + (300 - (Znth month budgets 0) ) ) - (100 * ((cash + (300 - (Znth month budgets 0) ) ) ÷ 100 ) ) ) < 100)
.

Definition savings_plan_entail_wit_2_split_goal_5 :=
forall (budgets: (@list Z)) (month: Z) (cash: Z) (savings: Z)  (PreH1 : ((cash + (300 - (Znth month budgets 0) ) ) >= 0)) (PreH2 : (month < 12)) (PreH3 : (0 <= month)) (PreH4 : (month <= 12)) (PreH5 : (0 <= cash)) (PreH6 : (cash < 100)) (PreH7 : (0 <= savings)) (PreH8 : (savings <= (3 * month ))) (PreH9 : ((@Forall Z) (Z.le (0)) budgets )) (PreH10 : ((@Forall Z) (Z.ge (349)) budgets )) (PreH11 : (SavingsPrefix budgets month cash savings )),
  (0 <= ((cash + (300 - (Znth month budgets 0) ) ) - (100 * ((cash + (300 - (Znth month budgets 0) ) ) ÷ 100 ) ) ))
.

Definition savings_plan_return_wit_1 :=
(
forall (budgets: (@list Z)) (budget: Z) (month: Z) (cash: Z) (savings: Z)  (PreH1 : (month >= 12)) (PreH2 : (0 <= month)) (PreH3 : (month <= 12)) (PreH4 : (0 <= cash)) (PreH5 : (cash < 100)) (PreH6 : (0 <= savings)) (PreH7 : (savings <= (3 * month ))) (PreH8 : ((@Forall Z) (Z.le (0)) budgets )) (PreH9 : ((@Forall Z) (Z.ge (349)) budgets )) (PreH10 : (SavingsPrefix budgets month cash savings )),
  (IntArray.full budget 12 budgets )
|--
  “ (SavingsResult budgets (cash + (120 * savings ) ) ) ”
  &&  (IntArray.full budget 12 budgets )
) \/
(
forall (budgets: (@list Z)) (month: Z) (cash: Z) (savings: Z)  (PreH1 : (month >= 12)) (PreH2 : (0 <= month)) (PreH3 : (month <= 12)) (PreH4 : (0 <= cash)) (PreH5 : (cash < 100)) (PreH6 : (0 <= savings)) (PreH7 : (savings <= (3 * month ))) (PreH8 : ((@Forall Z) (Z.le (0)) budgets )) (PreH9 : ((@Forall Z) (Z.ge (349)) budgets )) (PreH10 : (SavingsPrefix budgets month cash savings )),
  TT && emp 
|--
  “ (SavingsResult budgets (cash + (120 * savings ) ) ) ”
  &&  emp
).

Definition savings_plan_return_wit_1_split_goal_1 :=
forall (budgets: (@list Z)) (month: Z) (cash: Z) (savings: Z)  (PreH1 : (month >= 12)) (PreH2 : (0 <= month)) (PreH3 : (month <= 12)) (PreH4 : (0 <= cash)) (PreH5 : (cash < 100)) (PreH6 : (0 <= savings)) (PreH7 : (savings <= (3 * month ))) (PreH8 : ((@Forall Z) (Z.le (0)) budgets )) (PreH9 : ((@Forall Z) (Z.ge (349)) budgets )) (PreH10 : (SavingsPrefix budgets month cash savings )),
  (SavingsResult budgets (cash + (120 * savings ) ) )
.

Definition savings_plan_return_wit_2 :=
(
forall (budgets: (@list Z)) (budget: Z) (month: Z) (cash: Z) (savings: Z)  (PreH1 : ((cash + (300 - (Znth month budgets 0) ) ) < 0)) (PreH2 : (month < 12)) (PreH3 : (0 <= month)) (PreH4 : (month <= 12)) (PreH5 : (0 <= cash)) (PreH6 : (cash < 100)) (PreH7 : (0 <= savings)) (PreH8 : (savings <= (3 * month ))) (PreH9 : ((@Forall Z) (Z.le (0)) budgets )) (PreH10 : ((@Forall Z) (Z.ge (349)) budgets )) (PreH11 : (SavingsPrefix budgets month cash savings )),
  (IntArray.full budget 12 budgets )
|--
  “ (SavingsResult budgets (-(month + 1 )) ) ”
  &&  (IntArray.full budget 12 budgets )
) \/
(
forall (budgets: (@list Z)) (month: Z) (cash: Z) (savings: Z)  (PreH1 : ((cash + (300 - (Znth month budgets 0) ) ) < 0)) (PreH2 : (month < 12)) (PreH3 : (0 <= month)) (PreH4 : (month <= 12)) (PreH5 : (0 <= cash)) (PreH6 : (cash < 100)) (PreH7 : (0 <= savings)) (PreH8 : (savings <= (3 * month ))) (PreH9 : ((@Forall Z) (Z.le (0)) budgets )) (PreH10 : ((@Forall Z) (Z.ge (349)) budgets )) (PreH11 : (SavingsPrefix budgets month cash savings )),
  TT && emp 
|--
  “ (SavingsResult budgets (-(month + 1 )) ) ”
  &&  emp
).

Definition savings_plan_return_wit_2_split_goal_1 :=
forall (budgets: (@list Z)) (month: Z) (cash: Z) (savings: Z)  (PreH1 : ((cash + (300 - (Znth month budgets 0) ) ) < 0)) (PreH2 : (month < 12)) (PreH3 : (0 <= month)) (PreH4 : (month <= 12)) (PreH5 : (0 <= cash)) (PreH6 : (cash < 100)) (PreH7 : (0 <= savings)) (PreH8 : (savings <= (3 * month ))) (PreH9 : ((@Forall Z) (Z.le (0)) budgets )) (PreH10 : ((@Forall Z) (Z.ge (349)) budgets )) (PreH11 : (SavingsPrefix budgets month cash savings )),
  (SavingsResult budgets (-(month + 1 )) )
.

Definition savings_plan_partial_solve_wit_1 :=
forall (budgets: (@list Z)) (budget: Z) (month: Z) (cash: Z) (savings: Z)  (PreH1 : (month < 12)) (PreH2 : (0 <= month)) (PreH3 : (month <= 12)) (PreH4 : (0 <= cash)) (PreH5 : (cash < 100)) (PreH6 : (0 <= savings)) (PreH7 : (savings <= (3 * month ))) (PreH8 : ((@Forall Z) (Z.le (0)) budgets )) (PreH9 : ((@Forall Z) (Z.ge (349)) budgets )) (PreH10 : (SavingsPrefix budgets month cash savings )),
  (IntArray.full budget 12 budgets )
|--
  “ (month < 12) ”
  &&  “ (0 <= month) ”
  &&  “ (month <= 12) ”
  &&  “ (0 <= cash) ”
  &&  “ (cash < 100) ”
  &&  “ (0 <= savings) ”
  &&  “ (savings <= (3 * month )) ”
  &&  “ ((@Forall Z) (Z.le (0)) budgets ) ”
  &&  “ ((@Forall Z) (Z.ge (349)) budgets ) ”
  &&  “ (SavingsPrefix budgets month cash savings ) ”
  &&  (((budget + (month * sizeof(INT)))) # Int  |-> (Znth month budgets 0))
  **  (IntArray.missing_i budget month 0 12 budgets )
.

Module Type VC_Correct.


Axiom proof_of_savings_plan_safety_wit_1 : savings_plan_safety_wit_1.
Axiom proof_of_savings_plan_safety_wit_2 : savings_plan_safety_wit_2.
Axiom proof_of_savings_plan_safety_wit_3 : savings_plan_safety_wit_3.
Axiom proof_of_savings_plan_safety_wit_4 : savings_plan_safety_wit_4.
Axiom proof_of_savings_plan_safety_wit_5 : savings_plan_safety_wit_5.
Axiom proof_of_savings_plan_safety_wit_6 : savings_plan_safety_wit_6.
Axiom proof_of_savings_plan_safety_wit_7 : savings_plan_safety_wit_7.
Axiom proof_of_savings_plan_safety_wit_8 : savings_plan_safety_wit_8.
Axiom proof_of_savings_plan_safety_wit_9 : savings_plan_safety_wit_9.
Axiom proof_of_savings_plan_safety_wit_10 : savings_plan_safety_wit_10.
Axiom proof_of_savings_plan_safety_wit_11 : savings_plan_safety_wit_11.
Axiom proof_of_savings_plan_safety_wit_12 : savings_plan_safety_wit_12.
Axiom proof_of_savings_plan_safety_wit_13 : savings_plan_safety_wit_13.
Axiom proof_of_savings_plan_safety_wit_14 : savings_plan_safety_wit_14.
Axiom proof_of_savings_plan_safety_wit_15 : savings_plan_safety_wit_15.
Axiom proof_of_savings_plan_safety_wit_16 : savings_plan_safety_wit_16.
Axiom proof_of_savings_plan_safety_wit_17 : savings_plan_safety_wit_17.
Axiom proof_of_savings_plan_safety_wit_18 : savings_plan_safety_wit_18.
Axiom proof_of_savings_plan_safety_wit_19 : savings_plan_safety_wit_19.
Axiom proof_of_savings_plan_safety_wit_20 : savings_plan_safety_wit_20.
Axiom proof_of_savings_plan_safety_wit_21 : savings_plan_safety_wit_21.
Axiom proof_of_savings_plan_safety_wit_22 : savings_plan_safety_wit_22.
Axiom proof_of_savings_plan_entail_wit_1 : savings_plan_entail_wit_1.
Axiom proof_of_savings_plan_entail_wit_2 : savings_plan_entail_wit_2.
Axiom proof_of_savings_plan_return_wit_1 : savings_plan_return_wit_1.
Axiom proof_of_savings_plan_return_wit_2 : savings_plan_return_wit_2.
Axiom proof_of_savings_plan_partial_solve_wit_1 : savings_plan_partial_solve_wit_1.

End VC_Correct.
