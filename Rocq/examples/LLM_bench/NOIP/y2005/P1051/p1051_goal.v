From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2005.P1051 Require Import p1051_c_program.
From SimpleC.Verification Require Import array2_strategy_goal.
From SimpleC.Verification Require Import array2_strategy_proof.
From SimpleC.EE.LLM_bench.NOIP.y2005.P1051 Require Import p1051_c_program_spec.
Import p1051_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2005.P1051.p1051_lib.
Local Open Scope sac_scope.

(*----- Function scholarship_amount -----*)

Definition scholarship_amount_safety_wit_1 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (0 <= final_score)) (PreH2 : (final_score <= 100)) (PreH3 : (0 <= class_score)) (PreH4 : (class_score <= 100)) (PreH5 : (0 <= is_cadre)) (PreH6 : (is_cadre <= 1)) (PreH7 : (0 <= is_western)) (PreH8 : (is_western <= 1)) (PreH9 : (0 <= paper_count)) (PreH10 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |->_)
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition scholarship_amount_safety_wit_2 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (0 <= final_score)) (PreH2 : (final_score <= 100)) (PreH3 : (0 <= class_score)) (PreH4 : (class_score <= 100)) (PreH5 : (0 <= is_cadre)) (PreH6 : (is_cadre <= 1)) (PreH7 : (0 <= is_western)) (PreH8 : (is_western <= 1)) (PreH9 : (0 <= paper_count)) (PreH10 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> 0)
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (80 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 80) ”
.

Definition scholarship_amount_safety_wit_3 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (final_score > 80)) (PreH2 : (0 <= final_score)) (PreH3 : (final_score <= 100)) (PreH4 : (0 <= class_score)) (PreH5 : (class_score <= 100)) (PreH6 : (0 <= is_cadre)) (PreH7 : (is_cadre <= 1)) (PreH8 : (0 <= is_western)) (PreH9 : (is_western <= 1)) (PreH10 : (0 <= paper_count)) (PreH11 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> 0)
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition scholarship_amount_safety_wit_4 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (paper_count > 0)) (PreH2 : (final_score > 80)) (PreH3 : (0 <= final_score)) (PreH4 : (final_score <= 100)) (PreH5 : (0 <= class_score)) (PreH6 : (class_score <= 100)) (PreH7 : (0 <= is_cadre)) (PreH8 : (is_cadre <= 1)) (PreH9 : (0 <= is_western)) (PreH10 : (is_western <= 1)) (PreH11 : (0 <= paper_count)) (PreH12 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> 0)
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ ((0 + 8000 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (0 + 8000 )) ”
.

Definition scholarship_amount_safety_wit_5 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (paper_count > 0)) (PreH2 : (final_score > 80)) (PreH3 : (0 <= final_score)) (PreH4 : (final_score <= 100)) (PreH5 : (0 <= class_score)) (PreH6 : (class_score <= 100)) (PreH7 : (0 <= is_cadre)) (PreH8 : (is_cadre <= 1)) (PreH9 : (0 <= is_western)) (PreH10 : (is_western <= 1)) (PreH11 : (0 <= paper_count)) (PreH12 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> 0)
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (8000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 8000) ”
.

Definition scholarship_amount_safety_wit_6 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (paper_count > 0)) (PreH2 : (final_score > 80)) (PreH3 : (0 <= final_score)) (PreH4 : (final_score <= 100)) (PreH5 : (0 <= class_score)) (PreH6 : (class_score <= 100)) (PreH7 : (0 <= is_cadre)) (PreH8 : (is_cadre <= 1)) (PreH9 : (0 <= is_western)) (PreH10 : (is_western <= 1)) (PreH11 : (0 <= paper_count)) (PreH12 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> (0 + 8000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (85 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 85) ”
.

Definition scholarship_amount_safety_wit_7 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (final_score <= 80)) (PreH2 : (0 <= final_score)) (PreH3 : (final_score <= 100)) (PreH4 : (0 <= class_score)) (PreH5 : (class_score <= 100)) (PreH6 : (0 <= is_cadre)) (PreH7 : (is_cadre <= 1)) (PreH8 : (0 <= is_western)) (PreH9 : (is_western <= 1)) (PreH10 : (0 <= paper_count)) (PreH11 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> 0)
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (85 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 85) ”
.

Definition scholarship_amount_safety_wit_8 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (paper_count <= 0)) (PreH2 : (final_score > 80)) (PreH3 : (0 <= final_score)) (PreH4 : (final_score <= 100)) (PreH5 : (0 <= class_score)) (PreH6 : (class_score <= 100)) (PreH7 : (0 <= is_cadre)) (PreH8 : (is_cadre <= 1)) (PreH9 : (0 <= is_western)) (PreH10 : (is_western <= 1)) (PreH11 : (0 <= paper_count)) (PreH12 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> 0)
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (85 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 85) ”
.

Definition scholarship_amount_safety_wit_9 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (final_score > 85)) (PreH2 : (final_score <= 80)) (PreH3 : (0 <= final_score)) (PreH4 : (final_score <= 100)) (PreH5 : (0 <= class_score)) (PreH6 : (class_score <= 100)) (PreH7 : (0 <= is_cadre)) (PreH8 : (is_cadre <= 1)) (PreH9 : (0 <= is_western)) (PreH10 : (is_western <= 1)) (PreH11 : (0 <= paper_count)) (PreH12 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> 0)
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ False ”
.

Definition scholarship_amount_safety_wit_10 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (final_score > 85)) (PreH2 : (paper_count <= 0)) (PreH3 : (final_score > 80)) (PreH4 : (0 <= final_score)) (PreH5 : (final_score <= 100)) (PreH6 : (0 <= class_score)) (PreH7 : (class_score <= 100)) (PreH8 : (0 <= is_cadre)) (PreH9 : (is_cadre <= 1)) (PreH10 : (0 <= is_western)) (PreH11 : (is_western <= 1)) (PreH12 : (0 <= paper_count)) (PreH13 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> 0)
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (80 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 80) ”
.

Definition scholarship_amount_safety_wit_11 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (final_score > 85)) (PreH2 : (paper_count > 0)) (PreH3 : (final_score > 80)) (PreH4 : (0 <= final_score)) (PreH5 : (final_score <= 100)) (PreH6 : (0 <= class_score)) (PreH7 : (class_score <= 100)) (PreH8 : (0 <= is_cadre)) (PreH9 : (is_cadre <= 1)) (PreH10 : (0 <= is_western)) (PreH11 : (is_western <= 1)) (PreH12 : (0 <= paper_count)) (PreH13 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> (0 + 8000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (80 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 80) ”
.

Definition scholarship_amount_safety_wit_12 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score > 80)) (PreH2 : (final_score > 85)) (PreH3 : (paper_count > 0)) (PreH4 : (final_score > 80)) (PreH5 : (0 <= final_score)) (PreH6 : (final_score <= 100)) (PreH7 : (0 <= class_score)) (PreH8 : (class_score <= 100)) (PreH9 : (0 <= is_cadre)) (PreH10 : (is_cadre <= 1)) (PreH11 : (0 <= is_western)) (PreH12 : (is_western <= 1)) (PreH13 : (0 <= paper_count)) (PreH14 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> (0 + 8000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (((0 + 8000 ) + 4000 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((0 + 8000 ) + 4000 )) ”
.

Definition scholarship_amount_safety_wit_13 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score > 80)) (PreH2 : (final_score > 85)) (PreH3 : (paper_count > 0)) (PreH4 : (final_score > 80)) (PreH5 : (0 <= final_score)) (PreH6 : (final_score <= 100)) (PreH7 : (0 <= class_score)) (PreH8 : (class_score <= 100)) (PreH9 : (0 <= is_cadre)) (PreH10 : (is_cadre <= 1)) (PreH11 : (0 <= is_western)) (PreH12 : (is_western <= 1)) (PreH13 : (0 <= paper_count)) (PreH14 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> (0 + 8000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (4000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4000) ”
.

Definition scholarship_amount_safety_wit_14 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score > 80)) (PreH2 : (final_score > 85)) (PreH3 : (paper_count <= 0)) (PreH4 : (final_score > 80)) (PreH5 : (0 <= final_score)) (PreH6 : (final_score <= 100)) (PreH7 : (0 <= class_score)) (PreH8 : (class_score <= 100)) (PreH9 : (0 <= is_cadre)) (PreH10 : (is_cadre <= 1)) (PreH11 : (0 <= is_western)) (PreH12 : (is_western <= 1)) (PreH13 : (0 <= paper_count)) (PreH14 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> 0)
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ ((0 + 4000 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (0 + 4000 )) ”
.

Definition scholarship_amount_safety_wit_15 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score > 80)) (PreH2 : (final_score > 85)) (PreH3 : (paper_count <= 0)) (PreH4 : (final_score > 80)) (PreH5 : (0 <= final_score)) (PreH6 : (final_score <= 100)) (PreH7 : (0 <= class_score)) (PreH8 : (class_score <= 100)) (PreH9 : (0 <= is_cadre)) (PreH10 : (is_cadre <= 1)) (PreH11 : (0 <= is_western)) (PreH12 : (is_western <= 1)) (PreH13 : (0 <= paper_count)) (PreH14 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> 0)
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (4000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4000) ”
.

Definition scholarship_amount_safety_wit_16 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score > 80)) (PreH2 : (final_score > 85)) (PreH3 : (paper_count > 0)) (PreH4 : (final_score > 80)) (PreH5 : (0 <= final_score)) (PreH6 : (final_score <= 100)) (PreH7 : (0 <= class_score)) (PreH8 : (class_score <= 100)) (PreH9 : (0 <= is_cadre)) (PreH10 : (is_cadre <= 1)) (PreH11 : (0 <= is_western)) (PreH12 : (is_western <= 1)) (PreH13 : (0 <= paper_count)) (PreH14 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> ((0 + 8000 ) + 4000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (90 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 90) ”
.

Definition scholarship_amount_safety_wit_17 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score > 80)) (PreH2 : (final_score > 85)) (PreH3 : (paper_count <= 0)) (PreH4 : (final_score > 80)) (PreH5 : (0 <= final_score)) (PreH6 : (final_score <= 100)) (PreH7 : (0 <= class_score)) (PreH8 : (class_score <= 100)) (PreH9 : (0 <= is_cadre)) (PreH10 : (is_cadre <= 1)) (PreH11 : (0 <= is_western)) (PreH12 : (is_western <= 1)) (PreH13 : (0 <= paper_count)) (PreH14 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> (0 + 4000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (90 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 90) ”
.

Definition scholarship_amount_safety_wit_18 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (final_score <= 85)) (PreH2 : (paper_count <= 0)) (PreH3 : (final_score > 80)) (PreH4 : (0 <= final_score)) (PreH5 : (final_score <= 100)) (PreH6 : (0 <= class_score)) (PreH7 : (class_score <= 100)) (PreH8 : (0 <= is_cadre)) (PreH9 : (is_cadre <= 1)) (PreH10 : (0 <= is_western)) (PreH11 : (is_western <= 1)) (PreH12 : (0 <= paper_count)) (PreH13 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> 0)
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (90 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 90) ”
.

Definition scholarship_amount_safety_wit_19 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (final_score <= 85)) (PreH2 : (final_score <= 80)) (PreH3 : (0 <= final_score)) (PreH4 : (final_score <= 100)) (PreH5 : (0 <= class_score)) (PreH6 : (class_score <= 100)) (PreH7 : (0 <= is_cadre)) (PreH8 : (is_cadre <= 1)) (PreH9 : (0 <= is_western)) (PreH10 : (is_western <= 1)) (PreH11 : (0 <= paper_count)) (PreH12 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> 0)
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (90 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 90) ”
.

Definition scholarship_amount_safety_wit_20 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (final_score <= 85)) (PreH2 : (paper_count > 0)) (PreH3 : (final_score > 80)) (PreH4 : (0 <= final_score)) (PreH5 : (final_score <= 100)) (PreH6 : (0 <= class_score)) (PreH7 : (class_score <= 100)) (PreH8 : (0 <= is_cadre)) (PreH9 : (is_cadre <= 1)) (PreH10 : (0 <= is_western)) (PreH11 : (is_western <= 1)) (PreH12 : (0 <= paper_count)) (PreH13 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> (0 + 8000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (90 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 90) ”
.

Definition scholarship_amount_safety_wit_21 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score <= 80)) (PreH2 : (final_score > 85)) (PreH3 : (paper_count > 0)) (PreH4 : (final_score > 80)) (PreH5 : (0 <= final_score)) (PreH6 : (final_score <= 100)) (PreH7 : (0 <= class_score)) (PreH8 : (class_score <= 100)) (PreH9 : (0 <= is_cadre)) (PreH10 : (is_cadre <= 1)) (PreH11 : (0 <= is_western)) (PreH12 : (is_western <= 1)) (PreH13 : (0 <= paper_count)) (PreH14 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> (0 + 8000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (90 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 90) ”
.

Definition scholarship_amount_safety_wit_22 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score <= 80)) (PreH2 : (final_score > 85)) (PreH3 : (paper_count <= 0)) (PreH4 : (final_score > 80)) (PreH5 : (0 <= final_score)) (PreH6 : (final_score <= 100)) (PreH7 : (0 <= class_score)) (PreH8 : (class_score <= 100)) (PreH9 : (0 <= is_cadre)) (PreH10 : (is_cadre <= 1)) (PreH11 : (0 <= is_western)) (PreH12 : (is_western <= 1)) (PreH13 : (0 <= paper_count)) (PreH14 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> 0)
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (90 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 90) ”
.

Definition scholarship_amount_safety_wit_23 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (final_score > 90)) (PreH2 : (final_score <= 85)) (PreH3 : (paper_count <= 0)) (PreH4 : (final_score > 80)) (PreH5 : (0 <= final_score)) (PreH6 : (final_score <= 100)) (PreH7 : (0 <= class_score)) (PreH8 : (class_score <= 100)) (PreH9 : (0 <= is_cadre)) (PreH10 : (is_cadre <= 1)) (PreH11 : (0 <= is_western)) (PreH12 : (is_western <= 1)) (PreH13 : (0 <= paper_count)) (PreH14 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> 0)
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ False ”
.

Definition scholarship_amount_safety_wit_24 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (final_score > 90)) (PreH2 : (final_score <= 85)) (PreH3 : (final_score <= 80)) (PreH4 : (0 <= final_score)) (PreH5 : (final_score <= 100)) (PreH6 : (0 <= class_score)) (PreH7 : (class_score <= 100)) (PreH8 : (0 <= is_cadre)) (PreH9 : (is_cadre <= 1)) (PreH10 : (0 <= is_western)) (PreH11 : (is_western <= 1)) (PreH12 : (0 <= paper_count)) (PreH13 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> 0)
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ False ”
.

Definition scholarship_amount_safety_wit_25 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (final_score > 90)) (PreH2 : (final_score <= 85)) (PreH3 : (paper_count > 0)) (PreH4 : (final_score > 80)) (PreH5 : (0 <= final_score)) (PreH6 : (final_score <= 100)) (PreH7 : (0 <= class_score)) (PreH8 : (class_score <= 100)) (PreH9 : (0 <= is_cadre)) (PreH10 : (is_cadre <= 1)) (PreH11 : (0 <= is_western)) (PreH12 : (is_western <= 1)) (PreH13 : (0 <= paper_count)) (PreH14 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> (0 + 8000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ False ”
.

Definition scholarship_amount_safety_wit_26 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (final_score > 90)) (PreH2 : (class_score > 80)) (PreH3 : (final_score > 85)) (PreH4 : (paper_count > 0)) (PreH5 : (final_score > 80)) (PreH6 : (0 <= final_score)) (PreH7 : (final_score <= 100)) (PreH8 : (0 <= class_score)) (PreH9 : (class_score <= 100)) (PreH10 : (0 <= is_cadre)) (PreH11 : (is_cadre <= 1)) (PreH12 : (0 <= is_western)) (PreH13 : (is_western <= 1)) (PreH14 : (0 <= paper_count)) (PreH15 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> ((0 + 8000 ) + 4000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ ((((0 + 8000 ) + 4000 ) + 2000 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((0 + 8000 ) + 4000 ) + 2000 )) ”
.

Definition scholarship_amount_safety_wit_27 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (final_score > 90)) (PreH2 : (class_score > 80)) (PreH3 : (final_score > 85)) (PreH4 : (paper_count > 0)) (PreH5 : (final_score > 80)) (PreH6 : (0 <= final_score)) (PreH7 : (final_score <= 100)) (PreH8 : (0 <= class_score)) (PreH9 : (class_score <= 100)) (PreH10 : (0 <= is_cadre)) (PreH11 : (is_cadre <= 1)) (PreH12 : (0 <= is_western)) (PreH13 : (is_western <= 1)) (PreH14 : (0 <= paper_count)) (PreH15 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> ((0 + 8000 ) + 4000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (2000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2000) ”
.

Definition scholarship_amount_safety_wit_28 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (final_score > 90)) (PreH2 : (class_score > 80)) (PreH3 : (final_score > 85)) (PreH4 : (paper_count <= 0)) (PreH5 : (final_score > 80)) (PreH6 : (0 <= final_score)) (PreH7 : (final_score <= 100)) (PreH8 : (0 <= class_score)) (PreH9 : (class_score <= 100)) (PreH10 : (0 <= is_cadre)) (PreH11 : (is_cadre <= 1)) (PreH12 : (0 <= is_western)) (PreH13 : (is_western <= 1)) (PreH14 : (0 <= paper_count)) (PreH15 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> (0 + 4000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (((0 + 4000 ) + 2000 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((0 + 4000 ) + 2000 )) ”
.

Definition scholarship_amount_safety_wit_29 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (final_score > 90)) (PreH2 : (class_score > 80)) (PreH3 : (final_score > 85)) (PreH4 : (paper_count <= 0)) (PreH5 : (final_score > 80)) (PreH6 : (0 <= final_score)) (PreH7 : (final_score <= 100)) (PreH8 : (0 <= class_score)) (PreH9 : (class_score <= 100)) (PreH10 : (0 <= is_cadre)) (PreH11 : (is_cadre <= 1)) (PreH12 : (0 <= is_western)) (PreH13 : (is_western <= 1)) (PreH14 : (0 <= paper_count)) (PreH15 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> (0 + 4000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (2000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2000) ”
.

Definition scholarship_amount_safety_wit_30 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (final_score > 90)) (PreH2 : (class_score <= 80)) (PreH3 : (final_score > 85)) (PreH4 : (paper_count > 0)) (PreH5 : (final_score > 80)) (PreH6 : (0 <= final_score)) (PreH7 : (final_score <= 100)) (PreH8 : (0 <= class_score)) (PreH9 : (class_score <= 100)) (PreH10 : (0 <= is_cadre)) (PreH11 : (is_cadre <= 1)) (PreH12 : (0 <= is_western)) (PreH13 : (is_western <= 1)) (PreH14 : (0 <= paper_count)) (PreH15 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> (0 + 8000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (((0 + 8000 ) + 2000 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((0 + 8000 ) + 2000 )) ”
.

Definition scholarship_amount_safety_wit_31 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (final_score > 90)) (PreH2 : (class_score <= 80)) (PreH3 : (final_score > 85)) (PreH4 : (paper_count > 0)) (PreH5 : (final_score > 80)) (PreH6 : (0 <= final_score)) (PreH7 : (final_score <= 100)) (PreH8 : (0 <= class_score)) (PreH9 : (class_score <= 100)) (PreH10 : (0 <= is_cadre)) (PreH11 : (is_cadre <= 1)) (PreH12 : (0 <= is_western)) (PreH13 : (is_western <= 1)) (PreH14 : (0 <= paper_count)) (PreH15 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> (0 + 8000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (2000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2000) ”
.

Definition scholarship_amount_safety_wit_32 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (final_score > 90)) (PreH2 : (class_score <= 80)) (PreH3 : (final_score > 85)) (PreH4 : (paper_count <= 0)) (PreH5 : (final_score > 80)) (PreH6 : (0 <= final_score)) (PreH7 : (final_score <= 100)) (PreH8 : (0 <= class_score)) (PreH9 : (class_score <= 100)) (PreH10 : (0 <= is_cadre)) (PreH11 : (is_cadre <= 1)) (PreH12 : (0 <= is_western)) (PreH13 : (is_western <= 1)) (PreH14 : (0 <= paper_count)) (PreH15 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> 0)
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ ((0 + 2000 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (0 + 2000 )) ”
.

Definition scholarship_amount_safety_wit_33 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (final_score > 90)) (PreH2 : (class_score <= 80)) (PreH3 : (final_score > 85)) (PreH4 : (paper_count <= 0)) (PreH5 : (final_score > 80)) (PreH6 : (0 <= final_score)) (PreH7 : (final_score <= 100)) (PreH8 : (0 <= class_score)) (PreH9 : (class_score <= 100)) (PreH10 : (0 <= is_cadre)) (PreH11 : (is_cadre <= 1)) (PreH12 : (0 <= is_western)) (PreH13 : (is_western <= 1)) (PreH14 : (0 <= paper_count)) (PreH15 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> 0)
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (2000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2000) ”
.

Definition scholarship_amount_safety_wit_34 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (final_score > 90)) (PreH2 : (class_score > 80)) (PreH3 : (final_score > 85)) (PreH4 : (paper_count > 0)) (PreH5 : (final_score > 80)) (PreH6 : (0 <= final_score)) (PreH7 : (final_score <= 100)) (PreH8 : (0 <= class_score)) (PreH9 : (class_score <= 100)) (PreH10 : (0 <= is_cadre)) (PreH11 : (is_cadre <= 1)) (PreH12 : (0 <= is_western)) (PreH13 : (is_western <= 1)) (PreH14 : (0 <= paper_count)) (PreH15 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> (((0 + 8000 ) + 4000 ) + 2000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (85 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 85) ”
.

Definition scholarship_amount_safety_wit_35 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (final_score > 90)) (PreH2 : (class_score > 80)) (PreH3 : (final_score > 85)) (PreH4 : (paper_count <= 0)) (PreH5 : (final_score > 80)) (PreH6 : (0 <= final_score)) (PreH7 : (final_score <= 100)) (PreH8 : (0 <= class_score)) (PreH9 : (class_score <= 100)) (PreH10 : (0 <= is_cadre)) (PreH11 : (is_cadre <= 1)) (PreH12 : (0 <= is_western)) (PreH13 : (is_western <= 1)) (PreH14 : (0 <= paper_count)) (PreH15 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> ((0 + 4000 ) + 2000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (85 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 85) ”
.

Definition scholarship_amount_safety_wit_36 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (final_score > 90)) (PreH2 : (class_score <= 80)) (PreH3 : (final_score > 85)) (PreH4 : (paper_count > 0)) (PreH5 : (final_score > 80)) (PreH6 : (0 <= final_score)) (PreH7 : (final_score <= 100)) (PreH8 : (0 <= class_score)) (PreH9 : (class_score <= 100)) (PreH10 : (0 <= is_cadre)) (PreH11 : (is_cadre <= 1)) (PreH12 : (0 <= is_western)) (PreH13 : (is_western <= 1)) (PreH14 : (0 <= paper_count)) (PreH15 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> ((0 + 8000 ) + 2000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (85 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 85) ”
.

Definition scholarship_amount_safety_wit_37 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (final_score > 90)) (PreH2 : (class_score <= 80)) (PreH3 : (final_score > 85)) (PreH4 : (paper_count <= 0)) (PreH5 : (final_score > 80)) (PreH6 : (0 <= final_score)) (PreH7 : (final_score <= 100)) (PreH8 : (0 <= class_score)) (PreH9 : (class_score <= 100)) (PreH10 : (0 <= is_cadre)) (PreH11 : (is_cadre <= 1)) (PreH12 : (0 <= is_western)) (PreH13 : (is_western <= 1)) (PreH14 : (0 <= paper_count)) (PreH15 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> (0 + 2000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (85 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 85) ”
.

Definition scholarship_amount_safety_wit_38 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (final_score <= 90)) (PreH2 : (class_score > 80)) (PreH3 : (final_score > 85)) (PreH4 : (paper_count > 0)) (PreH5 : (final_score > 80)) (PreH6 : (0 <= final_score)) (PreH7 : (final_score <= 100)) (PreH8 : (0 <= class_score)) (PreH9 : (class_score <= 100)) (PreH10 : (0 <= is_cadre)) (PreH11 : (is_cadre <= 1)) (PreH12 : (0 <= is_western)) (PreH13 : (is_western <= 1)) (PreH14 : (0 <= paper_count)) (PreH15 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> ((0 + 8000 ) + 4000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (85 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 85) ”
.

Definition scholarship_amount_safety_wit_39 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (final_score <= 90)) (PreH2 : (class_score > 80)) (PreH3 : (final_score > 85)) (PreH4 : (paper_count <= 0)) (PreH5 : (final_score > 80)) (PreH6 : (0 <= final_score)) (PreH7 : (final_score <= 100)) (PreH8 : (0 <= class_score)) (PreH9 : (class_score <= 100)) (PreH10 : (0 <= is_cadre)) (PreH11 : (is_cadre <= 1)) (PreH12 : (0 <= is_western)) (PreH13 : (is_western <= 1)) (PreH14 : (0 <= paper_count)) (PreH15 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> (0 + 4000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (85 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 85) ”
.

Definition scholarship_amount_safety_wit_40 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (final_score <= 90)) (PreH2 : (final_score <= 85)) (PreH3 : (paper_count <= 0)) (PreH4 : (final_score > 80)) (PreH5 : (0 <= final_score)) (PreH6 : (final_score <= 100)) (PreH7 : (0 <= class_score)) (PreH8 : (class_score <= 100)) (PreH9 : (0 <= is_cadre)) (PreH10 : (is_cadre <= 1)) (PreH11 : (0 <= is_western)) (PreH12 : (is_western <= 1)) (PreH13 : (0 <= paper_count)) (PreH14 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> 0)
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (85 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 85) ”
.

Definition scholarship_amount_safety_wit_41 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (final_score <= 90)) (PreH2 : (final_score <= 85)) (PreH3 : (final_score <= 80)) (PreH4 : (0 <= final_score)) (PreH5 : (final_score <= 100)) (PreH6 : (0 <= class_score)) (PreH7 : (class_score <= 100)) (PreH8 : (0 <= is_cadre)) (PreH9 : (is_cadre <= 1)) (PreH10 : (0 <= is_western)) (PreH11 : (is_western <= 1)) (PreH12 : (0 <= paper_count)) (PreH13 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> 0)
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (85 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 85) ”
.

Definition scholarship_amount_safety_wit_42 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (final_score <= 90)) (PreH2 : (final_score <= 85)) (PreH3 : (paper_count > 0)) (PreH4 : (final_score > 80)) (PreH5 : (0 <= final_score)) (PreH6 : (final_score <= 100)) (PreH7 : (0 <= class_score)) (PreH8 : (class_score <= 100)) (PreH9 : (0 <= is_cadre)) (PreH10 : (is_cadre <= 1)) (PreH11 : (0 <= is_western)) (PreH12 : (is_western <= 1)) (PreH13 : (0 <= paper_count)) (PreH14 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> (0 + 8000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (85 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 85) ”
.

Definition scholarship_amount_safety_wit_43 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (final_score <= 90)) (PreH2 : (class_score <= 80)) (PreH3 : (final_score > 85)) (PreH4 : (paper_count > 0)) (PreH5 : (final_score > 80)) (PreH6 : (0 <= final_score)) (PreH7 : (final_score <= 100)) (PreH8 : (0 <= class_score)) (PreH9 : (class_score <= 100)) (PreH10 : (0 <= is_cadre)) (PreH11 : (is_cadre <= 1)) (PreH12 : (0 <= is_western)) (PreH13 : (is_western <= 1)) (PreH14 : (0 <= paper_count)) (PreH15 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> (0 + 8000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (85 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 85) ”
.

Definition scholarship_amount_safety_wit_44 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (final_score <= 90)) (PreH2 : (class_score <= 80)) (PreH3 : (final_score > 85)) (PreH4 : (paper_count <= 0)) (PreH5 : (final_score > 80)) (PreH6 : (0 <= final_score)) (PreH7 : (final_score <= 100)) (PreH8 : (0 <= class_score)) (PreH9 : (class_score <= 100)) (PreH10 : (0 <= is_cadre)) (PreH11 : (is_cadre <= 1)) (PreH12 : (0 <= is_western)) (PreH13 : (is_western <= 1)) (PreH14 : (0 <= paper_count)) (PreH15 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> 0)
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (85 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 85) ”
.

Definition scholarship_amount_safety_wit_45 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (final_score <= 85)) (PreH2 : (final_score > 90)) (PreH3 : (class_score > 80)) (PreH4 : (final_score > 85)) (PreH5 : (paper_count > 0)) (PreH6 : (final_score > 80)) (PreH7 : (0 <= final_score)) (PreH8 : (final_score <= 100)) (PreH9 : (0 <= class_score)) (PreH10 : (class_score <= 100)) (PreH11 : (0 <= is_cadre)) (PreH12 : (is_cadre <= 1)) (PreH13 : (0 <= is_western)) (PreH14 : (is_western <= 1)) (PreH15 : (0 <= paper_count)) (PreH16 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> (((0 + 8000 ) + 4000 ) + 2000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ False ”
.

Definition scholarship_amount_safety_wit_46 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (final_score <= 85)) (PreH2 : (final_score > 90)) (PreH3 : (class_score > 80)) (PreH4 : (final_score > 85)) (PreH5 : (paper_count <= 0)) (PreH6 : (final_score > 80)) (PreH7 : (0 <= final_score)) (PreH8 : (final_score <= 100)) (PreH9 : (0 <= class_score)) (PreH10 : (class_score <= 100)) (PreH11 : (0 <= is_cadre)) (PreH12 : (is_cadre <= 1)) (PreH13 : (0 <= is_western)) (PreH14 : (is_western <= 1)) (PreH15 : (0 <= paper_count)) (PreH16 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> ((0 + 4000 ) + 2000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ False ”
.

Definition scholarship_amount_safety_wit_47 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (final_score <= 85)) (PreH2 : (final_score > 90)) (PreH3 : (class_score <= 80)) (PreH4 : (final_score > 85)) (PreH5 : (paper_count > 0)) (PreH6 : (final_score > 80)) (PreH7 : (0 <= final_score)) (PreH8 : (final_score <= 100)) (PreH9 : (0 <= class_score)) (PreH10 : (class_score <= 100)) (PreH11 : (0 <= is_cadre)) (PreH12 : (is_cadre <= 1)) (PreH13 : (0 <= is_western)) (PreH14 : (is_western <= 1)) (PreH15 : (0 <= paper_count)) (PreH16 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> ((0 + 8000 ) + 2000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ False ”
.

Definition scholarship_amount_safety_wit_48 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (final_score <= 85)) (PreH2 : (final_score > 90)) (PreH3 : (class_score <= 80)) (PreH4 : (final_score > 85)) (PreH5 : (paper_count <= 0)) (PreH6 : (final_score > 80)) (PreH7 : (0 <= final_score)) (PreH8 : (final_score <= 100)) (PreH9 : (0 <= class_score)) (PreH10 : (class_score <= 100)) (PreH11 : (0 <= is_cadre)) (PreH12 : (is_cadre <= 1)) (PreH13 : (0 <= is_western)) (PreH14 : (is_western <= 1)) (PreH15 : (0 <= paper_count)) (PreH16 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> (0 + 2000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ False ”
.

Definition scholarship_amount_safety_wit_49 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (final_score <= 85)) (PreH2 : (final_score <= 90)) (PreH3 : (class_score > 80)) (PreH4 : (final_score > 85)) (PreH5 : (paper_count > 0)) (PreH6 : (final_score > 80)) (PreH7 : (0 <= final_score)) (PreH8 : (final_score <= 100)) (PreH9 : (0 <= class_score)) (PreH10 : (class_score <= 100)) (PreH11 : (0 <= is_cadre)) (PreH12 : (is_cadre <= 1)) (PreH13 : (0 <= is_western)) (PreH14 : (is_western <= 1)) (PreH15 : (0 <= paper_count)) (PreH16 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> ((0 + 8000 ) + 4000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ False ”
.

Definition scholarship_amount_safety_wit_50 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (final_score <= 85)) (PreH2 : (final_score <= 90)) (PreH3 : (class_score > 80)) (PreH4 : (final_score > 85)) (PreH5 : (paper_count <= 0)) (PreH6 : (final_score > 80)) (PreH7 : (0 <= final_score)) (PreH8 : (final_score <= 100)) (PreH9 : (0 <= class_score)) (PreH10 : (class_score <= 100)) (PreH11 : (0 <= is_cadre)) (PreH12 : (is_cadre <= 1)) (PreH13 : (0 <= is_western)) (PreH14 : (is_western <= 1)) (PreH15 : (0 <= paper_count)) (PreH16 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> (0 + 4000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ False ”
.

Definition scholarship_amount_safety_wit_51 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (final_score > 85)) (PreH2 : (final_score <= 90)) (PreH3 : (final_score <= 85)) (PreH4 : (paper_count <= 0)) (PreH5 : (final_score > 80)) (PreH6 : (0 <= final_score)) (PreH7 : (final_score <= 100)) (PreH8 : (0 <= class_score)) (PreH9 : (class_score <= 100)) (PreH10 : (0 <= is_cadre)) (PreH11 : (is_cadre <= 1)) (PreH12 : (0 <= is_western)) (PreH13 : (is_western <= 1)) (PreH14 : (0 <= paper_count)) (PreH15 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> 0)
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ False ”
.

Definition scholarship_amount_safety_wit_52 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (final_score > 85)) (PreH2 : (final_score <= 90)) (PreH3 : (final_score <= 85)) (PreH4 : (final_score <= 80)) (PreH5 : (0 <= final_score)) (PreH6 : (final_score <= 100)) (PreH7 : (0 <= class_score)) (PreH8 : (class_score <= 100)) (PreH9 : (0 <= is_cadre)) (PreH10 : (is_cadre <= 1)) (PreH11 : (0 <= is_western)) (PreH12 : (is_western <= 1)) (PreH13 : (0 <= paper_count)) (PreH14 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> 0)
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ False ”
.

Definition scholarship_amount_safety_wit_53 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (final_score > 85)) (PreH2 : (final_score <= 90)) (PreH3 : (final_score <= 85)) (PreH4 : (paper_count > 0)) (PreH5 : (final_score > 80)) (PreH6 : (0 <= final_score)) (PreH7 : (final_score <= 100)) (PreH8 : (0 <= class_score)) (PreH9 : (class_score <= 100)) (PreH10 : (0 <= is_cadre)) (PreH11 : (is_cadre <= 1)) (PreH12 : (0 <= is_western)) (PreH13 : (is_western <= 1)) (PreH14 : (0 <= paper_count)) (PreH15 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> (0 + 8000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ False ”
.

Definition scholarship_amount_safety_wit_54 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (final_score <= 85)) (PreH2 : (final_score <= 90)) (PreH3 : (class_score <= 80)) (PreH4 : (final_score > 85)) (PreH5 : (paper_count > 0)) (PreH6 : (final_score > 80)) (PreH7 : (0 <= final_score)) (PreH8 : (final_score <= 100)) (PreH9 : (0 <= class_score)) (PreH10 : (class_score <= 100)) (PreH11 : (0 <= is_cadre)) (PreH12 : (is_cadre <= 1)) (PreH13 : (0 <= is_western)) (PreH14 : (is_western <= 1)) (PreH15 : (0 <= paper_count)) (PreH16 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> (0 + 8000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ False ”
.

Definition scholarship_amount_safety_wit_55 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (final_score <= 85)) (PreH2 : (final_score <= 90)) (PreH3 : (class_score <= 80)) (PreH4 : (final_score > 85)) (PreH5 : (paper_count <= 0)) (PreH6 : (final_score > 80)) (PreH7 : (0 <= final_score)) (PreH8 : (final_score <= 100)) (PreH9 : (0 <= class_score)) (PreH10 : (class_score <= 100)) (PreH11 : (0 <= is_cadre)) (PreH12 : (is_cadre <= 1)) (PreH13 : (0 <= is_western)) (PreH14 : (is_western <= 1)) (PreH15 : (0 <= paper_count)) (PreH16 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> 0)
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ False ”
.

Definition scholarship_amount_safety_wit_56 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (final_score > 85)) (PreH2 : (final_score <= 90)) (PreH3 : (class_score <= 80)) (PreH4 : (final_score > 85)) (PreH5 : (paper_count <= 0)) (PreH6 : (final_score > 80)) (PreH7 : (0 <= final_score)) (PreH8 : (final_score <= 100)) (PreH9 : (0 <= class_score)) (PreH10 : (class_score <= 100)) (PreH11 : (0 <= is_cadre)) (PreH12 : (is_cadre <= 1)) (PreH13 : (0 <= is_western)) (PreH14 : (is_western <= 1)) (PreH15 : (0 <= paper_count)) (PreH16 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> 0)
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition scholarship_amount_safety_wit_57 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (final_score > 85)) (PreH2 : (final_score <= 90)) (PreH3 : (class_score <= 80)) (PreH4 : (final_score > 85)) (PreH5 : (paper_count > 0)) (PreH6 : (final_score > 80)) (PreH7 : (0 <= final_score)) (PreH8 : (final_score <= 100)) (PreH9 : (0 <= class_score)) (PreH10 : (class_score <= 100)) (PreH11 : (0 <= is_cadre)) (PreH12 : (is_cadre <= 1)) (PreH13 : (0 <= is_western)) (PreH14 : (is_western <= 1)) (PreH15 : (0 <= paper_count)) (PreH16 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> (0 + 8000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition scholarship_amount_safety_wit_58 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (final_score > 85)) (PreH2 : (final_score <= 90)) (PreH3 : (class_score > 80)) (PreH4 : (final_score > 85)) (PreH5 : (paper_count <= 0)) (PreH6 : (final_score > 80)) (PreH7 : (0 <= final_score)) (PreH8 : (final_score <= 100)) (PreH9 : (0 <= class_score)) (PreH10 : (class_score <= 100)) (PreH11 : (0 <= is_cadre)) (PreH12 : (is_cadre <= 1)) (PreH13 : (0 <= is_western)) (PreH14 : (is_western <= 1)) (PreH15 : (0 <= paper_count)) (PreH16 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> (0 + 4000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition scholarship_amount_safety_wit_59 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (final_score > 85)) (PreH2 : (final_score <= 90)) (PreH3 : (class_score > 80)) (PreH4 : (final_score > 85)) (PreH5 : (paper_count > 0)) (PreH6 : (final_score > 80)) (PreH7 : (0 <= final_score)) (PreH8 : (final_score <= 100)) (PreH9 : (0 <= class_score)) (PreH10 : (class_score <= 100)) (PreH11 : (0 <= is_cadre)) (PreH12 : (is_cadre <= 1)) (PreH13 : (0 <= is_western)) (PreH14 : (is_western <= 1)) (PreH15 : (0 <= paper_count)) (PreH16 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> ((0 + 8000 ) + 4000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition scholarship_amount_safety_wit_60 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (final_score > 85)) (PreH2 : (final_score > 90)) (PreH3 : (class_score <= 80)) (PreH4 : (final_score > 85)) (PreH5 : (paper_count <= 0)) (PreH6 : (final_score > 80)) (PreH7 : (0 <= final_score)) (PreH8 : (final_score <= 100)) (PreH9 : (0 <= class_score)) (PreH10 : (class_score <= 100)) (PreH11 : (0 <= is_cadre)) (PreH12 : (is_cadre <= 1)) (PreH13 : (0 <= is_western)) (PreH14 : (is_western <= 1)) (PreH15 : (0 <= paper_count)) (PreH16 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> (0 + 2000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition scholarship_amount_safety_wit_61 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (final_score > 85)) (PreH2 : (final_score > 90)) (PreH3 : (class_score <= 80)) (PreH4 : (final_score > 85)) (PreH5 : (paper_count > 0)) (PreH6 : (final_score > 80)) (PreH7 : (0 <= final_score)) (PreH8 : (final_score <= 100)) (PreH9 : (0 <= class_score)) (PreH10 : (class_score <= 100)) (PreH11 : (0 <= is_cadre)) (PreH12 : (is_cadre <= 1)) (PreH13 : (0 <= is_western)) (PreH14 : (is_western <= 1)) (PreH15 : (0 <= paper_count)) (PreH16 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> ((0 + 8000 ) + 2000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition scholarship_amount_safety_wit_62 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (final_score > 85)) (PreH2 : (final_score > 90)) (PreH3 : (class_score > 80)) (PreH4 : (final_score > 85)) (PreH5 : (paper_count <= 0)) (PreH6 : (final_score > 80)) (PreH7 : (0 <= final_score)) (PreH8 : (final_score <= 100)) (PreH9 : (0 <= class_score)) (PreH10 : (class_score <= 100)) (PreH11 : (0 <= is_cadre)) (PreH12 : (is_cadre <= 1)) (PreH13 : (0 <= is_western)) (PreH14 : (is_western <= 1)) (PreH15 : (0 <= paper_count)) (PreH16 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> ((0 + 4000 ) + 2000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition scholarship_amount_safety_wit_63 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (final_score > 85)) (PreH2 : (final_score > 90)) (PreH3 : (class_score > 80)) (PreH4 : (final_score > 85)) (PreH5 : (paper_count > 0)) (PreH6 : (final_score > 80)) (PreH7 : (0 <= final_score)) (PreH8 : (final_score <= 100)) (PreH9 : (0 <= class_score)) (PreH10 : (class_score <= 100)) (PreH11 : (0 <= is_cadre)) (PreH12 : (is_cadre <= 1)) (PreH13 : (0 <= is_western)) (PreH14 : (is_western <= 1)) (PreH15 : (0 <= paper_count)) (PreH16 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> (((0 + 8000 ) + 4000 ) + 2000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition scholarship_amount_safety_wit_64 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_western = 1)) (PreH2 : (final_score > 85)) (PreH3 : (final_score > 90)) (PreH4 : (class_score > 80)) (PreH5 : (final_score > 85)) (PreH6 : (paper_count > 0)) (PreH7 : (final_score > 80)) (PreH8 : (0 <= final_score)) (PreH9 : (final_score <= 100)) (PreH10 : (0 <= class_score)) (PreH11 : (class_score <= 100)) (PreH12 : (0 <= is_cadre)) (PreH13 : (is_cadre <= 1)) (PreH14 : (0 <= is_western)) (PreH15 : (is_western <= 1)) (PreH16 : (0 <= paper_count)) (PreH17 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> (((0 + 8000 ) + 4000 ) + 2000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (((((0 + 8000 ) + 4000 ) + 2000 ) + 1000 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((0 + 8000 ) + 4000 ) + 2000 ) + 1000 )) ”
.

Definition scholarship_amount_safety_wit_65 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_western = 1)) (PreH2 : (final_score > 85)) (PreH3 : (final_score > 90)) (PreH4 : (class_score > 80)) (PreH5 : (final_score > 85)) (PreH6 : (paper_count > 0)) (PreH7 : (final_score > 80)) (PreH8 : (0 <= final_score)) (PreH9 : (final_score <= 100)) (PreH10 : (0 <= class_score)) (PreH11 : (class_score <= 100)) (PreH12 : (0 <= is_cadre)) (PreH13 : (is_cadre <= 1)) (PreH14 : (0 <= is_western)) (PreH15 : (is_western <= 1)) (PreH16 : (0 <= paper_count)) (PreH17 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> (((0 + 8000 ) + 4000 ) + 2000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (1000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000) ”
.

Definition scholarship_amount_safety_wit_66 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_western = 1)) (PreH2 : (final_score > 85)) (PreH3 : (final_score > 90)) (PreH4 : (class_score > 80)) (PreH5 : (final_score > 85)) (PreH6 : (paper_count <= 0)) (PreH7 : (final_score > 80)) (PreH8 : (0 <= final_score)) (PreH9 : (final_score <= 100)) (PreH10 : (0 <= class_score)) (PreH11 : (class_score <= 100)) (PreH12 : (0 <= is_cadre)) (PreH13 : (is_cadre <= 1)) (PreH14 : (0 <= is_western)) (PreH15 : (is_western <= 1)) (PreH16 : (0 <= paper_count)) (PreH17 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> ((0 + 4000 ) + 2000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ ((((0 + 4000 ) + 2000 ) + 1000 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((0 + 4000 ) + 2000 ) + 1000 )) ”
.

Definition scholarship_amount_safety_wit_67 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_western = 1)) (PreH2 : (final_score > 85)) (PreH3 : (final_score > 90)) (PreH4 : (class_score > 80)) (PreH5 : (final_score > 85)) (PreH6 : (paper_count <= 0)) (PreH7 : (final_score > 80)) (PreH8 : (0 <= final_score)) (PreH9 : (final_score <= 100)) (PreH10 : (0 <= class_score)) (PreH11 : (class_score <= 100)) (PreH12 : (0 <= is_cadre)) (PreH13 : (is_cadre <= 1)) (PreH14 : (0 <= is_western)) (PreH15 : (is_western <= 1)) (PreH16 : (0 <= paper_count)) (PreH17 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> ((0 + 4000 ) + 2000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (1000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000) ”
.

Definition scholarship_amount_safety_wit_68 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_western = 1)) (PreH2 : (final_score > 85)) (PreH3 : (final_score > 90)) (PreH4 : (class_score <= 80)) (PreH5 : (final_score > 85)) (PreH6 : (paper_count > 0)) (PreH7 : (final_score > 80)) (PreH8 : (0 <= final_score)) (PreH9 : (final_score <= 100)) (PreH10 : (0 <= class_score)) (PreH11 : (class_score <= 100)) (PreH12 : (0 <= is_cadre)) (PreH13 : (is_cadre <= 1)) (PreH14 : (0 <= is_western)) (PreH15 : (is_western <= 1)) (PreH16 : (0 <= paper_count)) (PreH17 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> ((0 + 8000 ) + 2000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ ((((0 + 8000 ) + 2000 ) + 1000 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((0 + 8000 ) + 2000 ) + 1000 )) ”
.

Definition scholarship_amount_safety_wit_69 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_western = 1)) (PreH2 : (final_score > 85)) (PreH3 : (final_score > 90)) (PreH4 : (class_score <= 80)) (PreH5 : (final_score > 85)) (PreH6 : (paper_count > 0)) (PreH7 : (final_score > 80)) (PreH8 : (0 <= final_score)) (PreH9 : (final_score <= 100)) (PreH10 : (0 <= class_score)) (PreH11 : (class_score <= 100)) (PreH12 : (0 <= is_cadre)) (PreH13 : (is_cadre <= 1)) (PreH14 : (0 <= is_western)) (PreH15 : (is_western <= 1)) (PreH16 : (0 <= paper_count)) (PreH17 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> ((0 + 8000 ) + 2000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (1000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000) ”
.

Definition scholarship_amount_safety_wit_70 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_western = 1)) (PreH2 : (final_score > 85)) (PreH3 : (final_score > 90)) (PreH4 : (class_score <= 80)) (PreH5 : (final_score > 85)) (PreH6 : (paper_count <= 0)) (PreH7 : (final_score > 80)) (PreH8 : (0 <= final_score)) (PreH9 : (final_score <= 100)) (PreH10 : (0 <= class_score)) (PreH11 : (class_score <= 100)) (PreH12 : (0 <= is_cadre)) (PreH13 : (is_cadre <= 1)) (PreH14 : (0 <= is_western)) (PreH15 : (is_western <= 1)) (PreH16 : (0 <= paper_count)) (PreH17 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> (0 + 2000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (((0 + 2000 ) + 1000 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((0 + 2000 ) + 1000 )) ”
.

Definition scholarship_amount_safety_wit_71 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_western = 1)) (PreH2 : (final_score > 85)) (PreH3 : (final_score > 90)) (PreH4 : (class_score <= 80)) (PreH5 : (final_score > 85)) (PreH6 : (paper_count <= 0)) (PreH7 : (final_score > 80)) (PreH8 : (0 <= final_score)) (PreH9 : (final_score <= 100)) (PreH10 : (0 <= class_score)) (PreH11 : (class_score <= 100)) (PreH12 : (0 <= is_cadre)) (PreH13 : (is_cadre <= 1)) (PreH14 : (0 <= is_western)) (PreH15 : (is_western <= 1)) (PreH16 : (0 <= paper_count)) (PreH17 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> (0 + 2000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (1000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000) ”
.

Definition scholarship_amount_safety_wit_72 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_western = 1)) (PreH2 : (final_score > 85)) (PreH3 : (final_score <= 90)) (PreH4 : (class_score > 80)) (PreH5 : (final_score > 85)) (PreH6 : (paper_count > 0)) (PreH7 : (final_score > 80)) (PreH8 : (0 <= final_score)) (PreH9 : (final_score <= 100)) (PreH10 : (0 <= class_score)) (PreH11 : (class_score <= 100)) (PreH12 : (0 <= is_cadre)) (PreH13 : (is_cadre <= 1)) (PreH14 : (0 <= is_western)) (PreH15 : (is_western <= 1)) (PreH16 : (0 <= paper_count)) (PreH17 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> ((0 + 8000 ) + 4000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ ((((0 + 8000 ) + 4000 ) + 1000 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((0 + 8000 ) + 4000 ) + 1000 )) ”
.

Definition scholarship_amount_safety_wit_73 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_western = 1)) (PreH2 : (final_score > 85)) (PreH3 : (final_score <= 90)) (PreH4 : (class_score > 80)) (PreH5 : (final_score > 85)) (PreH6 : (paper_count > 0)) (PreH7 : (final_score > 80)) (PreH8 : (0 <= final_score)) (PreH9 : (final_score <= 100)) (PreH10 : (0 <= class_score)) (PreH11 : (class_score <= 100)) (PreH12 : (0 <= is_cadre)) (PreH13 : (is_cadre <= 1)) (PreH14 : (0 <= is_western)) (PreH15 : (is_western <= 1)) (PreH16 : (0 <= paper_count)) (PreH17 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> ((0 + 8000 ) + 4000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (1000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000) ”
.

Definition scholarship_amount_safety_wit_74 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_western = 1)) (PreH2 : (final_score > 85)) (PreH3 : (final_score <= 90)) (PreH4 : (class_score > 80)) (PreH5 : (final_score > 85)) (PreH6 : (paper_count <= 0)) (PreH7 : (final_score > 80)) (PreH8 : (0 <= final_score)) (PreH9 : (final_score <= 100)) (PreH10 : (0 <= class_score)) (PreH11 : (class_score <= 100)) (PreH12 : (0 <= is_cadre)) (PreH13 : (is_cadre <= 1)) (PreH14 : (0 <= is_western)) (PreH15 : (is_western <= 1)) (PreH16 : (0 <= paper_count)) (PreH17 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> (0 + 4000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (((0 + 4000 ) + 1000 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((0 + 4000 ) + 1000 )) ”
.

Definition scholarship_amount_safety_wit_75 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_western = 1)) (PreH2 : (final_score > 85)) (PreH3 : (final_score <= 90)) (PreH4 : (class_score > 80)) (PreH5 : (final_score > 85)) (PreH6 : (paper_count <= 0)) (PreH7 : (final_score > 80)) (PreH8 : (0 <= final_score)) (PreH9 : (final_score <= 100)) (PreH10 : (0 <= class_score)) (PreH11 : (class_score <= 100)) (PreH12 : (0 <= is_cadre)) (PreH13 : (is_cadre <= 1)) (PreH14 : (0 <= is_western)) (PreH15 : (is_western <= 1)) (PreH16 : (0 <= paper_count)) (PreH17 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> (0 + 4000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (1000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000) ”
.

Definition scholarship_amount_safety_wit_76 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_western = 1)) (PreH2 : (final_score > 85)) (PreH3 : (final_score <= 90)) (PreH4 : (class_score <= 80)) (PreH5 : (final_score > 85)) (PreH6 : (paper_count > 0)) (PreH7 : (final_score > 80)) (PreH8 : (0 <= final_score)) (PreH9 : (final_score <= 100)) (PreH10 : (0 <= class_score)) (PreH11 : (class_score <= 100)) (PreH12 : (0 <= is_cadre)) (PreH13 : (is_cadre <= 1)) (PreH14 : (0 <= is_western)) (PreH15 : (is_western <= 1)) (PreH16 : (0 <= paper_count)) (PreH17 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> (0 + 8000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (((0 + 8000 ) + 1000 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((0 + 8000 ) + 1000 )) ”
.

Definition scholarship_amount_safety_wit_77 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_western = 1)) (PreH2 : (final_score > 85)) (PreH3 : (final_score <= 90)) (PreH4 : (class_score <= 80)) (PreH5 : (final_score > 85)) (PreH6 : (paper_count > 0)) (PreH7 : (final_score > 80)) (PreH8 : (0 <= final_score)) (PreH9 : (final_score <= 100)) (PreH10 : (0 <= class_score)) (PreH11 : (class_score <= 100)) (PreH12 : (0 <= is_cadre)) (PreH13 : (is_cadre <= 1)) (PreH14 : (0 <= is_western)) (PreH15 : (is_western <= 1)) (PreH16 : (0 <= paper_count)) (PreH17 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> (0 + 8000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (1000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000) ”
.

Definition scholarship_amount_safety_wit_78 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_western = 1)) (PreH2 : (final_score > 85)) (PreH3 : (final_score <= 90)) (PreH4 : (class_score <= 80)) (PreH5 : (final_score > 85)) (PreH6 : (paper_count <= 0)) (PreH7 : (final_score > 80)) (PreH8 : (0 <= final_score)) (PreH9 : (final_score <= 100)) (PreH10 : (0 <= class_score)) (PreH11 : (class_score <= 100)) (PreH12 : (0 <= is_cadre)) (PreH13 : (is_cadre <= 1)) (PreH14 : (0 <= is_western)) (PreH15 : (is_western <= 1)) (PreH16 : (0 <= paper_count)) (PreH17 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> 0)
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ ((0 + 1000 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (0 + 1000 )) ”
.

Definition scholarship_amount_safety_wit_79 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_western = 1)) (PreH2 : (final_score > 85)) (PreH3 : (final_score <= 90)) (PreH4 : (class_score <= 80)) (PreH5 : (final_score > 85)) (PreH6 : (paper_count <= 0)) (PreH7 : (final_score > 80)) (PreH8 : (0 <= final_score)) (PreH9 : (final_score <= 100)) (PreH10 : (0 <= class_score)) (PreH11 : (class_score <= 100)) (PreH12 : (0 <= is_cadre)) (PreH13 : (is_cadre <= 1)) (PreH14 : (0 <= is_western)) (PreH15 : (is_western <= 1)) (PreH16 : (0 <= paper_count)) (PreH17 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> 0)
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (1000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000) ”
.

Definition scholarship_amount_safety_wit_80 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_western = 1)) (PreH2 : (final_score > 85)) (PreH3 : (final_score > 90)) (PreH4 : (class_score > 80)) (PreH5 : (final_score > 85)) (PreH6 : (paper_count > 0)) (PreH7 : (final_score > 80)) (PreH8 : (0 <= final_score)) (PreH9 : (final_score <= 100)) (PreH10 : (0 <= class_score)) (PreH11 : (class_score <= 100)) (PreH12 : (0 <= is_cadre)) (PreH13 : (is_cadre <= 1)) (PreH14 : (0 <= is_western)) (PreH15 : (is_western <= 1)) (PreH16 : (0 <= paper_count)) (PreH17 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> ((((0 + 8000 ) + 4000 ) + 2000 ) + 1000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (80 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 80) ”
.

Definition scholarship_amount_safety_wit_81 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_western = 1)) (PreH2 : (final_score > 85)) (PreH3 : (final_score > 90)) (PreH4 : (class_score > 80)) (PreH5 : (final_score > 85)) (PreH6 : (paper_count <= 0)) (PreH7 : (final_score > 80)) (PreH8 : (0 <= final_score)) (PreH9 : (final_score <= 100)) (PreH10 : (0 <= class_score)) (PreH11 : (class_score <= 100)) (PreH12 : (0 <= is_cadre)) (PreH13 : (is_cadre <= 1)) (PreH14 : (0 <= is_western)) (PreH15 : (is_western <= 1)) (PreH16 : (0 <= paper_count)) (PreH17 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> (((0 + 4000 ) + 2000 ) + 1000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (80 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 80) ”
.

Definition scholarship_amount_safety_wit_82 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_western = 1)) (PreH2 : (final_score > 85)) (PreH3 : (final_score > 90)) (PreH4 : (class_score <= 80)) (PreH5 : (final_score > 85)) (PreH6 : (paper_count > 0)) (PreH7 : (final_score > 80)) (PreH8 : (0 <= final_score)) (PreH9 : (final_score <= 100)) (PreH10 : (0 <= class_score)) (PreH11 : (class_score <= 100)) (PreH12 : (0 <= is_cadre)) (PreH13 : (is_cadre <= 1)) (PreH14 : (0 <= is_western)) (PreH15 : (is_western <= 1)) (PreH16 : (0 <= paper_count)) (PreH17 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> (((0 + 8000 ) + 2000 ) + 1000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (80 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 80) ”
.

Definition scholarship_amount_safety_wit_83 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_western = 1)) (PreH2 : (final_score > 85)) (PreH3 : (final_score > 90)) (PreH4 : (class_score <= 80)) (PreH5 : (final_score > 85)) (PreH6 : (paper_count <= 0)) (PreH7 : (final_score > 80)) (PreH8 : (0 <= final_score)) (PreH9 : (final_score <= 100)) (PreH10 : (0 <= class_score)) (PreH11 : (class_score <= 100)) (PreH12 : (0 <= is_cadre)) (PreH13 : (is_cadre <= 1)) (PreH14 : (0 <= is_western)) (PreH15 : (is_western <= 1)) (PreH16 : (0 <= paper_count)) (PreH17 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> ((0 + 2000 ) + 1000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (80 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 80) ”
.

Definition scholarship_amount_safety_wit_84 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_western = 1)) (PreH2 : (final_score > 85)) (PreH3 : (final_score <= 90)) (PreH4 : (class_score > 80)) (PreH5 : (final_score > 85)) (PreH6 : (paper_count > 0)) (PreH7 : (final_score > 80)) (PreH8 : (0 <= final_score)) (PreH9 : (final_score <= 100)) (PreH10 : (0 <= class_score)) (PreH11 : (class_score <= 100)) (PreH12 : (0 <= is_cadre)) (PreH13 : (is_cadre <= 1)) (PreH14 : (0 <= is_western)) (PreH15 : (is_western <= 1)) (PreH16 : (0 <= paper_count)) (PreH17 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> (((0 + 8000 ) + 4000 ) + 1000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (80 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 80) ”
.

Definition scholarship_amount_safety_wit_85 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_western = 1)) (PreH2 : (final_score > 85)) (PreH3 : (final_score <= 90)) (PreH4 : (class_score > 80)) (PreH5 : (final_score > 85)) (PreH6 : (paper_count <= 0)) (PreH7 : (final_score > 80)) (PreH8 : (0 <= final_score)) (PreH9 : (final_score <= 100)) (PreH10 : (0 <= class_score)) (PreH11 : (class_score <= 100)) (PreH12 : (0 <= is_cadre)) (PreH13 : (is_cadre <= 1)) (PreH14 : (0 <= is_western)) (PreH15 : (is_western <= 1)) (PreH16 : (0 <= paper_count)) (PreH17 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> ((0 + 4000 ) + 1000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (80 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 80) ”
.

Definition scholarship_amount_safety_wit_86 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_western = 1)) (PreH2 : (final_score > 85)) (PreH3 : (final_score <= 90)) (PreH4 : (class_score <= 80)) (PreH5 : (final_score > 85)) (PreH6 : (paper_count > 0)) (PreH7 : (final_score > 80)) (PreH8 : (0 <= final_score)) (PreH9 : (final_score <= 100)) (PreH10 : (0 <= class_score)) (PreH11 : (class_score <= 100)) (PreH12 : (0 <= is_cadre)) (PreH13 : (is_cadre <= 1)) (PreH14 : (0 <= is_western)) (PreH15 : (is_western <= 1)) (PreH16 : (0 <= paper_count)) (PreH17 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> ((0 + 8000 ) + 1000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (80 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 80) ”
.

Definition scholarship_amount_safety_wit_87 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_western = 1)) (PreH2 : (final_score > 85)) (PreH3 : (final_score <= 90)) (PreH4 : (class_score <= 80)) (PreH5 : (final_score > 85)) (PreH6 : (paper_count <= 0)) (PreH7 : (final_score > 80)) (PreH8 : (0 <= final_score)) (PreH9 : (final_score <= 100)) (PreH10 : (0 <= class_score)) (PreH11 : (class_score <= 100)) (PreH12 : (0 <= is_cadre)) (PreH13 : (is_cadre <= 1)) (PreH14 : (0 <= is_western)) (PreH15 : (is_western <= 1)) (PreH16 : (0 <= paper_count)) (PreH17 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> (0 + 1000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (80 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 80) ”
.

Definition scholarship_amount_safety_wit_88 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (final_score <= 85)) (PreH2 : (final_score <= 90)) (PreH3 : (final_score <= 85)) (PreH4 : (paper_count > 0)) (PreH5 : (final_score > 80)) (PreH6 : (0 <= final_score)) (PreH7 : (final_score <= 100)) (PreH8 : (0 <= class_score)) (PreH9 : (class_score <= 100)) (PreH10 : (0 <= is_cadre)) (PreH11 : (is_cadre <= 1)) (PreH12 : (0 <= is_western)) (PreH13 : (is_western <= 1)) (PreH14 : (0 <= paper_count)) (PreH15 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> (0 + 8000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (80 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 80) ”
.

Definition scholarship_amount_safety_wit_89 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (final_score <= 85)) (PreH2 : (final_score <= 90)) (PreH3 : (final_score <= 85)) (PreH4 : (final_score <= 80)) (PreH5 : (0 <= final_score)) (PreH6 : (final_score <= 100)) (PreH7 : (0 <= class_score)) (PreH8 : (class_score <= 100)) (PreH9 : (0 <= is_cadre)) (PreH10 : (is_cadre <= 1)) (PreH11 : (0 <= is_western)) (PreH12 : (is_western <= 1)) (PreH13 : (0 <= paper_count)) (PreH14 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> 0)
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (80 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 80) ”
.

Definition scholarship_amount_safety_wit_90 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (final_score <= 85)) (PreH2 : (final_score <= 90)) (PreH3 : (final_score <= 85)) (PreH4 : (paper_count <= 0)) (PreH5 : (final_score > 80)) (PreH6 : (0 <= final_score)) (PreH7 : (final_score <= 100)) (PreH8 : (0 <= class_score)) (PreH9 : (class_score <= 100)) (PreH10 : (0 <= is_cadre)) (PreH11 : (is_cadre <= 1)) (PreH12 : (0 <= is_western)) (PreH13 : (is_western <= 1)) (PreH14 : (0 <= paper_count)) (PreH15 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> 0)
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (80 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 80) ”
.

Definition scholarship_amount_safety_wit_91 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_western <> 1)) (PreH2 : (final_score > 85)) (PreH3 : (final_score > 90)) (PreH4 : (class_score > 80)) (PreH5 : (final_score > 85)) (PreH6 : (paper_count > 0)) (PreH7 : (final_score > 80)) (PreH8 : (0 <= final_score)) (PreH9 : (final_score <= 100)) (PreH10 : (0 <= class_score)) (PreH11 : (class_score <= 100)) (PreH12 : (0 <= is_cadre)) (PreH13 : (is_cadre <= 1)) (PreH14 : (0 <= is_western)) (PreH15 : (is_western <= 1)) (PreH16 : (0 <= paper_count)) (PreH17 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> (((0 + 8000 ) + 4000 ) + 2000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (80 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 80) ”
.

Definition scholarship_amount_safety_wit_92 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_western <> 1)) (PreH2 : (final_score > 85)) (PreH3 : (final_score > 90)) (PreH4 : (class_score > 80)) (PreH5 : (final_score > 85)) (PreH6 : (paper_count <= 0)) (PreH7 : (final_score > 80)) (PreH8 : (0 <= final_score)) (PreH9 : (final_score <= 100)) (PreH10 : (0 <= class_score)) (PreH11 : (class_score <= 100)) (PreH12 : (0 <= is_cadre)) (PreH13 : (is_cadre <= 1)) (PreH14 : (0 <= is_western)) (PreH15 : (is_western <= 1)) (PreH16 : (0 <= paper_count)) (PreH17 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> ((0 + 4000 ) + 2000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (80 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 80) ”
.

Definition scholarship_amount_safety_wit_93 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_western <> 1)) (PreH2 : (final_score > 85)) (PreH3 : (final_score > 90)) (PreH4 : (class_score <= 80)) (PreH5 : (final_score > 85)) (PreH6 : (paper_count > 0)) (PreH7 : (final_score > 80)) (PreH8 : (0 <= final_score)) (PreH9 : (final_score <= 100)) (PreH10 : (0 <= class_score)) (PreH11 : (class_score <= 100)) (PreH12 : (0 <= is_cadre)) (PreH13 : (is_cadre <= 1)) (PreH14 : (0 <= is_western)) (PreH15 : (is_western <= 1)) (PreH16 : (0 <= paper_count)) (PreH17 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> ((0 + 8000 ) + 2000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (80 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 80) ”
.

Definition scholarship_amount_safety_wit_94 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_western <> 1)) (PreH2 : (final_score > 85)) (PreH3 : (final_score > 90)) (PreH4 : (class_score <= 80)) (PreH5 : (final_score > 85)) (PreH6 : (paper_count <= 0)) (PreH7 : (final_score > 80)) (PreH8 : (0 <= final_score)) (PreH9 : (final_score <= 100)) (PreH10 : (0 <= class_score)) (PreH11 : (class_score <= 100)) (PreH12 : (0 <= is_cadre)) (PreH13 : (is_cadre <= 1)) (PreH14 : (0 <= is_western)) (PreH15 : (is_western <= 1)) (PreH16 : (0 <= paper_count)) (PreH17 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> (0 + 2000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (80 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 80) ”
.

Definition scholarship_amount_safety_wit_95 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_western <> 1)) (PreH2 : (final_score > 85)) (PreH3 : (final_score <= 90)) (PreH4 : (class_score > 80)) (PreH5 : (final_score > 85)) (PreH6 : (paper_count > 0)) (PreH7 : (final_score > 80)) (PreH8 : (0 <= final_score)) (PreH9 : (final_score <= 100)) (PreH10 : (0 <= class_score)) (PreH11 : (class_score <= 100)) (PreH12 : (0 <= is_cadre)) (PreH13 : (is_cadre <= 1)) (PreH14 : (0 <= is_western)) (PreH15 : (is_western <= 1)) (PreH16 : (0 <= paper_count)) (PreH17 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> ((0 + 8000 ) + 4000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (80 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 80) ”
.

Definition scholarship_amount_safety_wit_96 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_western <> 1)) (PreH2 : (final_score > 85)) (PreH3 : (final_score <= 90)) (PreH4 : (class_score > 80)) (PreH5 : (final_score > 85)) (PreH6 : (paper_count <= 0)) (PreH7 : (final_score > 80)) (PreH8 : (0 <= final_score)) (PreH9 : (final_score <= 100)) (PreH10 : (0 <= class_score)) (PreH11 : (class_score <= 100)) (PreH12 : (0 <= is_cadre)) (PreH13 : (is_cadre <= 1)) (PreH14 : (0 <= is_western)) (PreH15 : (is_western <= 1)) (PreH16 : (0 <= paper_count)) (PreH17 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> (0 + 4000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (80 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 80) ”
.

Definition scholarship_amount_safety_wit_97 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_western <> 1)) (PreH2 : (final_score > 85)) (PreH3 : (final_score <= 90)) (PreH4 : (class_score <= 80)) (PreH5 : (final_score > 85)) (PreH6 : (paper_count > 0)) (PreH7 : (final_score > 80)) (PreH8 : (0 <= final_score)) (PreH9 : (final_score <= 100)) (PreH10 : (0 <= class_score)) (PreH11 : (class_score <= 100)) (PreH12 : (0 <= is_cadre)) (PreH13 : (is_cadre <= 1)) (PreH14 : (0 <= is_western)) (PreH15 : (is_western <= 1)) (PreH16 : (0 <= paper_count)) (PreH17 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> (0 + 8000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (80 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 80) ”
.

Definition scholarship_amount_safety_wit_98 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_western <> 1)) (PreH2 : (final_score > 85)) (PreH3 : (final_score <= 90)) (PreH4 : (class_score <= 80)) (PreH5 : (final_score > 85)) (PreH6 : (paper_count <= 0)) (PreH7 : (final_score > 80)) (PreH8 : (0 <= final_score)) (PreH9 : (final_score <= 100)) (PreH10 : (0 <= class_score)) (PreH11 : (class_score <= 100)) (PreH12 : (0 <= is_cadre)) (PreH13 : (is_cadre <= 1)) (PreH14 : (0 <= is_western)) (PreH15 : (is_western <= 1)) (PreH16 : (0 <= paper_count)) (PreH17 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> 0)
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (80 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 80) ”
.

Definition scholarship_amount_safety_wit_99 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score <= 80)) (PreH2 : (is_western = 1)) (PreH3 : (final_score > 85)) (PreH4 : (final_score > 90)) (PreH5 : (class_score > 80)) (PreH6 : (final_score > 85)) (PreH7 : (paper_count > 0)) (PreH8 : (final_score > 80)) (PreH9 : (0 <= final_score)) (PreH10 : (final_score <= 100)) (PreH11 : (0 <= class_score)) (PreH12 : (class_score <= 100)) (PreH13 : (0 <= is_cadre)) (PreH14 : (is_cadre <= 1)) (PreH15 : (0 <= is_western)) (PreH16 : (is_western <= 1)) (PreH17 : (0 <= paper_count)) (PreH18 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> ((((0 + 8000 ) + 4000 ) + 2000 ) + 1000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ False ”
.

Definition scholarship_amount_safety_wit_100 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score <= 80)) (PreH2 : (is_western = 1)) (PreH3 : (final_score > 85)) (PreH4 : (final_score > 90)) (PreH5 : (class_score > 80)) (PreH6 : (final_score > 85)) (PreH7 : (paper_count <= 0)) (PreH8 : (final_score > 80)) (PreH9 : (0 <= final_score)) (PreH10 : (final_score <= 100)) (PreH11 : (0 <= class_score)) (PreH12 : (class_score <= 100)) (PreH13 : (0 <= is_cadre)) (PreH14 : (is_cadre <= 1)) (PreH15 : (0 <= is_western)) (PreH16 : (is_western <= 1)) (PreH17 : (0 <= paper_count)) (PreH18 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> (((0 + 4000 ) + 2000 ) + 1000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ False ”
.

Definition scholarship_amount_safety_wit_101 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score > 80)) (PreH2 : (is_western = 1)) (PreH3 : (final_score > 85)) (PreH4 : (final_score > 90)) (PreH5 : (class_score <= 80)) (PreH6 : (final_score > 85)) (PreH7 : (paper_count > 0)) (PreH8 : (final_score > 80)) (PreH9 : (0 <= final_score)) (PreH10 : (final_score <= 100)) (PreH11 : (0 <= class_score)) (PreH12 : (class_score <= 100)) (PreH13 : (0 <= is_cadre)) (PreH14 : (is_cadre <= 1)) (PreH15 : (0 <= is_western)) (PreH16 : (is_western <= 1)) (PreH17 : (0 <= paper_count)) (PreH18 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> (((0 + 8000 ) + 2000 ) + 1000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ False ”
.

Definition scholarship_amount_safety_wit_102 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score > 80)) (PreH2 : (is_western = 1)) (PreH3 : (final_score > 85)) (PreH4 : (final_score > 90)) (PreH5 : (class_score <= 80)) (PreH6 : (final_score > 85)) (PreH7 : (paper_count <= 0)) (PreH8 : (final_score > 80)) (PreH9 : (0 <= final_score)) (PreH10 : (final_score <= 100)) (PreH11 : (0 <= class_score)) (PreH12 : (class_score <= 100)) (PreH13 : (0 <= is_cadre)) (PreH14 : (is_cadre <= 1)) (PreH15 : (0 <= is_western)) (PreH16 : (is_western <= 1)) (PreH17 : (0 <= paper_count)) (PreH18 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> ((0 + 2000 ) + 1000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ False ”
.

Definition scholarship_amount_safety_wit_103 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score <= 80)) (PreH2 : (is_western = 1)) (PreH3 : (final_score > 85)) (PreH4 : (final_score <= 90)) (PreH5 : (class_score > 80)) (PreH6 : (final_score > 85)) (PreH7 : (paper_count > 0)) (PreH8 : (final_score > 80)) (PreH9 : (0 <= final_score)) (PreH10 : (final_score <= 100)) (PreH11 : (0 <= class_score)) (PreH12 : (class_score <= 100)) (PreH13 : (0 <= is_cadre)) (PreH14 : (is_cadre <= 1)) (PreH15 : (0 <= is_western)) (PreH16 : (is_western <= 1)) (PreH17 : (0 <= paper_count)) (PreH18 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> (((0 + 8000 ) + 4000 ) + 1000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ False ”
.

Definition scholarship_amount_safety_wit_104 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score <= 80)) (PreH2 : (is_western = 1)) (PreH3 : (final_score > 85)) (PreH4 : (final_score <= 90)) (PreH5 : (class_score > 80)) (PreH6 : (final_score > 85)) (PreH7 : (paper_count <= 0)) (PreH8 : (final_score > 80)) (PreH9 : (0 <= final_score)) (PreH10 : (final_score <= 100)) (PreH11 : (0 <= class_score)) (PreH12 : (class_score <= 100)) (PreH13 : (0 <= is_cadre)) (PreH14 : (is_cadre <= 1)) (PreH15 : (0 <= is_western)) (PreH16 : (is_western <= 1)) (PreH17 : (0 <= paper_count)) (PreH18 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> ((0 + 4000 ) + 1000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ False ”
.

Definition scholarship_amount_safety_wit_105 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score > 80)) (PreH2 : (is_western = 1)) (PreH3 : (final_score > 85)) (PreH4 : (final_score <= 90)) (PreH5 : (class_score <= 80)) (PreH6 : (final_score > 85)) (PreH7 : (paper_count > 0)) (PreH8 : (final_score > 80)) (PreH9 : (0 <= final_score)) (PreH10 : (final_score <= 100)) (PreH11 : (0 <= class_score)) (PreH12 : (class_score <= 100)) (PreH13 : (0 <= is_cadre)) (PreH14 : (is_cadre <= 1)) (PreH15 : (0 <= is_western)) (PreH16 : (is_western <= 1)) (PreH17 : (0 <= paper_count)) (PreH18 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> ((0 + 8000 ) + 1000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ False ”
.

Definition scholarship_amount_safety_wit_106 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score > 80)) (PreH2 : (is_western = 1)) (PreH3 : (final_score > 85)) (PreH4 : (final_score <= 90)) (PreH5 : (class_score <= 80)) (PreH6 : (final_score > 85)) (PreH7 : (paper_count <= 0)) (PreH8 : (final_score > 80)) (PreH9 : (0 <= final_score)) (PreH10 : (final_score <= 100)) (PreH11 : (0 <= class_score)) (PreH12 : (class_score <= 100)) (PreH13 : (0 <= is_cadre)) (PreH14 : (is_cadre <= 1)) (PreH15 : (0 <= is_western)) (PreH16 : (is_western <= 1)) (PreH17 : (0 <= paper_count)) (PreH18 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> (0 + 1000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ False ”
.

Definition scholarship_amount_safety_wit_107 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score <= 80)) (PreH2 : (is_western <> 1)) (PreH3 : (final_score > 85)) (PreH4 : (final_score > 90)) (PreH5 : (class_score > 80)) (PreH6 : (final_score > 85)) (PreH7 : (paper_count > 0)) (PreH8 : (final_score > 80)) (PreH9 : (0 <= final_score)) (PreH10 : (final_score <= 100)) (PreH11 : (0 <= class_score)) (PreH12 : (class_score <= 100)) (PreH13 : (0 <= is_cadre)) (PreH14 : (is_cadre <= 1)) (PreH15 : (0 <= is_western)) (PreH16 : (is_western <= 1)) (PreH17 : (0 <= paper_count)) (PreH18 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> (((0 + 8000 ) + 4000 ) + 2000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ False ”
.

Definition scholarship_amount_safety_wit_108 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score <= 80)) (PreH2 : (is_western <> 1)) (PreH3 : (final_score > 85)) (PreH4 : (final_score > 90)) (PreH5 : (class_score > 80)) (PreH6 : (final_score > 85)) (PreH7 : (paper_count <= 0)) (PreH8 : (final_score > 80)) (PreH9 : (0 <= final_score)) (PreH10 : (final_score <= 100)) (PreH11 : (0 <= class_score)) (PreH12 : (class_score <= 100)) (PreH13 : (0 <= is_cadre)) (PreH14 : (is_cadre <= 1)) (PreH15 : (0 <= is_western)) (PreH16 : (is_western <= 1)) (PreH17 : (0 <= paper_count)) (PreH18 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> ((0 + 4000 ) + 2000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ False ”
.

Definition scholarship_amount_safety_wit_109 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score > 80)) (PreH2 : (is_western <> 1)) (PreH3 : (final_score > 85)) (PreH4 : (final_score > 90)) (PreH5 : (class_score <= 80)) (PreH6 : (final_score > 85)) (PreH7 : (paper_count > 0)) (PreH8 : (final_score > 80)) (PreH9 : (0 <= final_score)) (PreH10 : (final_score <= 100)) (PreH11 : (0 <= class_score)) (PreH12 : (class_score <= 100)) (PreH13 : (0 <= is_cadre)) (PreH14 : (is_cadre <= 1)) (PreH15 : (0 <= is_western)) (PreH16 : (is_western <= 1)) (PreH17 : (0 <= paper_count)) (PreH18 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> ((0 + 8000 ) + 2000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ False ”
.

Definition scholarship_amount_safety_wit_110 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score > 80)) (PreH2 : (is_western <> 1)) (PreH3 : (final_score > 85)) (PreH4 : (final_score > 90)) (PreH5 : (class_score <= 80)) (PreH6 : (final_score > 85)) (PreH7 : (paper_count <= 0)) (PreH8 : (final_score > 80)) (PreH9 : (0 <= final_score)) (PreH10 : (final_score <= 100)) (PreH11 : (0 <= class_score)) (PreH12 : (class_score <= 100)) (PreH13 : (0 <= is_cadre)) (PreH14 : (is_cadre <= 1)) (PreH15 : (0 <= is_western)) (PreH16 : (is_western <= 1)) (PreH17 : (0 <= paper_count)) (PreH18 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> (0 + 2000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ False ”
.

Definition scholarship_amount_safety_wit_111 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score <= 80)) (PreH2 : (is_western <> 1)) (PreH3 : (final_score > 85)) (PreH4 : (final_score <= 90)) (PreH5 : (class_score > 80)) (PreH6 : (final_score > 85)) (PreH7 : (paper_count > 0)) (PreH8 : (final_score > 80)) (PreH9 : (0 <= final_score)) (PreH10 : (final_score <= 100)) (PreH11 : (0 <= class_score)) (PreH12 : (class_score <= 100)) (PreH13 : (0 <= is_cadre)) (PreH14 : (is_cadre <= 1)) (PreH15 : (0 <= is_western)) (PreH16 : (is_western <= 1)) (PreH17 : (0 <= paper_count)) (PreH18 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> ((0 + 8000 ) + 4000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ False ”
.

Definition scholarship_amount_safety_wit_112 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score <= 80)) (PreH2 : (is_western <> 1)) (PreH3 : (final_score > 85)) (PreH4 : (final_score <= 90)) (PreH5 : (class_score > 80)) (PreH6 : (final_score > 85)) (PreH7 : (paper_count <= 0)) (PreH8 : (final_score > 80)) (PreH9 : (0 <= final_score)) (PreH10 : (final_score <= 100)) (PreH11 : (0 <= class_score)) (PreH12 : (class_score <= 100)) (PreH13 : (0 <= is_cadre)) (PreH14 : (is_cadre <= 1)) (PreH15 : (0 <= is_western)) (PreH16 : (is_western <= 1)) (PreH17 : (0 <= paper_count)) (PreH18 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> (0 + 4000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ False ”
.

Definition scholarship_amount_safety_wit_113 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score > 80)) (PreH2 : (is_western <> 1)) (PreH3 : (final_score > 85)) (PreH4 : (final_score <= 90)) (PreH5 : (class_score <= 80)) (PreH6 : (final_score > 85)) (PreH7 : (paper_count > 0)) (PreH8 : (final_score > 80)) (PreH9 : (0 <= final_score)) (PreH10 : (final_score <= 100)) (PreH11 : (0 <= class_score)) (PreH12 : (class_score <= 100)) (PreH13 : (0 <= is_cadre)) (PreH14 : (is_cadre <= 1)) (PreH15 : (0 <= is_western)) (PreH16 : (is_western <= 1)) (PreH17 : (0 <= paper_count)) (PreH18 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> (0 + 8000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ False ”
.

Definition scholarship_amount_safety_wit_114 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score > 80)) (PreH2 : (is_western <> 1)) (PreH3 : (final_score > 85)) (PreH4 : (final_score <= 90)) (PreH5 : (class_score <= 80)) (PreH6 : (final_score > 85)) (PreH7 : (paper_count <= 0)) (PreH8 : (final_score > 80)) (PreH9 : (0 <= final_score)) (PreH10 : (final_score <= 100)) (PreH11 : (0 <= class_score)) (PreH12 : (class_score <= 100)) (PreH13 : (0 <= is_cadre)) (PreH14 : (is_cadre <= 1)) (PreH15 : (0 <= is_western)) (PreH16 : (is_western <= 1)) (PreH17 : (0 <= paper_count)) (PreH18 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> 0)
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ False ”
.

Definition scholarship_amount_safety_wit_115 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score > 80)) (PreH2 : (is_western <> 1)) (PreH3 : (final_score > 85)) (PreH4 : (final_score <= 90)) (PreH5 : (class_score > 80)) (PreH6 : (final_score > 85)) (PreH7 : (paper_count <= 0)) (PreH8 : (final_score > 80)) (PreH9 : (0 <= final_score)) (PreH10 : (final_score <= 100)) (PreH11 : (0 <= class_score)) (PreH12 : (class_score <= 100)) (PreH13 : (0 <= is_cadre)) (PreH14 : (is_cadre <= 1)) (PreH15 : (0 <= is_western)) (PreH16 : (is_western <= 1)) (PreH17 : (0 <= paper_count)) (PreH18 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> (0 + 4000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition scholarship_amount_safety_wit_116 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score > 80)) (PreH2 : (is_western <> 1)) (PreH3 : (final_score > 85)) (PreH4 : (final_score <= 90)) (PreH5 : (class_score > 80)) (PreH6 : (final_score > 85)) (PreH7 : (paper_count > 0)) (PreH8 : (final_score > 80)) (PreH9 : (0 <= final_score)) (PreH10 : (final_score <= 100)) (PreH11 : (0 <= class_score)) (PreH12 : (class_score <= 100)) (PreH13 : (0 <= is_cadre)) (PreH14 : (is_cadre <= 1)) (PreH15 : (0 <= is_western)) (PreH16 : (is_western <= 1)) (PreH17 : (0 <= paper_count)) (PreH18 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> ((0 + 8000 ) + 4000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition scholarship_amount_safety_wit_117 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score > 80)) (PreH2 : (is_western <> 1)) (PreH3 : (final_score > 85)) (PreH4 : (final_score > 90)) (PreH5 : (class_score > 80)) (PreH6 : (final_score > 85)) (PreH7 : (paper_count <= 0)) (PreH8 : (final_score > 80)) (PreH9 : (0 <= final_score)) (PreH10 : (final_score <= 100)) (PreH11 : (0 <= class_score)) (PreH12 : (class_score <= 100)) (PreH13 : (0 <= is_cadre)) (PreH14 : (is_cadre <= 1)) (PreH15 : (0 <= is_western)) (PreH16 : (is_western <= 1)) (PreH17 : (0 <= paper_count)) (PreH18 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> ((0 + 4000 ) + 2000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition scholarship_amount_safety_wit_118 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score > 80)) (PreH2 : (is_western <> 1)) (PreH3 : (final_score > 85)) (PreH4 : (final_score > 90)) (PreH5 : (class_score > 80)) (PreH6 : (final_score > 85)) (PreH7 : (paper_count > 0)) (PreH8 : (final_score > 80)) (PreH9 : (0 <= final_score)) (PreH10 : (final_score <= 100)) (PreH11 : (0 <= class_score)) (PreH12 : (class_score <= 100)) (PreH13 : (0 <= is_cadre)) (PreH14 : (is_cadre <= 1)) (PreH15 : (0 <= is_western)) (PreH16 : (is_western <= 1)) (PreH17 : (0 <= paper_count)) (PreH18 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> (((0 + 8000 ) + 4000 ) + 2000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition scholarship_amount_safety_wit_119 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score > 80)) (PreH2 : (final_score <= 85)) (PreH3 : (final_score <= 90)) (PreH4 : (final_score <= 85)) (PreH5 : (paper_count <= 0)) (PreH6 : (final_score > 80)) (PreH7 : (0 <= final_score)) (PreH8 : (final_score <= 100)) (PreH9 : (0 <= class_score)) (PreH10 : (class_score <= 100)) (PreH11 : (0 <= is_cadre)) (PreH12 : (is_cadre <= 1)) (PreH13 : (0 <= is_western)) (PreH14 : (is_western <= 1)) (PreH15 : (0 <= paper_count)) (PreH16 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> 0)
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition scholarship_amount_safety_wit_120 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score > 80)) (PreH2 : (final_score <= 85)) (PreH3 : (final_score <= 90)) (PreH4 : (final_score <= 85)) (PreH5 : (final_score <= 80)) (PreH6 : (0 <= final_score)) (PreH7 : (final_score <= 100)) (PreH8 : (0 <= class_score)) (PreH9 : (class_score <= 100)) (PreH10 : (0 <= is_cadre)) (PreH11 : (is_cadre <= 1)) (PreH12 : (0 <= is_western)) (PreH13 : (is_western <= 1)) (PreH14 : (0 <= paper_count)) (PreH15 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> 0)
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition scholarship_amount_safety_wit_121 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score > 80)) (PreH2 : (final_score <= 85)) (PreH3 : (final_score <= 90)) (PreH4 : (final_score <= 85)) (PreH5 : (paper_count > 0)) (PreH6 : (final_score > 80)) (PreH7 : (0 <= final_score)) (PreH8 : (final_score <= 100)) (PreH9 : (0 <= class_score)) (PreH10 : (class_score <= 100)) (PreH11 : (0 <= is_cadre)) (PreH12 : (is_cadre <= 1)) (PreH13 : (0 <= is_western)) (PreH14 : (is_western <= 1)) (PreH15 : (0 <= paper_count)) (PreH16 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> (0 + 8000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition scholarship_amount_safety_wit_122 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score > 80)) (PreH2 : (is_western = 1)) (PreH3 : (final_score > 85)) (PreH4 : (final_score <= 90)) (PreH5 : (class_score > 80)) (PreH6 : (final_score > 85)) (PreH7 : (paper_count <= 0)) (PreH8 : (final_score > 80)) (PreH9 : (0 <= final_score)) (PreH10 : (final_score <= 100)) (PreH11 : (0 <= class_score)) (PreH12 : (class_score <= 100)) (PreH13 : (0 <= is_cadre)) (PreH14 : (is_cadre <= 1)) (PreH15 : (0 <= is_western)) (PreH16 : (is_western <= 1)) (PreH17 : (0 <= paper_count)) (PreH18 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> ((0 + 4000 ) + 1000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition scholarship_amount_safety_wit_123 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score > 80)) (PreH2 : (is_western = 1)) (PreH3 : (final_score > 85)) (PreH4 : (final_score <= 90)) (PreH5 : (class_score > 80)) (PreH6 : (final_score > 85)) (PreH7 : (paper_count > 0)) (PreH8 : (final_score > 80)) (PreH9 : (0 <= final_score)) (PreH10 : (final_score <= 100)) (PreH11 : (0 <= class_score)) (PreH12 : (class_score <= 100)) (PreH13 : (0 <= is_cadre)) (PreH14 : (is_cadre <= 1)) (PreH15 : (0 <= is_western)) (PreH16 : (is_western <= 1)) (PreH17 : (0 <= paper_count)) (PreH18 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> (((0 + 8000 ) + 4000 ) + 1000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition scholarship_amount_safety_wit_124 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score > 80)) (PreH2 : (is_western = 1)) (PreH3 : (final_score > 85)) (PreH4 : (final_score > 90)) (PreH5 : (class_score > 80)) (PreH6 : (final_score > 85)) (PreH7 : (paper_count <= 0)) (PreH8 : (final_score > 80)) (PreH9 : (0 <= final_score)) (PreH10 : (final_score <= 100)) (PreH11 : (0 <= class_score)) (PreH12 : (class_score <= 100)) (PreH13 : (0 <= is_cadre)) (PreH14 : (is_cadre <= 1)) (PreH15 : (0 <= is_western)) (PreH16 : (is_western <= 1)) (PreH17 : (0 <= paper_count)) (PreH18 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> (((0 + 4000 ) + 2000 ) + 1000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition scholarship_amount_safety_wit_125 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score > 80)) (PreH2 : (is_western = 1)) (PreH3 : (final_score > 85)) (PreH4 : (final_score > 90)) (PreH5 : (class_score > 80)) (PreH6 : (final_score > 85)) (PreH7 : (paper_count > 0)) (PreH8 : (final_score > 80)) (PreH9 : (0 <= final_score)) (PreH10 : (final_score <= 100)) (PreH11 : (0 <= class_score)) (PreH12 : (class_score <= 100)) (PreH13 : (0 <= is_cadre)) (PreH14 : (is_cadre <= 1)) (PreH15 : (0 <= is_western)) (PreH16 : (is_western <= 1)) (PreH17 : (0 <= paper_count)) (PreH18 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> ((((0 + 8000 ) + 4000 ) + 2000 ) + 1000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition scholarship_amount_safety_wit_126 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre = 1)) (PreH2 : (class_score > 80)) (PreH3 : (is_western = 1)) (PreH4 : (final_score > 85)) (PreH5 : (final_score > 90)) (PreH6 : (class_score > 80)) (PreH7 : (final_score > 85)) (PreH8 : (paper_count > 0)) (PreH9 : (final_score > 80)) (PreH10 : (0 <= final_score)) (PreH11 : (final_score <= 100)) (PreH12 : (0 <= class_score)) (PreH13 : (class_score <= 100)) (PreH14 : (0 <= is_cadre)) (PreH15 : (is_cadre <= 1)) (PreH16 : (0 <= is_western)) (PreH17 : (is_western <= 1)) (PreH18 : (0 <= paper_count)) (PreH19 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> ((((0 + 8000 ) + 4000 ) + 2000 ) + 1000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ ((((((0 + 8000 ) + 4000 ) + 2000 ) + 1000 ) + 850 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((((0 + 8000 ) + 4000 ) + 2000 ) + 1000 ) + 850 )) ”
.

Definition scholarship_amount_safety_wit_127 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre = 1)) (PreH2 : (class_score > 80)) (PreH3 : (is_western = 1)) (PreH4 : (final_score > 85)) (PreH5 : (final_score > 90)) (PreH6 : (class_score > 80)) (PreH7 : (final_score > 85)) (PreH8 : (paper_count > 0)) (PreH9 : (final_score > 80)) (PreH10 : (0 <= final_score)) (PreH11 : (final_score <= 100)) (PreH12 : (0 <= class_score)) (PreH13 : (class_score <= 100)) (PreH14 : (0 <= is_cadre)) (PreH15 : (is_cadre <= 1)) (PreH16 : (0 <= is_western)) (PreH17 : (is_western <= 1)) (PreH18 : (0 <= paper_count)) (PreH19 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> ((((0 + 8000 ) + 4000 ) + 2000 ) + 1000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (850 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 850) ”
.

Definition scholarship_amount_safety_wit_128 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre = 1)) (PreH2 : (class_score > 80)) (PreH3 : (is_western = 1)) (PreH4 : (final_score > 85)) (PreH5 : (final_score > 90)) (PreH6 : (class_score > 80)) (PreH7 : (final_score > 85)) (PreH8 : (paper_count <= 0)) (PreH9 : (final_score > 80)) (PreH10 : (0 <= final_score)) (PreH11 : (final_score <= 100)) (PreH12 : (0 <= class_score)) (PreH13 : (class_score <= 100)) (PreH14 : (0 <= is_cadre)) (PreH15 : (is_cadre <= 1)) (PreH16 : (0 <= is_western)) (PreH17 : (is_western <= 1)) (PreH18 : (0 <= paper_count)) (PreH19 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> (((0 + 4000 ) + 2000 ) + 1000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (((((0 + 4000 ) + 2000 ) + 1000 ) + 850 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((0 + 4000 ) + 2000 ) + 1000 ) + 850 )) ”
.

Definition scholarship_amount_safety_wit_129 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre = 1)) (PreH2 : (class_score > 80)) (PreH3 : (is_western = 1)) (PreH4 : (final_score > 85)) (PreH5 : (final_score > 90)) (PreH6 : (class_score > 80)) (PreH7 : (final_score > 85)) (PreH8 : (paper_count <= 0)) (PreH9 : (final_score > 80)) (PreH10 : (0 <= final_score)) (PreH11 : (final_score <= 100)) (PreH12 : (0 <= class_score)) (PreH13 : (class_score <= 100)) (PreH14 : (0 <= is_cadre)) (PreH15 : (is_cadre <= 1)) (PreH16 : (0 <= is_western)) (PreH17 : (is_western <= 1)) (PreH18 : (0 <= paper_count)) (PreH19 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> (((0 + 4000 ) + 2000 ) + 1000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (850 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 850) ”
.

Definition scholarship_amount_safety_wit_130 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre = 1)) (PreH2 : (class_score > 80)) (PreH3 : (is_western = 1)) (PreH4 : (final_score > 85)) (PreH5 : (final_score <= 90)) (PreH6 : (class_score > 80)) (PreH7 : (final_score > 85)) (PreH8 : (paper_count > 0)) (PreH9 : (final_score > 80)) (PreH10 : (0 <= final_score)) (PreH11 : (final_score <= 100)) (PreH12 : (0 <= class_score)) (PreH13 : (class_score <= 100)) (PreH14 : (0 <= is_cadre)) (PreH15 : (is_cadre <= 1)) (PreH16 : (0 <= is_western)) (PreH17 : (is_western <= 1)) (PreH18 : (0 <= paper_count)) (PreH19 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> (((0 + 8000 ) + 4000 ) + 1000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (((((0 + 8000 ) + 4000 ) + 1000 ) + 850 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((0 + 8000 ) + 4000 ) + 1000 ) + 850 )) ”
.

Definition scholarship_amount_safety_wit_131 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre = 1)) (PreH2 : (class_score > 80)) (PreH3 : (is_western = 1)) (PreH4 : (final_score > 85)) (PreH5 : (final_score <= 90)) (PreH6 : (class_score > 80)) (PreH7 : (final_score > 85)) (PreH8 : (paper_count > 0)) (PreH9 : (final_score > 80)) (PreH10 : (0 <= final_score)) (PreH11 : (final_score <= 100)) (PreH12 : (0 <= class_score)) (PreH13 : (class_score <= 100)) (PreH14 : (0 <= is_cadre)) (PreH15 : (is_cadre <= 1)) (PreH16 : (0 <= is_western)) (PreH17 : (is_western <= 1)) (PreH18 : (0 <= paper_count)) (PreH19 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> (((0 + 8000 ) + 4000 ) + 1000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (850 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 850) ”
.

Definition scholarship_amount_safety_wit_132 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre = 1)) (PreH2 : (class_score > 80)) (PreH3 : (is_western = 1)) (PreH4 : (final_score > 85)) (PreH5 : (final_score <= 90)) (PreH6 : (class_score > 80)) (PreH7 : (final_score > 85)) (PreH8 : (paper_count <= 0)) (PreH9 : (final_score > 80)) (PreH10 : (0 <= final_score)) (PreH11 : (final_score <= 100)) (PreH12 : (0 <= class_score)) (PreH13 : (class_score <= 100)) (PreH14 : (0 <= is_cadre)) (PreH15 : (is_cadre <= 1)) (PreH16 : (0 <= is_western)) (PreH17 : (is_western <= 1)) (PreH18 : (0 <= paper_count)) (PreH19 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> ((0 + 4000 ) + 1000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ ((((0 + 4000 ) + 1000 ) + 850 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((0 + 4000 ) + 1000 ) + 850 )) ”
.

Definition scholarship_amount_safety_wit_133 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre = 1)) (PreH2 : (class_score > 80)) (PreH3 : (is_western = 1)) (PreH4 : (final_score > 85)) (PreH5 : (final_score <= 90)) (PreH6 : (class_score > 80)) (PreH7 : (final_score > 85)) (PreH8 : (paper_count <= 0)) (PreH9 : (final_score > 80)) (PreH10 : (0 <= final_score)) (PreH11 : (final_score <= 100)) (PreH12 : (0 <= class_score)) (PreH13 : (class_score <= 100)) (PreH14 : (0 <= is_cadre)) (PreH15 : (is_cadre <= 1)) (PreH16 : (0 <= is_western)) (PreH17 : (is_western <= 1)) (PreH18 : (0 <= paper_count)) (PreH19 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> ((0 + 4000 ) + 1000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (850 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 850) ”
.

Definition scholarship_amount_safety_wit_134 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre = 1)) (PreH2 : (class_score > 80)) (PreH3 : (final_score <= 85)) (PreH4 : (final_score <= 90)) (PreH5 : (final_score <= 85)) (PreH6 : (paper_count > 0)) (PreH7 : (final_score > 80)) (PreH8 : (0 <= final_score)) (PreH9 : (final_score <= 100)) (PreH10 : (0 <= class_score)) (PreH11 : (class_score <= 100)) (PreH12 : (0 <= is_cadre)) (PreH13 : (is_cadre <= 1)) (PreH14 : (0 <= is_western)) (PreH15 : (is_western <= 1)) (PreH16 : (0 <= paper_count)) (PreH17 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> (0 + 8000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (((0 + 8000 ) + 850 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((0 + 8000 ) + 850 )) ”
.

Definition scholarship_amount_safety_wit_135 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre = 1)) (PreH2 : (class_score > 80)) (PreH3 : (final_score <= 85)) (PreH4 : (final_score <= 90)) (PreH5 : (final_score <= 85)) (PreH6 : (paper_count > 0)) (PreH7 : (final_score > 80)) (PreH8 : (0 <= final_score)) (PreH9 : (final_score <= 100)) (PreH10 : (0 <= class_score)) (PreH11 : (class_score <= 100)) (PreH12 : (0 <= is_cadre)) (PreH13 : (is_cadre <= 1)) (PreH14 : (0 <= is_western)) (PreH15 : (is_western <= 1)) (PreH16 : (0 <= paper_count)) (PreH17 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> (0 + 8000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (850 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 850) ”
.

Definition scholarship_amount_safety_wit_136 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre = 1)) (PreH2 : (class_score > 80)) (PreH3 : (final_score <= 85)) (PreH4 : (final_score <= 90)) (PreH5 : (final_score <= 85)) (PreH6 : (final_score <= 80)) (PreH7 : (0 <= final_score)) (PreH8 : (final_score <= 100)) (PreH9 : (0 <= class_score)) (PreH10 : (class_score <= 100)) (PreH11 : (0 <= is_cadre)) (PreH12 : (is_cadre <= 1)) (PreH13 : (0 <= is_western)) (PreH14 : (is_western <= 1)) (PreH15 : (0 <= paper_count)) (PreH16 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> 0)
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ ((0 + 850 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (0 + 850 )) ”
.

Definition scholarship_amount_safety_wit_137 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre = 1)) (PreH2 : (class_score > 80)) (PreH3 : (final_score <= 85)) (PreH4 : (final_score <= 90)) (PreH5 : (final_score <= 85)) (PreH6 : (final_score <= 80)) (PreH7 : (0 <= final_score)) (PreH8 : (final_score <= 100)) (PreH9 : (0 <= class_score)) (PreH10 : (class_score <= 100)) (PreH11 : (0 <= is_cadre)) (PreH12 : (is_cadre <= 1)) (PreH13 : (0 <= is_western)) (PreH14 : (is_western <= 1)) (PreH15 : (0 <= paper_count)) (PreH16 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> 0)
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (850 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 850) ”
.

Definition scholarship_amount_safety_wit_138 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre = 1)) (PreH2 : (class_score > 80)) (PreH3 : (final_score <= 85)) (PreH4 : (final_score <= 90)) (PreH5 : (final_score <= 85)) (PreH6 : (paper_count <= 0)) (PreH7 : (final_score > 80)) (PreH8 : (0 <= final_score)) (PreH9 : (final_score <= 100)) (PreH10 : (0 <= class_score)) (PreH11 : (class_score <= 100)) (PreH12 : (0 <= is_cadre)) (PreH13 : (is_cadre <= 1)) (PreH14 : (0 <= is_western)) (PreH15 : (is_western <= 1)) (PreH16 : (0 <= paper_count)) (PreH17 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> 0)
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ ((0 + 850 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (0 + 850 )) ”
.

Definition scholarship_amount_safety_wit_139 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre = 1)) (PreH2 : (class_score > 80)) (PreH3 : (final_score <= 85)) (PreH4 : (final_score <= 90)) (PreH5 : (final_score <= 85)) (PreH6 : (paper_count <= 0)) (PreH7 : (final_score > 80)) (PreH8 : (0 <= final_score)) (PreH9 : (final_score <= 100)) (PreH10 : (0 <= class_score)) (PreH11 : (class_score <= 100)) (PreH12 : (0 <= is_cadre)) (PreH13 : (is_cadre <= 1)) (PreH14 : (0 <= is_western)) (PreH15 : (is_western <= 1)) (PreH16 : (0 <= paper_count)) (PreH17 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> 0)
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (850 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 850) ”
.

Definition scholarship_amount_safety_wit_140 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre = 1)) (PreH2 : (class_score > 80)) (PreH3 : (is_western <> 1)) (PreH4 : (final_score > 85)) (PreH5 : (final_score > 90)) (PreH6 : (class_score > 80)) (PreH7 : (final_score > 85)) (PreH8 : (paper_count > 0)) (PreH9 : (final_score > 80)) (PreH10 : (0 <= final_score)) (PreH11 : (final_score <= 100)) (PreH12 : (0 <= class_score)) (PreH13 : (class_score <= 100)) (PreH14 : (0 <= is_cadre)) (PreH15 : (is_cadre <= 1)) (PreH16 : (0 <= is_western)) (PreH17 : (is_western <= 1)) (PreH18 : (0 <= paper_count)) (PreH19 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> (((0 + 8000 ) + 4000 ) + 2000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (((((0 + 8000 ) + 4000 ) + 2000 ) + 850 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((0 + 8000 ) + 4000 ) + 2000 ) + 850 )) ”
.

Definition scholarship_amount_safety_wit_141 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre = 1)) (PreH2 : (class_score > 80)) (PreH3 : (is_western <> 1)) (PreH4 : (final_score > 85)) (PreH5 : (final_score > 90)) (PreH6 : (class_score > 80)) (PreH7 : (final_score > 85)) (PreH8 : (paper_count > 0)) (PreH9 : (final_score > 80)) (PreH10 : (0 <= final_score)) (PreH11 : (final_score <= 100)) (PreH12 : (0 <= class_score)) (PreH13 : (class_score <= 100)) (PreH14 : (0 <= is_cadre)) (PreH15 : (is_cadre <= 1)) (PreH16 : (0 <= is_western)) (PreH17 : (is_western <= 1)) (PreH18 : (0 <= paper_count)) (PreH19 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> (((0 + 8000 ) + 4000 ) + 2000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (850 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 850) ”
.

Definition scholarship_amount_safety_wit_142 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre = 1)) (PreH2 : (class_score > 80)) (PreH3 : (is_western <> 1)) (PreH4 : (final_score > 85)) (PreH5 : (final_score > 90)) (PreH6 : (class_score > 80)) (PreH7 : (final_score > 85)) (PreH8 : (paper_count <= 0)) (PreH9 : (final_score > 80)) (PreH10 : (0 <= final_score)) (PreH11 : (final_score <= 100)) (PreH12 : (0 <= class_score)) (PreH13 : (class_score <= 100)) (PreH14 : (0 <= is_cadre)) (PreH15 : (is_cadre <= 1)) (PreH16 : (0 <= is_western)) (PreH17 : (is_western <= 1)) (PreH18 : (0 <= paper_count)) (PreH19 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> ((0 + 4000 ) + 2000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ ((((0 + 4000 ) + 2000 ) + 850 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((0 + 4000 ) + 2000 ) + 850 )) ”
.

Definition scholarship_amount_safety_wit_143 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre = 1)) (PreH2 : (class_score > 80)) (PreH3 : (is_western <> 1)) (PreH4 : (final_score > 85)) (PreH5 : (final_score > 90)) (PreH6 : (class_score > 80)) (PreH7 : (final_score > 85)) (PreH8 : (paper_count <= 0)) (PreH9 : (final_score > 80)) (PreH10 : (0 <= final_score)) (PreH11 : (final_score <= 100)) (PreH12 : (0 <= class_score)) (PreH13 : (class_score <= 100)) (PreH14 : (0 <= is_cadre)) (PreH15 : (is_cadre <= 1)) (PreH16 : (0 <= is_western)) (PreH17 : (is_western <= 1)) (PreH18 : (0 <= paper_count)) (PreH19 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> ((0 + 4000 ) + 2000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (850 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 850) ”
.

Definition scholarship_amount_safety_wit_144 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre = 1)) (PreH2 : (class_score > 80)) (PreH3 : (is_western <> 1)) (PreH4 : (final_score > 85)) (PreH5 : (final_score <= 90)) (PreH6 : (class_score > 80)) (PreH7 : (final_score > 85)) (PreH8 : (paper_count > 0)) (PreH9 : (final_score > 80)) (PreH10 : (0 <= final_score)) (PreH11 : (final_score <= 100)) (PreH12 : (0 <= class_score)) (PreH13 : (class_score <= 100)) (PreH14 : (0 <= is_cadre)) (PreH15 : (is_cadre <= 1)) (PreH16 : (0 <= is_western)) (PreH17 : (is_western <= 1)) (PreH18 : (0 <= paper_count)) (PreH19 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> ((0 + 8000 ) + 4000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ ((((0 + 8000 ) + 4000 ) + 850 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((0 + 8000 ) + 4000 ) + 850 )) ”
.

Definition scholarship_amount_safety_wit_145 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre = 1)) (PreH2 : (class_score > 80)) (PreH3 : (is_western <> 1)) (PreH4 : (final_score > 85)) (PreH5 : (final_score <= 90)) (PreH6 : (class_score > 80)) (PreH7 : (final_score > 85)) (PreH8 : (paper_count > 0)) (PreH9 : (final_score > 80)) (PreH10 : (0 <= final_score)) (PreH11 : (final_score <= 100)) (PreH12 : (0 <= class_score)) (PreH13 : (class_score <= 100)) (PreH14 : (0 <= is_cadre)) (PreH15 : (is_cadre <= 1)) (PreH16 : (0 <= is_western)) (PreH17 : (is_western <= 1)) (PreH18 : (0 <= paper_count)) (PreH19 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> ((0 + 8000 ) + 4000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (850 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 850) ”
.

Definition scholarship_amount_safety_wit_146 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre = 1)) (PreH2 : (class_score > 80)) (PreH3 : (is_western <> 1)) (PreH4 : (final_score > 85)) (PreH5 : (final_score <= 90)) (PreH6 : (class_score > 80)) (PreH7 : (final_score > 85)) (PreH8 : (paper_count <= 0)) (PreH9 : (final_score > 80)) (PreH10 : (0 <= final_score)) (PreH11 : (final_score <= 100)) (PreH12 : (0 <= class_score)) (PreH13 : (class_score <= 100)) (PreH14 : (0 <= is_cadre)) (PreH15 : (is_cadre <= 1)) (PreH16 : (0 <= is_western)) (PreH17 : (is_western <= 1)) (PreH18 : (0 <= paper_count)) (PreH19 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> (0 + 4000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (((0 + 4000 ) + 850 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((0 + 4000 ) + 850 )) ”
.

Definition scholarship_amount_safety_wit_147 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre = 1)) (PreH2 : (class_score > 80)) (PreH3 : (is_western <> 1)) (PreH4 : (final_score > 85)) (PreH5 : (final_score <= 90)) (PreH6 : (class_score > 80)) (PreH7 : (final_score > 85)) (PreH8 : (paper_count <= 0)) (PreH9 : (final_score > 80)) (PreH10 : (0 <= final_score)) (PreH11 : (final_score <= 100)) (PreH12 : (0 <= class_score)) (PreH13 : (class_score <= 100)) (PreH14 : (0 <= is_cadre)) (PreH15 : (is_cadre <= 1)) (PreH16 : (0 <= is_western)) (PreH17 : (is_western <= 1)) (PreH18 : (0 <= paper_count)) (PreH19 : (paper_count <= 10)),
  ((( &( "amount" ) )) # Int  |-> (0 + 4000 ))
  **  ((( &( "final_score" ) )) # Int  |-> final_score)
  **  ((( &( "class_score" ) )) # Int  |-> class_score)
  **  ((( &( "is_cadre" ) )) # Int  |-> is_cadre)
  **  ((( &( "is_western" ) )) # Int  |-> is_western)
  **  ((( &( "paper_count" ) )) # Int  |-> paper_count)
|--
  “ (850 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 850) ”
.

Definition scholarship_amount_return_wit_1 :=
(
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre = 1)) (PreH2 : (class_score > 80)) (PreH3 : (is_western = 1)) (PreH4 : (final_score > 85)) (PreH5 : (final_score > 90)) (PreH6 : (class_score > 80)) (PreH7 : (final_score > 85)) (PreH8 : (paper_count > 0)) (PreH9 : (final_score > 80)) (PreH10 : (0 <= final_score)) (PreH11 : (final_score <= 100)) (PreH12 : (0 <= class_score)) (PreH13 : (class_score <= 100)) (PreH14 : (0 <= is_cadre)) (PreH15 : (is_cadre <= 1)) (PreH16 : (0 <= is_western)) (PreH17 : (is_western <= 1)) (PreH18 : (0 <= paper_count)) (PreH19 : (paper_count <= 10)),
  TT && emp 
|--
  “ ((((((0 + 8000 ) + 4000 ) + 2000 ) + 1000 ) + 850 ) = (scholarship (final_score) (class_score) (is_cadre) (is_western) (paper_count))) ”
  &&  “ (0 <= (((((0 + 8000 ) + 4000 ) + 2000 ) + 1000 ) + 850 )) ”
  &&  “ ((((((0 + 8000 ) + 4000 ) + 2000 ) + 1000 ) + 850 ) <= 15850) ”
  &&  emp
) \/
(
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre = 1)) (PreH2 : (class_score > 80)) (PreH3 : (is_western = 1)) (PreH4 : (final_score > 85)) (PreH5 : (final_score > 90)) (PreH6 : (class_score > 80)) (PreH7 : (final_score > 85)) (PreH8 : (paper_count > 0)) (PreH9 : (final_score > 80)) (PreH10 : (0 <= final_score)) (PreH11 : (final_score <= 100)) (PreH12 : (0 <= class_score)) (PreH13 : (class_score <= 100)) (PreH14 : (0 <= is_cadre)) (PreH15 : (is_cadre <= 1)) (PreH16 : (0 <= is_western)) (PreH17 : (is_western <= 1)) (PreH18 : (0 <= paper_count)) (PreH19 : (paper_count <= 10)),
  TT && emp 
|--
  “ ((((((0 + 8000 ) + 4000 ) + 2000 ) + 1000 ) + 850 ) = (scholarship (final_score) (class_score) (1) (1) (paper_count))) ”
  &&  emp
).

Definition scholarship_amount_return_wit_1_split_goal_1 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre = 1)) (PreH2 : (class_score > 80)) (PreH3 : (is_western = 1)) (PreH4 : (final_score > 85)) (PreH5 : (final_score > 90)) (PreH6 : (class_score > 80)) (PreH7 : (final_score > 85)) (PreH8 : (paper_count > 0)) (PreH9 : (final_score > 80)) (PreH10 : (0 <= final_score)) (PreH11 : (final_score <= 100)) (PreH12 : (0 <= class_score)) (PreH13 : (class_score <= 100)) (PreH14 : (0 <= is_cadre)) (PreH15 : (is_cadre <= 1)) (PreH16 : (0 <= is_western)) (PreH17 : (is_western <= 1)) (PreH18 : (0 <= paper_count)) (PreH19 : (paper_count <= 10)),
  ((((((0 + 8000 ) + 4000 ) + 2000 ) + 1000 ) + 850 ) = (scholarship (final_score) (class_score) (1) (1) (paper_count)))
.

Definition scholarship_amount_return_wit_2 :=
(
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre = 1)) (PreH2 : (class_score > 80)) (PreH3 : (is_western = 1)) (PreH4 : (final_score > 85)) (PreH5 : (final_score > 90)) (PreH6 : (class_score > 80)) (PreH7 : (final_score > 85)) (PreH8 : (paper_count <= 0)) (PreH9 : (final_score > 80)) (PreH10 : (0 <= final_score)) (PreH11 : (final_score <= 100)) (PreH12 : (0 <= class_score)) (PreH13 : (class_score <= 100)) (PreH14 : (0 <= is_cadre)) (PreH15 : (is_cadre <= 1)) (PreH16 : (0 <= is_western)) (PreH17 : (is_western <= 1)) (PreH18 : (0 <= paper_count)) (PreH19 : (paper_count <= 10)),
  TT && emp 
|--
  “ (((((0 + 4000 ) + 2000 ) + 1000 ) + 850 ) = (scholarship (final_score) (class_score) (is_cadre) (is_western) (paper_count))) ”
  &&  “ (0 <= ((((0 + 4000 ) + 2000 ) + 1000 ) + 850 )) ”
  &&  “ (((((0 + 4000 ) + 2000 ) + 1000 ) + 850 ) <= 15850) ”
  &&  emp
) \/
(
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre = 1)) (PreH2 : (class_score > 80)) (PreH3 : (is_western = 1)) (PreH4 : (final_score > 85)) (PreH5 : (final_score > 90)) (PreH6 : (class_score > 80)) (PreH7 : (final_score > 85)) (PreH8 : (paper_count <= 0)) (PreH9 : (final_score > 80)) (PreH10 : (0 <= final_score)) (PreH11 : (final_score <= 100)) (PreH12 : (0 <= class_score)) (PreH13 : (class_score <= 100)) (PreH14 : (0 <= is_cadre)) (PreH15 : (is_cadre <= 1)) (PreH16 : (0 <= is_western)) (PreH17 : (is_western <= 1)) (PreH18 : (0 <= paper_count)) (PreH19 : (paper_count <= 10)),
  TT && emp 
|--
  “ (((((0 + 4000 ) + 2000 ) + 1000 ) + 850 ) = (scholarship (final_score) (class_score) (1) (1) (paper_count))) ”
  &&  emp
).

Definition scholarship_amount_return_wit_2_split_goal_1 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre = 1)) (PreH2 : (class_score > 80)) (PreH3 : (is_western = 1)) (PreH4 : (final_score > 85)) (PreH5 : (final_score > 90)) (PreH6 : (class_score > 80)) (PreH7 : (final_score > 85)) (PreH8 : (paper_count <= 0)) (PreH9 : (final_score > 80)) (PreH10 : (0 <= final_score)) (PreH11 : (final_score <= 100)) (PreH12 : (0 <= class_score)) (PreH13 : (class_score <= 100)) (PreH14 : (0 <= is_cadre)) (PreH15 : (is_cadre <= 1)) (PreH16 : (0 <= is_western)) (PreH17 : (is_western <= 1)) (PreH18 : (0 <= paper_count)) (PreH19 : (paper_count <= 10)),
  (((((0 + 4000 ) + 2000 ) + 1000 ) + 850 ) = (scholarship (final_score) (class_score) (1) (1) (paper_count)))
.

Definition scholarship_amount_return_wit_3 :=
(
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre = 1)) (PreH2 : (class_score > 80)) (PreH3 : (is_western = 1)) (PreH4 : (final_score > 85)) (PreH5 : (final_score <= 90)) (PreH6 : (class_score > 80)) (PreH7 : (final_score > 85)) (PreH8 : (paper_count > 0)) (PreH9 : (final_score > 80)) (PreH10 : (0 <= final_score)) (PreH11 : (final_score <= 100)) (PreH12 : (0 <= class_score)) (PreH13 : (class_score <= 100)) (PreH14 : (0 <= is_cadre)) (PreH15 : (is_cadre <= 1)) (PreH16 : (0 <= is_western)) (PreH17 : (is_western <= 1)) (PreH18 : (0 <= paper_count)) (PreH19 : (paper_count <= 10)),
  TT && emp 
|--
  “ (((((0 + 8000 ) + 4000 ) + 1000 ) + 850 ) = (scholarship (final_score) (class_score) (is_cadre) (is_western) (paper_count))) ”
  &&  “ (0 <= ((((0 + 8000 ) + 4000 ) + 1000 ) + 850 )) ”
  &&  “ (((((0 + 8000 ) + 4000 ) + 1000 ) + 850 ) <= 15850) ”
  &&  emp
) \/
(
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre = 1)) (PreH2 : (class_score > 80)) (PreH3 : (is_western = 1)) (PreH4 : (final_score > 85)) (PreH5 : (final_score <= 90)) (PreH6 : (class_score > 80)) (PreH7 : (final_score > 85)) (PreH8 : (paper_count > 0)) (PreH9 : (final_score > 80)) (PreH10 : (0 <= final_score)) (PreH11 : (final_score <= 100)) (PreH12 : (0 <= class_score)) (PreH13 : (class_score <= 100)) (PreH14 : (0 <= is_cadre)) (PreH15 : (is_cadre <= 1)) (PreH16 : (0 <= is_western)) (PreH17 : (is_western <= 1)) (PreH18 : (0 <= paper_count)) (PreH19 : (paper_count <= 10)),
  TT && emp 
|--
  “ (((((0 + 8000 ) + 4000 ) + 1000 ) + 850 ) = (scholarship (final_score) (class_score) (1) (1) (paper_count))) ”
  &&  emp
).

Definition scholarship_amount_return_wit_3_split_goal_1 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre = 1)) (PreH2 : (class_score > 80)) (PreH3 : (is_western = 1)) (PreH4 : (final_score > 85)) (PreH5 : (final_score <= 90)) (PreH6 : (class_score > 80)) (PreH7 : (final_score > 85)) (PreH8 : (paper_count > 0)) (PreH9 : (final_score > 80)) (PreH10 : (0 <= final_score)) (PreH11 : (final_score <= 100)) (PreH12 : (0 <= class_score)) (PreH13 : (class_score <= 100)) (PreH14 : (0 <= is_cadre)) (PreH15 : (is_cadre <= 1)) (PreH16 : (0 <= is_western)) (PreH17 : (is_western <= 1)) (PreH18 : (0 <= paper_count)) (PreH19 : (paper_count <= 10)),
  (((((0 + 8000 ) + 4000 ) + 1000 ) + 850 ) = (scholarship (final_score) (class_score) (1) (1) (paper_count)))
.

Definition scholarship_amount_return_wit_4 :=
(
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre = 1)) (PreH2 : (class_score > 80)) (PreH3 : (is_western = 1)) (PreH4 : (final_score > 85)) (PreH5 : (final_score <= 90)) (PreH6 : (class_score > 80)) (PreH7 : (final_score > 85)) (PreH8 : (paper_count <= 0)) (PreH9 : (final_score > 80)) (PreH10 : (0 <= final_score)) (PreH11 : (final_score <= 100)) (PreH12 : (0 <= class_score)) (PreH13 : (class_score <= 100)) (PreH14 : (0 <= is_cadre)) (PreH15 : (is_cadre <= 1)) (PreH16 : (0 <= is_western)) (PreH17 : (is_western <= 1)) (PreH18 : (0 <= paper_count)) (PreH19 : (paper_count <= 10)),
  TT && emp 
|--
  “ ((((0 + 4000 ) + 1000 ) + 850 ) = (scholarship (final_score) (class_score) (is_cadre) (is_western) (paper_count))) ”
  &&  “ (0 <= (((0 + 4000 ) + 1000 ) + 850 )) ”
  &&  “ ((((0 + 4000 ) + 1000 ) + 850 ) <= 15850) ”
  &&  emp
) \/
(
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre = 1)) (PreH2 : (class_score > 80)) (PreH3 : (is_western = 1)) (PreH4 : (final_score > 85)) (PreH5 : (final_score <= 90)) (PreH6 : (class_score > 80)) (PreH7 : (final_score > 85)) (PreH8 : (paper_count <= 0)) (PreH9 : (final_score > 80)) (PreH10 : (0 <= final_score)) (PreH11 : (final_score <= 100)) (PreH12 : (0 <= class_score)) (PreH13 : (class_score <= 100)) (PreH14 : (0 <= is_cadre)) (PreH15 : (is_cadre <= 1)) (PreH16 : (0 <= is_western)) (PreH17 : (is_western <= 1)) (PreH18 : (0 <= paper_count)) (PreH19 : (paper_count <= 10)),
  TT && emp 
|--
  “ ((((0 + 4000 ) + 1000 ) + 850 ) = (scholarship (final_score) (class_score) (1) (1) (paper_count))) ”
  &&  emp
).

Definition scholarship_amount_return_wit_4_split_goal_1 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre = 1)) (PreH2 : (class_score > 80)) (PreH3 : (is_western = 1)) (PreH4 : (final_score > 85)) (PreH5 : (final_score <= 90)) (PreH6 : (class_score > 80)) (PreH7 : (final_score > 85)) (PreH8 : (paper_count <= 0)) (PreH9 : (final_score > 80)) (PreH10 : (0 <= final_score)) (PreH11 : (final_score <= 100)) (PreH12 : (0 <= class_score)) (PreH13 : (class_score <= 100)) (PreH14 : (0 <= is_cadre)) (PreH15 : (is_cadre <= 1)) (PreH16 : (0 <= is_western)) (PreH17 : (is_western <= 1)) (PreH18 : (0 <= paper_count)) (PreH19 : (paper_count <= 10)),
  ((((0 + 4000 ) + 1000 ) + 850 ) = (scholarship (final_score) (class_score) (1) (1) (paper_count)))
.

Definition scholarship_amount_return_wit_5 :=
(
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre = 1)) (PreH2 : (class_score > 80)) (PreH3 : (final_score <= 85)) (PreH4 : (final_score <= 90)) (PreH5 : (final_score <= 85)) (PreH6 : (paper_count > 0)) (PreH7 : (final_score > 80)) (PreH8 : (0 <= final_score)) (PreH9 : (final_score <= 100)) (PreH10 : (0 <= class_score)) (PreH11 : (class_score <= 100)) (PreH12 : (0 <= is_cadre)) (PreH13 : (is_cadre <= 1)) (PreH14 : (0 <= is_western)) (PreH15 : (is_western <= 1)) (PreH16 : (0 <= paper_count)) (PreH17 : (paper_count <= 10)),
  TT && emp 
|--
  “ (((0 + 8000 ) + 850 ) = (scholarship (final_score) (class_score) (is_cadre) (is_western) (paper_count))) ”
  &&  “ (0 <= ((0 + 8000 ) + 850 )) ”
  &&  “ (((0 + 8000 ) + 850 ) <= 15850) ”
  &&  emp
) \/
(
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre = 1)) (PreH2 : (class_score > 80)) (PreH3 : (final_score <= 85)) (PreH4 : (final_score <= 90)) (PreH5 : (final_score <= 85)) (PreH6 : (paper_count > 0)) (PreH7 : (final_score > 80)) (PreH8 : (0 <= final_score)) (PreH9 : (final_score <= 100)) (PreH10 : (0 <= class_score)) (PreH11 : (class_score <= 100)) (PreH12 : (0 <= is_cadre)) (PreH13 : (is_cadre <= 1)) (PreH14 : (0 <= is_western)) (PreH15 : (is_western <= 1)) (PreH16 : (0 <= paper_count)) (PreH17 : (paper_count <= 10)),
  TT && emp 
|--
  “ (((0 + 8000 ) + 850 ) = (scholarship (final_score) (class_score) (1) (is_western) (paper_count))) ”
  &&  emp
).

Definition scholarship_amount_return_wit_5_split_goal_1 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre = 1)) (PreH2 : (class_score > 80)) (PreH3 : (final_score <= 85)) (PreH4 : (final_score <= 90)) (PreH5 : (final_score <= 85)) (PreH6 : (paper_count > 0)) (PreH7 : (final_score > 80)) (PreH8 : (0 <= final_score)) (PreH9 : (final_score <= 100)) (PreH10 : (0 <= class_score)) (PreH11 : (class_score <= 100)) (PreH12 : (0 <= is_cadre)) (PreH13 : (is_cadre <= 1)) (PreH14 : (0 <= is_western)) (PreH15 : (is_western <= 1)) (PreH16 : (0 <= paper_count)) (PreH17 : (paper_count <= 10)),
  (((0 + 8000 ) + 850 ) = (scholarship (final_score) (class_score) (1) (is_western) (paper_count)))
.

Definition scholarship_amount_return_wit_6 :=
(
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre = 1)) (PreH2 : (class_score > 80)) (PreH3 : (final_score <= 85)) (PreH4 : (final_score <= 90)) (PreH5 : (final_score <= 85)) (PreH6 : (final_score <= 80)) (PreH7 : (0 <= final_score)) (PreH8 : (final_score <= 100)) (PreH9 : (0 <= class_score)) (PreH10 : (class_score <= 100)) (PreH11 : (0 <= is_cadre)) (PreH12 : (is_cadre <= 1)) (PreH13 : (0 <= is_western)) (PreH14 : (is_western <= 1)) (PreH15 : (0 <= paper_count)) (PreH16 : (paper_count <= 10)),
  TT && emp 
|--
  “ ((0 + 850 ) = (scholarship (final_score) (class_score) (is_cadre) (is_western) (paper_count))) ”
  &&  “ (0 <= (0 + 850 )) ”
  &&  “ ((0 + 850 ) <= 15850) ”
  &&  emp
) \/
(
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre = 1)) (PreH2 : (class_score > 80)) (PreH3 : (final_score <= 85)) (PreH4 : (final_score <= 90)) (PreH5 : (final_score <= 85)) (PreH6 : (final_score <= 80)) (PreH7 : (0 <= final_score)) (PreH8 : (final_score <= 100)) (PreH9 : (0 <= class_score)) (PreH10 : (class_score <= 100)) (PreH11 : (0 <= is_cadre)) (PreH12 : (is_cadre <= 1)) (PreH13 : (0 <= is_western)) (PreH14 : (is_western <= 1)) (PreH15 : (0 <= paper_count)) (PreH16 : (paper_count <= 10)),
  TT && emp 
|--
  “ ((0 + 850 ) = (scholarship (final_score) (class_score) (1) (is_western) (paper_count))) ”
  &&  emp
).

Definition scholarship_amount_return_wit_6_split_goal_1 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre = 1)) (PreH2 : (class_score > 80)) (PreH3 : (final_score <= 85)) (PreH4 : (final_score <= 90)) (PreH5 : (final_score <= 85)) (PreH6 : (final_score <= 80)) (PreH7 : (0 <= final_score)) (PreH8 : (final_score <= 100)) (PreH9 : (0 <= class_score)) (PreH10 : (class_score <= 100)) (PreH11 : (0 <= is_cadre)) (PreH12 : (is_cadre <= 1)) (PreH13 : (0 <= is_western)) (PreH14 : (is_western <= 1)) (PreH15 : (0 <= paper_count)) (PreH16 : (paper_count <= 10)),
  ((0 + 850 ) = (scholarship (final_score) (class_score) (1) (is_western) (paper_count)))
.

Definition scholarship_amount_return_wit_7 :=
(
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre = 1)) (PreH2 : (class_score > 80)) (PreH3 : (final_score <= 85)) (PreH4 : (final_score <= 90)) (PreH5 : (final_score <= 85)) (PreH6 : (paper_count <= 0)) (PreH7 : (final_score > 80)) (PreH8 : (0 <= final_score)) (PreH9 : (final_score <= 100)) (PreH10 : (0 <= class_score)) (PreH11 : (class_score <= 100)) (PreH12 : (0 <= is_cadre)) (PreH13 : (is_cadre <= 1)) (PreH14 : (0 <= is_western)) (PreH15 : (is_western <= 1)) (PreH16 : (0 <= paper_count)) (PreH17 : (paper_count <= 10)),
  TT && emp 
|--
  “ ((0 + 850 ) = (scholarship (final_score) (class_score) (is_cadre) (is_western) (paper_count))) ”
  &&  “ (0 <= (0 + 850 )) ”
  &&  “ ((0 + 850 ) <= 15850) ”
  &&  emp
) \/
(
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre = 1)) (PreH2 : (class_score > 80)) (PreH3 : (final_score <= 85)) (PreH4 : (final_score <= 90)) (PreH5 : (final_score <= 85)) (PreH6 : (paper_count <= 0)) (PreH7 : (final_score > 80)) (PreH8 : (0 <= final_score)) (PreH9 : (final_score <= 100)) (PreH10 : (0 <= class_score)) (PreH11 : (class_score <= 100)) (PreH12 : (0 <= is_cadre)) (PreH13 : (is_cadre <= 1)) (PreH14 : (0 <= is_western)) (PreH15 : (is_western <= 1)) (PreH16 : (0 <= paper_count)) (PreH17 : (paper_count <= 10)),
  TT && emp 
|--
  “ ((0 + 850 ) = (scholarship (final_score) (class_score) (1) (is_western) (paper_count))) ”
  &&  emp
).

Definition scholarship_amount_return_wit_7_split_goal_1 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre = 1)) (PreH2 : (class_score > 80)) (PreH3 : (final_score <= 85)) (PreH4 : (final_score <= 90)) (PreH5 : (final_score <= 85)) (PreH6 : (paper_count <= 0)) (PreH7 : (final_score > 80)) (PreH8 : (0 <= final_score)) (PreH9 : (final_score <= 100)) (PreH10 : (0 <= class_score)) (PreH11 : (class_score <= 100)) (PreH12 : (0 <= is_cadre)) (PreH13 : (is_cadre <= 1)) (PreH14 : (0 <= is_western)) (PreH15 : (is_western <= 1)) (PreH16 : (0 <= paper_count)) (PreH17 : (paper_count <= 10)),
  ((0 + 850 ) = (scholarship (final_score) (class_score) (1) (is_western) (paper_count)))
.

Definition scholarship_amount_return_wit_8 :=
(
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre = 1)) (PreH2 : (class_score > 80)) (PreH3 : (is_western <> 1)) (PreH4 : (final_score > 85)) (PreH5 : (final_score > 90)) (PreH6 : (class_score > 80)) (PreH7 : (final_score > 85)) (PreH8 : (paper_count > 0)) (PreH9 : (final_score > 80)) (PreH10 : (0 <= final_score)) (PreH11 : (final_score <= 100)) (PreH12 : (0 <= class_score)) (PreH13 : (class_score <= 100)) (PreH14 : (0 <= is_cadre)) (PreH15 : (is_cadre <= 1)) (PreH16 : (0 <= is_western)) (PreH17 : (is_western <= 1)) (PreH18 : (0 <= paper_count)) (PreH19 : (paper_count <= 10)),
  TT && emp 
|--
  “ (((((0 + 8000 ) + 4000 ) + 2000 ) + 850 ) = (scholarship (final_score) (class_score) (is_cadre) (is_western) (paper_count))) ”
  &&  “ (0 <= ((((0 + 8000 ) + 4000 ) + 2000 ) + 850 )) ”
  &&  “ (((((0 + 8000 ) + 4000 ) + 2000 ) + 850 ) <= 15850) ”
  &&  emp
) \/
(
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre = 1)) (PreH2 : (class_score > 80)) (PreH3 : (is_western <> 1)) (PreH4 : (final_score > 85)) (PreH5 : (final_score > 90)) (PreH6 : (class_score > 80)) (PreH7 : (final_score > 85)) (PreH8 : (paper_count > 0)) (PreH9 : (final_score > 80)) (PreH10 : (0 <= final_score)) (PreH11 : (final_score <= 100)) (PreH12 : (0 <= class_score)) (PreH13 : (class_score <= 100)) (PreH14 : (0 <= is_cadre)) (PreH15 : (is_cadre <= 1)) (PreH16 : (0 <= is_western)) (PreH17 : (is_western <= 1)) (PreH18 : (0 <= paper_count)) (PreH19 : (paper_count <= 10)),
  TT && emp 
|--
  “ (((((0 + 8000 ) + 4000 ) + 2000 ) + 850 ) = (scholarship (final_score) (class_score) (1) (is_western) (paper_count))) ”
  &&  emp
).

Definition scholarship_amount_return_wit_8_split_goal_1 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre = 1)) (PreH2 : (class_score > 80)) (PreH3 : (is_western <> 1)) (PreH4 : (final_score > 85)) (PreH5 : (final_score > 90)) (PreH6 : (class_score > 80)) (PreH7 : (final_score > 85)) (PreH8 : (paper_count > 0)) (PreH9 : (final_score > 80)) (PreH10 : (0 <= final_score)) (PreH11 : (final_score <= 100)) (PreH12 : (0 <= class_score)) (PreH13 : (class_score <= 100)) (PreH14 : (0 <= is_cadre)) (PreH15 : (is_cadre <= 1)) (PreH16 : (0 <= is_western)) (PreH17 : (is_western <= 1)) (PreH18 : (0 <= paper_count)) (PreH19 : (paper_count <= 10)),
  (((((0 + 8000 ) + 4000 ) + 2000 ) + 850 ) = (scholarship (final_score) (class_score) (1) (is_western) (paper_count)))
.

Definition scholarship_amount_return_wit_9 :=
(
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre = 1)) (PreH2 : (class_score > 80)) (PreH3 : (is_western <> 1)) (PreH4 : (final_score > 85)) (PreH5 : (final_score > 90)) (PreH6 : (class_score > 80)) (PreH7 : (final_score > 85)) (PreH8 : (paper_count <= 0)) (PreH9 : (final_score > 80)) (PreH10 : (0 <= final_score)) (PreH11 : (final_score <= 100)) (PreH12 : (0 <= class_score)) (PreH13 : (class_score <= 100)) (PreH14 : (0 <= is_cadre)) (PreH15 : (is_cadre <= 1)) (PreH16 : (0 <= is_western)) (PreH17 : (is_western <= 1)) (PreH18 : (0 <= paper_count)) (PreH19 : (paper_count <= 10)),
  TT && emp 
|--
  “ ((((0 + 4000 ) + 2000 ) + 850 ) = (scholarship (final_score) (class_score) (is_cadre) (is_western) (paper_count))) ”
  &&  “ (0 <= (((0 + 4000 ) + 2000 ) + 850 )) ”
  &&  “ ((((0 + 4000 ) + 2000 ) + 850 ) <= 15850) ”
  &&  emp
) \/
(
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre = 1)) (PreH2 : (class_score > 80)) (PreH3 : (is_western <> 1)) (PreH4 : (final_score > 85)) (PreH5 : (final_score > 90)) (PreH6 : (class_score > 80)) (PreH7 : (final_score > 85)) (PreH8 : (paper_count <= 0)) (PreH9 : (final_score > 80)) (PreH10 : (0 <= final_score)) (PreH11 : (final_score <= 100)) (PreH12 : (0 <= class_score)) (PreH13 : (class_score <= 100)) (PreH14 : (0 <= is_cadre)) (PreH15 : (is_cadre <= 1)) (PreH16 : (0 <= is_western)) (PreH17 : (is_western <= 1)) (PreH18 : (0 <= paper_count)) (PreH19 : (paper_count <= 10)),
  TT && emp 
|--
  “ ((((0 + 4000 ) + 2000 ) + 850 ) = (scholarship (final_score) (class_score) (1) (is_western) (paper_count))) ”
  &&  emp
).

Definition scholarship_amount_return_wit_9_split_goal_1 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre = 1)) (PreH2 : (class_score > 80)) (PreH3 : (is_western <> 1)) (PreH4 : (final_score > 85)) (PreH5 : (final_score > 90)) (PreH6 : (class_score > 80)) (PreH7 : (final_score > 85)) (PreH8 : (paper_count <= 0)) (PreH9 : (final_score > 80)) (PreH10 : (0 <= final_score)) (PreH11 : (final_score <= 100)) (PreH12 : (0 <= class_score)) (PreH13 : (class_score <= 100)) (PreH14 : (0 <= is_cadre)) (PreH15 : (is_cadre <= 1)) (PreH16 : (0 <= is_western)) (PreH17 : (is_western <= 1)) (PreH18 : (0 <= paper_count)) (PreH19 : (paper_count <= 10)),
  ((((0 + 4000 ) + 2000 ) + 850 ) = (scholarship (final_score) (class_score) (1) (is_western) (paper_count)))
.

Definition scholarship_amount_return_wit_10 :=
(
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre = 1)) (PreH2 : (class_score > 80)) (PreH3 : (is_western <> 1)) (PreH4 : (final_score > 85)) (PreH5 : (final_score <= 90)) (PreH6 : (class_score > 80)) (PreH7 : (final_score > 85)) (PreH8 : (paper_count > 0)) (PreH9 : (final_score > 80)) (PreH10 : (0 <= final_score)) (PreH11 : (final_score <= 100)) (PreH12 : (0 <= class_score)) (PreH13 : (class_score <= 100)) (PreH14 : (0 <= is_cadre)) (PreH15 : (is_cadre <= 1)) (PreH16 : (0 <= is_western)) (PreH17 : (is_western <= 1)) (PreH18 : (0 <= paper_count)) (PreH19 : (paper_count <= 10)),
  TT && emp 
|--
  “ ((((0 + 8000 ) + 4000 ) + 850 ) = (scholarship (final_score) (class_score) (is_cadre) (is_western) (paper_count))) ”
  &&  “ (0 <= (((0 + 8000 ) + 4000 ) + 850 )) ”
  &&  “ ((((0 + 8000 ) + 4000 ) + 850 ) <= 15850) ”
  &&  emp
) \/
(
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre = 1)) (PreH2 : (class_score > 80)) (PreH3 : (is_western <> 1)) (PreH4 : (final_score > 85)) (PreH5 : (final_score <= 90)) (PreH6 : (class_score > 80)) (PreH7 : (final_score > 85)) (PreH8 : (paper_count > 0)) (PreH9 : (final_score > 80)) (PreH10 : (0 <= final_score)) (PreH11 : (final_score <= 100)) (PreH12 : (0 <= class_score)) (PreH13 : (class_score <= 100)) (PreH14 : (0 <= is_cadre)) (PreH15 : (is_cadre <= 1)) (PreH16 : (0 <= is_western)) (PreH17 : (is_western <= 1)) (PreH18 : (0 <= paper_count)) (PreH19 : (paper_count <= 10)),
  TT && emp 
|--
  “ ((((0 + 8000 ) + 4000 ) + 850 ) = (scholarship (final_score) (class_score) (1) (is_western) (paper_count))) ”
  &&  emp
).

Definition scholarship_amount_return_wit_10_split_goal_1 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre = 1)) (PreH2 : (class_score > 80)) (PreH3 : (is_western <> 1)) (PreH4 : (final_score > 85)) (PreH5 : (final_score <= 90)) (PreH6 : (class_score > 80)) (PreH7 : (final_score > 85)) (PreH8 : (paper_count > 0)) (PreH9 : (final_score > 80)) (PreH10 : (0 <= final_score)) (PreH11 : (final_score <= 100)) (PreH12 : (0 <= class_score)) (PreH13 : (class_score <= 100)) (PreH14 : (0 <= is_cadre)) (PreH15 : (is_cadre <= 1)) (PreH16 : (0 <= is_western)) (PreH17 : (is_western <= 1)) (PreH18 : (0 <= paper_count)) (PreH19 : (paper_count <= 10)),
  ((((0 + 8000 ) + 4000 ) + 850 ) = (scholarship (final_score) (class_score) (1) (is_western) (paper_count)))
.

Definition scholarship_amount_return_wit_11 :=
(
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre = 1)) (PreH2 : (class_score > 80)) (PreH3 : (is_western <> 1)) (PreH4 : (final_score > 85)) (PreH5 : (final_score <= 90)) (PreH6 : (class_score > 80)) (PreH7 : (final_score > 85)) (PreH8 : (paper_count <= 0)) (PreH9 : (final_score > 80)) (PreH10 : (0 <= final_score)) (PreH11 : (final_score <= 100)) (PreH12 : (0 <= class_score)) (PreH13 : (class_score <= 100)) (PreH14 : (0 <= is_cadre)) (PreH15 : (is_cadre <= 1)) (PreH16 : (0 <= is_western)) (PreH17 : (is_western <= 1)) (PreH18 : (0 <= paper_count)) (PreH19 : (paper_count <= 10)),
  TT && emp 
|--
  “ (((0 + 4000 ) + 850 ) = (scholarship (final_score) (class_score) (is_cadre) (is_western) (paper_count))) ”
  &&  “ (0 <= ((0 + 4000 ) + 850 )) ”
  &&  “ (((0 + 4000 ) + 850 ) <= 15850) ”
  &&  emp
) \/
(
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre = 1)) (PreH2 : (class_score > 80)) (PreH3 : (is_western <> 1)) (PreH4 : (final_score > 85)) (PreH5 : (final_score <= 90)) (PreH6 : (class_score > 80)) (PreH7 : (final_score > 85)) (PreH8 : (paper_count <= 0)) (PreH9 : (final_score > 80)) (PreH10 : (0 <= final_score)) (PreH11 : (final_score <= 100)) (PreH12 : (0 <= class_score)) (PreH13 : (class_score <= 100)) (PreH14 : (0 <= is_cadre)) (PreH15 : (is_cadre <= 1)) (PreH16 : (0 <= is_western)) (PreH17 : (is_western <= 1)) (PreH18 : (0 <= paper_count)) (PreH19 : (paper_count <= 10)),
  TT && emp 
|--
  “ (((0 + 4000 ) + 850 ) = (scholarship (final_score) (class_score) (1) (is_western) (paper_count))) ”
  &&  emp
).

Definition scholarship_amount_return_wit_11_split_goal_1 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre = 1)) (PreH2 : (class_score > 80)) (PreH3 : (is_western <> 1)) (PreH4 : (final_score > 85)) (PreH5 : (final_score <= 90)) (PreH6 : (class_score > 80)) (PreH7 : (final_score > 85)) (PreH8 : (paper_count <= 0)) (PreH9 : (final_score > 80)) (PreH10 : (0 <= final_score)) (PreH11 : (final_score <= 100)) (PreH12 : (0 <= class_score)) (PreH13 : (class_score <= 100)) (PreH14 : (0 <= is_cadre)) (PreH15 : (is_cadre <= 1)) (PreH16 : (0 <= is_western)) (PreH17 : (is_western <= 1)) (PreH18 : (0 <= paper_count)) (PreH19 : (paper_count <= 10)),
  (((0 + 4000 ) + 850 ) = (scholarship (final_score) (class_score) (1) (is_western) (paper_count)))
.

Definition scholarship_amount_return_wit_12 :=
(
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score <= 80)) (PreH2 : (is_western <> 1)) (PreH3 : (final_score > 85)) (PreH4 : (final_score <= 90)) (PreH5 : (class_score <= 80)) (PreH6 : (final_score > 85)) (PreH7 : (paper_count <= 0)) (PreH8 : (final_score > 80)) (PreH9 : (0 <= final_score)) (PreH10 : (final_score <= 100)) (PreH11 : (0 <= class_score)) (PreH12 : (class_score <= 100)) (PreH13 : (0 <= is_cadre)) (PreH14 : (is_cadre <= 1)) (PreH15 : (0 <= is_western)) (PreH16 : (is_western <= 1)) (PreH17 : (0 <= paper_count)) (PreH18 : (paper_count <= 10)),
  TT && emp 
|--
  “ (0 = (scholarship (final_score) (class_score) (is_cadre) (is_western) (paper_count))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 15850) ”
  &&  emp
) \/
(
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score <= 80)) (PreH2 : (is_western <> 1)) (PreH3 : (final_score > 85)) (PreH4 : (final_score <= 90)) (PreH5 : (class_score <= 80)) (PreH6 : (final_score > 85)) (PreH7 : (paper_count <= 0)) (PreH8 : (final_score > 80)) (PreH9 : (0 <= final_score)) (PreH10 : (final_score <= 100)) (PreH11 : (0 <= class_score)) (PreH12 : (class_score <= 100)) (PreH13 : (0 <= is_cadre)) (PreH14 : (is_cadre <= 1)) (PreH15 : (0 <= is_western)) (PreH16 : (is_western <= 1)) (PreH17 : (0 <= paper_count)) (PreH18 : (paper_count <= 10)),
  TT && emp 
|--
  “ (0 = (scholarship (final_score) (class_score) (is_cadre) (is_western) (paper_count))) ”
  &&  emp
).

Definition scholarship_amount_return_wit_12_split_goal_1 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score <= 80)) (PreH2 : (is_western <> 1)) (PreH3 : (final_score > 85)) (PreH4 : (final_score <= 90)) (PreH5 : (class_score <= 80)) (PreH6 : (final_score > 85)) (PreH7 : (paper_count <= 0)) (PreH8 : (final_score > 80)) (PreH9 : (0 <= final_score)) (PreH10 : (final_score <= 100)) (PreH11 : (0 <= class_score)) (PreH12 : (class_score <= 100)) (PreH13 : (0 <= is_cadre)) (PreH14 : (is_cadre <= 1)) (PreH15 : (0 <= is_western)) (PreH16 : (is_western <= 1)) (PreH17 : (0 <= paper_count)) (PreH18 : (paper_count <= 10)),
  (0 = (scholarship (final_score) (class_score) (is_cadre) (is_western) (paper_count)))
.

Definition scholarship_amount_return_wit_13 :=
(
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score <= 80)) (PreH2 : (is_western <> 1)) (PreH3 : (final_score > 85)) (PreH4 : (final_score <= 90)) (PreH5 : (class_score <= 80)) (PreH6 : (final_score > 85)) (PreH7 : (paper_count > 0)) (PreH8 : (final_score > 80)) (PreH9 : (0 <= final_score)) (PreH10 : (final_score <= 100)) (PreH11 : (0 <= class_score)) (PreH12 : (class_score <= 100)) (PreH13 : (0 <= is_cadre)) (PreH14 : (is_cadre <= 1)) (PreH15 : (0 <= is_western)) (PreH16 : (is_western <= 1)) (PreH17 : (0 <= paper_count)) (PreH18 : (paper_count <= 10)),
  TT && emp 
|--
  “ ((0 + 8000 ) = (scholarship (final_score) (class_score) (is_cadre) (is_western) (paper_count))) ”
  &&  “ (0 <= (0 + 8000 )) ”
  &&  “ ((0 + 8000 ) <= 15850) ”
  &&  emp
) \/
(
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score <= 80)) (PreH2 : (is_western <> 1)) (PreH3 : (final_score > 85)) (PreH4 : (final_score <= 90)) (PreH5 : (class_score <= 80)) (PreH6 : (final_score > 85)) (PreH7 : (paper_count > 0)) (PreH8 : (final_score > 80)) (PreH9 : (0 <= final_score)) (PreH10 : (final_score <= 100)) (PreH11 : (0 <= class_score)) (PreH12 : (class_score <= 100)) (PreH13 : (0 <= is_cadre)) (PreH14 : (is_cadre <= 1)) (PreH15 : (0 <= is_western)) (PreH16 : (is_western <= 1)) (PreH17 : (0 <= paper_count)) (PreH18 : (paper_count <= 10)),
  TT && emp 
|--
  “ ((0 + 8000 ) = (scholarship (final_score) (class_score) (is_cadre) (is_western) (paper_count))) ”
  &&  emp
).

Definition scholarship_amount_return_wit_13_split_goal_1 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score <= 80)) (PreH2 : (is_western <> 1)) (PreH3 : (final_score > 85)) (PreH4 : (final_score <= 90)) (PreH5 : (class_score <= 80)) (PreH6 : (final_score > 85)) (PreH7 : (paper_count > 0)) (PreH8 : (final_score > 80)) (PreH9 : (0 <= final_score)) (PreH10 : (final_score <= 100)) (PreH11 : (0 <= class_score)) (PreH12 : (class_score <= 100)) (PreH13 : (0 <= is_cadre)) (PreH14 : (is_cadre <= 1)) (PreH15 : (0 <= is_western)) (PreH16 : (is_western <= 1)) (PreH17 : (0 <= paper_count)) (PreH18 : (paper_count <= 10)),
  ((0 + 8000 ) = (scholarship (final_score) (class_score) (is_cadre) (is_western) (paper_count)))
.

Definition scholarship_amount_return_wit_14 :=
(
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score <= 80)) (PreH2 : (is_western <> 1)) (PreH3 : (final_score > 85)) (PreH4 : (final_score > 90)) (PreH5 : (class_score <= 80)) (PreH6 : (final_score > 85)) (PreH7 : (paper_count <= 0)) (PreH8 : (final_score > 80)) (PreH9 : (0 <= final_score)) (PreH10 : (final_score <= 100)) (PreH11 : (0 <= class_score)) (PreH12 : (class_score <= 100)) (PreH13 : (0 <= is_cadre)) (PreH14 : (is_cadre <= 1)) (PreH15 : (0 <= is_western)) (PreH16 : (is_western <= 1)) (PreH17 : (0 <= paper_count)) (PreH18 : (paper_count <= 10)),
  TT && emp 
|--
  “ ((0 + 2000 ) = (scholarship (final_score) (class_score) (is_cadre) (is_western) (paper_count))) ”
  &&  “ (0 <= (0 + 2000 )) ”
  &&  “ ((0 + 2000 ) <= 15850) ”
  &&  emp
) \/
(
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score <= 80)) (PreH2 : (is_western <> 1)) (PreH3 : (final_score > 85)) (PreH4 : (final_score > 90)) (PreH5 : (class_score <= 80)) (PreH6 : (final_score > 85)) (PreH7 : (paper_count <= 0)) (PreH8 : (final_score > 80)) (PreH9 : (0 <= final_score)) (PreH10 : (final_score <= 100)) (PreH11 : (0 <= class_score)) (PreH12 : (class_score <= 100)) (PreH13 : (0 <= is_cadre)) (PreH14 : (is_cadre <= 1)) (PreH15 : (0 <= is_western)) (PreH16 : (is_western <= 1)) (PreH17 : (0 <= paper_count)) (PreH18 : (paper_count <= 10)),
  TT && emp 
|--
  “ ((0 + 2000 ) = (scholarship (final_score) (class_score) (is_cadre) (is_western) (paper_count))) ”
  &&  emp
).

Definition scholarship_amount_return_wit_14_split_goal_1 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score <= 80)) (PreH2 : (is_western <> 1)) (PreH3 : (final_score > 85)) (PreH4 : (final_score > 90)) (PreH5 : (class_score <= 80)) (PreH6 : (final_score > 85)) (PreH7 : (paper_count <= 0)) (PreH8 : (final_score > 80)) (PreH9 : (0 <= final_score)) (PreH10 : (final_score <= 100)) (PreH11 : (0 <= class_score)) (PreH12 : (class_score <= 100)) (PreH13 : (0 <= is_cadre)) (PreH14 : (is_cadre <= 1)) (PreH15 : (0 <= is_western)) (PreH16 : (is_western <= 1)) (PreH17 : (0 <= paper_count)) (PreH18 : (paper_count <= 10)),
  ((0 + 2000 ) = (scholarship (final_score) (class_score) (is_cadre) (is_western) (paper_count)))
.

Definition scholarship_amount_return_wit_15 :=
(
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score <= 80)) (PreH2 : (is_western <> 1)) (PreH3 : (final_score > 85)) (PreH4 : (final_score > 90)) (PreH5 : (class_score <= 80)) (PreH6 : (final_score > 85)) (PreH7 : (paper_count > 0)) (PreH8 : (final_score > 80)) (PreH9 : (0 <= final_score)) (PreH10 : (final_score <= 100)) (PreH11 : (0 <= class_score)) (PreH12 : (class_score <= 100)) (PreH13 : (0 <= is_cadre)) (PreH14 : (is_cadre <= 1)) (PreH15 : (0 <= is_western)) (PreH16 : (is_western <= 1)) (PreH17 : (0 <= paper_count)) (PreH18 : (paper_count <= 10)),
  TT && emp 
|--
  “ (((0 + 8000 ) + 2000 ) = (scholarship (final_score) (class_score) (is_cadre) (is_western) (paper_count))) ”
  &&  “ (0 <= ((0 + 8000 ) + 2000 )) ”
  &&  “ (((0 + 8000 ) + 2000 ) <= 15850) ”
  &&  emp
) \/
(
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score <= 80)) (PreH2 : (is_western <> 1)) (PreH3 : (final_score > 85)) (PreH4 : (final_score > 90)) (PreH5 : (class_score <= 80)) (PreH6 : (final_score > 85)) (PreH7 : (paper_count > 0)) (PreH8 : (final_score > 80)) (PreH9 : (0 <= final_score)) (PreH10 : (final_score <= 100)) (PreH11 : (0 <= class_score)) (PreH12 : (class_score <= 100)) (PreH13 : (0 <= is_cadre)) (PreH14 : (is_cadre <= 1)) (PreH15 : (0 <= is_western)) (PreH16 : (is_western <= 1)) (PreH17 : (0 <= paper_count)) (PreH18 : (paper_count <= 10)),
  TT && emp 
|--
  “ (((0 + 8000 ) + 2000 ) = (scholarship (final_score) (class_score) (is_cadre) (is_western) (paper_count))) ”
  &&  emp
).

Definition scholarship_amount_return_wit_15_split_goal_1 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score <= 80)) (PreH2 : (is_western <> 1)) (PreH3 : (final_score > 85)) (PreH4 : (final_score > 90)) (PreH5 : (class_score <= 80)) (PreH6 : (final_score > 85)) (PreH7 : (paper_count > 0)) (PreH8 : (final_score > 80)) (PreH9 : (0 <= final_score)) (PreH10 : (final_score <= 100)) (PreH11 : (0 <= class_score)) (PreH12 : (class_score <= 100)) (PreH13 : (0 <= is_cadre)) (PreH14 : (is_cadre <= 1)) (PreH15 : (0 <= is_western)) (PreH16 : (is_western <= 1)) (PreH17 : (0 <= paper_count)) (PreH18 : (paper_count <= 10)),
  (((0 + 8000 ) + 2000 ) = (scholarship (final_score) (class_score) (is_cadre) (is_western) (paper_count)))
.

Definition scholarship_amount_return_wit_16 :=
(
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score <= 80)) (PreH2 : (final_score <= 85)) (PreH3 : (final_score <= 90)) (PreH4 : (final_score <= 85)) (PreH5 : (paper_count <= 0)) (PreH6 : (final_score > 80)) (PreH7 : (0 <= final_score)) (PreH8 : (final_score <= 100)) (PreH9 : (0 <= class_score)) (PreH10 : (class_score <= 100)) (PreH11 : (0 <= is_cadre)) (PreH12 : (is_cadre <= 1)) (PreH13 : (0 <= is_western)) (PreH14 : (is_western <= 1)) (PreH15 : (0 <= paper_count)) (PreH16 : (paper_count <= 10)),
  TT && emp 
|--
  “ (0 = (scholarship (final_score) (class_score) (is_cadre) (is_western) (paper_count))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 15850) ”
  &&  emp
) \/
(
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score <= 80)) (PreH2 : (final_score <= 85)) (PreH3 : (final_score <= 90)) (PreH4 : (final_score <= 85)) (PreH5 : (paper_count <= 0)) (PreH6 : (final_score > 80)) (PreH7 : (0 <= final_score)) (PreH8 : (final_score <= 100)) (PreH9 : (0 <= class_score)) (PreH10 : (class_score <= 100)) (PreH11 : (0 <= is_cadre)) (PreH12 : (is_cadre <= 1)) (PreH13 : (0 <= is_western)) (PreH14 : (is_western <= 1)) (PreH15 : (0 <= paper_count)) (PreH16 : (paper_count <= 10)),
  TT && emp 
|--
  “ (0 = (scholarship (final_score) (class_score) (is_cadre) (is_western) (paper_count))) ”
  &&  emp
).

Definition scholarship_amount_return_wit_16_split_goal_1 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score <= 80)) (PreH2 : (final_score <= 85)) (PreH3 : (final_score <= 90)) (PreH4 : (final_score <= 85)) (PreH5 : (paper_count <= 0)) (PreH6 : (final_score > 80)) (PreH7 : (0 <= final_score)) (PreH8 : (final_score <= 100)) (PreH9 : (0 <= class_score)) (PreH10 : (class_score <= 100)) (PreH11 : (0 <= is_cadre)) (PreH12 : (is_cadre <= 1)) (PreH13 : (0 <= is_western)) (PreH14 : (is_western <= 1)) (PreH15 : (0 <= paper_count)) (PreH16 : (paper_count <= 10)),
  (0 = (scholarship (final_score) (class_score) (is_cadre) (is_western) (paper_count)))
.

Definition scholarship_amount_return_wit_17 :=
(
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score <= 80)) (PreH2 : (final_score <= 85)) (PreH3 : (final_score <= 90)) (PreH4 : (final_score <= 85)) (PreH5 : (final_score <= 80)) (PreH6 : (0 <= final_score)) (PreH7 : (final_score <= 100)) (PreH8 : (0 <= class_score)) (PreH9 : (class_score <= 100)) (PreH10 : (0 <= is_cadre)) (PreH11 : (is_cadre <= 1)) (PreH12 : (0 <= is_western)) (PreH13 : (is_western <= 1)) (PreH14 : (0 <= paper_count)) (PreH15 : (paper_count <= 10)),
  TT && emp 
|--
  “ (0 = (scholarship (final_score) (class_score) (is_cadre) (is_western) (paper_count))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 15850) ”
  &&  emp
) \/
(
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score <= 80)) (PreH2 : (final_score <= 85)) (PreH3 : (final_score <= 90)) (PreH4 : (final_score <= 85)) (PreH5 : (final_score <= 80)) (PreH6 : (0 <= final_score)) (PreH7 : (final_score <= 100)) (PreH8 : (0 <= class_score)) (PreH9 : (class_score <= 100)) (PreH10 : (0 <= is_cadre)) (PreH11 : (is_cadre <= 1)) (PreH12 : (0 <= is_western)) (PreH13 : (is_western <= 1)) (PreH14 : (0 <= paper_count)) (PreH15 : (paper_count <= 10)),
  TT && emp 
|--
  “ (0 = (scholarship (final_score) (class_score) (is_cadre) (is_western) (paper_count))) ”
  &&  emp
).

Definition scholarship_amount_return_wit_17_split_goal_1 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score <= 80)) (PreH2 : (final_score <= 85)) (PreH3 : (final_score <= 90)) (PreH4 : (final_score <= 85)) (PreH5 : (final_score <= 80)) (PreH6 : (0 <= final_score)) (PreH7 : (final_score <= 100)) (PreH8 : (0 <= class_score)) (PreH9 : (class_score <= 100)) (PreH10 : (0 <= is_cadre)) (PreH11 : (is_cadre <= 1)) (PreH12 : (0 <= is_western)) (PreH13 : (is_western <= 1)) (PreH14 : (0 <= paper_count)) (PreH15 : (paper_count <= 10)),
  (0 = (scholarship (final_score) (class_score) (is_cadre) (is_western) (paper_count)))
.

Definition scholarship_amount_return_wit_18 :=
(
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score <= 80)) (PreH2 : (final_score <= 85)) (PreH3 : (final_score <= 90)) (PreH4 : (final_score <= 85)) (PreH5 : (paper_count > 0)) (PreH6 : (final_score > 80)) (PreH7 : (0 <= final_score)) (PreH8 : (final_score <= 100)) (PreH9 : (0 <= class_score)) (PreH10 : (class_score <= 100)) (PreH11 : (0 <= is_cadre)) (PreH12 : (is_cadre <= 1)) (PreH13 : (0 <= is_western)) (PreH14 : (is_western <= 1)) (PreH15 : (0 <= paper_count)) (PreH16 : (paper_count <= 10)),
  TT && emp 
|--
  “ ((0 + 8000 ) = (scholarship (final_score) (class_score) (is_cadre) (is_western) (paper_count))) ”
  &&  “ (0 <= (0 + 8000 )) ”
  &&  “ ((0 + 8000 ) <= 15850) ”
  &&  emp
) \/
(
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score <= 80)) (PreH2 : (final_score <= 85)) (PreH3 : (final_score <= 90)) (PreH4 : (final_score <= 85)) (PreH5 : (paper_count > 0)) (PreH6 : (final_score > 80)) (PreH7 : (0 <= final_score)) (PreH8 : (final_score <= 100)) (PreH9 : (0 <= class_score)) (PreH10 : (class_score <= 100)) (PreH11 : (0 <= is_cadre)) (PreH12 : (is_cadre <= 1)) (PreH13 : (0 <= is_western)) (PreH14 : (is_western <= 1)) (PreH15 : (0 <= paper_count)) (PreH16 : (paper_count <= 10)),
  TT && emp 
|--
  “ ((0 + 8000 ) = (scholarship (final_score) (class_score) (is_cadre) (is_western) (paper_count))) ”
  &&  emp
).

Definition scholarship_amount_return_wit_18_split_goal_1 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score <= 80)) (PreH2 : (final_score <= 85)) (PreH3 : (final_score <= 90)) (PreH4 : (final_score <= 85)) (PreH5 : (paper_count > 0)) (PreH6 : (final_score > 80)) (PreH7 : (0 <= final_score)) (PreH8 : (final_score <= 100)) (PreH9 : (0 <= class_score)) (PreH10 : (class_score <= 100)) (PreH11 : (0 <= is_cadre)) (PreH12 : (is_cadre <= 1)) (PreH13 : (0 <= is_western)) (PreH14 : (is_western <= 1)) (PreH15 : (0 <= paper_count)) (PreH16 : (paper_count <= 10)),
  ((0 + 8000 ) = (scholarship (final_score) (class_score) (is_cadre) (is_western) (paper_count)))
.

Definition scholarship_amount_return_wit_19 :=
(
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score <= 80)) (PreH2 : (is_western = 1)) (PreH3 : (final_score > 85)) (PreH4 : (final_score <= 90)) (PreH5 : (class_score <= 80)) (PreH6 : (final_score > 85)) (PreH7 : (paper_count <= 0)) (PreH8 : (final_score > 80)) (PreH9 : (0 <= final_score)) (PreH10 : (final_score <= 100)) (PreH11 : (0 <= class_score)) (PreH12 : (class_score <= 100)) (PreH13 : (0 <= is_cadre)) (PreH14 : (is_cadre <= 1)) (PreH15 : (0 <= is_western)) (PreH16 : (is_western <= 1)) (PreH17 : (0 <= paper_count)) (PreH18 : (paper_count <= 10)),
  TT && emp 
|--
  “ ((0 + 1000 ) = (scholarship (final_score) (class_score) (is_cadre) (is_western) (paper_count))) ”
  &&  “ (0 <= (0 + 1000 )) ”
  &&  “ ((0 + 1000 ) <= 15850) ”
  &&  emp
) \/
(
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score <= 80)) (PreH2 : (is_western = 1)) (PreH3 : (final_score > 85)) (PreH4 : (final_score <= 90)) (PreH5 : (class_score <= 80)) (PreH6 : (final_score > 85)) (PreH7 : (paper_count <= 0)) (PreH8 : (final_score > 80)) (PreH9 : (0 <= final_score)) (PreH10 : (final_score <= 100)) (PreH11 : (0 <= class_score)) (PreH12 : (class_score <= 100)) (PreH13 : (0 <= is_cadre)) (PreH14 : (is_cadre <= 1)) (PreH15 : (0 <= is_western)) (PreH16 : (is_western <= 1)) (PreH17 : (0 <= paper_count)) (PreH18 : (paper_count <= 10)),
  TT && emp 
|--
  “ ((0 + 1000 ) = (scholarship (final_score) (class_score) (is_cadre) (1) (paper_count))) ”
  &&  emp
).

Definition scholarship_amount_return_wit_19_split_goal_1 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score <= 80)) (PreH2 : (is_western = 1)) (PreH3 : (final_score > 85)) (PreH4 : (final_score <= 90)) (PreH5 : (class_score <= 80)) (PreH6 : (final_score > 85)) (PreH7 : (paper_count <= 0)) (PreH8 : (final_score > 80)) (PreH9 : (0 <= final_score)) (PreH10 : (final_score <= 100)) (PreH11 : (0 <= class_score)) (PreH12 : (class_score <= 100)) (PreH13 : (0 <= is_cadre)) (PreH14 : (is_cadre <= 1)) (PreH15 : (0 <= is_western)) (PreH16 : (is_western <= 1)) (PreH17 : (0 <= paper_count)) (PreH18 : (paper_count <= 10)),
  ((0 + 1000 ) = (scholarship (final_score) (class_score) (is_cadre) (1) (paper_count)))
.

Definition scholarship_amount_return_wit_20 :=
(
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score <= 80)) (PreH2 : (is_western = 1)) (PreH3 : (final_score > 85)) (PreH4 : (final_score <= 90)) (PreH5 : (class_score <= 80)) (PreH6 : (final_score > 85)) (PreH7 : (paper_count > 0)) (PreH8 : (final_score > 80)) (PreH9 : (0 <= final_score)) (PreH10 : (final_score <= 100)) (PreH11 : (0 <= class_score)) (PreH12 : (class_score <= 100)) (PreH13 : (0 <= is_cadre)) (PreH14 : (is_cadre <= 1)) (PreH15 : (0 <= is_western)) (PreH16 : (is_western <= 1)) (PreH17 : (0 <= paper_count)) (PreH18 : (paper_count <= 10)),
  TT && emp 
|--
  “ (((0 + 8000 ) + 1000 ) = (scholarship (final_score) (class_score) (is_cadre) (is_western) (paper_count))) ”
  &&  “ (0 <= ((0 + 8000 ) + 1000 )) ”
  &&  “ (((0 + 8000 ) + 1000 ) <= 15850) ”
  &&  emp
) \/
(
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score <= 80)) (PreH2 : (is_western = 1)) (PreH3 : (final_score > 85)) (PreH4 : (final_score <= 90)) (PreH5 : (class_score <= 80)) (PreH6 : (final_score > 85)) (PreH7 : (paper_count > 0)) (PreH8 : (final_score > 80)) (PreH9 : (0 <= final_score)) (PreH10 : (final_score <= 100)) (PreH11 : (0 <= class_score)) (PreH12 : (class_score <= 100)) (PreH13 : (0 <= is_cadre)) (PreH14 : (is_cadre <= 1)) (PreH15 : (0 <= is_western)) (PreH16 : (is_western <= 1)) (PreH17 : (0 <= paper_count)) (PreH18 : (paper_count <= 10)),
  TT && emp 
|--
  “ (((0 + 8000 ) + 1000 ) = (scholarship (final_score) (class_score) (is_cadre) (1) (paper_count))) ”
  &&  emp
).

Definition scholarship_amount_return_wit_20_split_goal_1 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score <= 80)) (PreH2 : (is_western = 1)) (PreH3 : (final_score > 85)) (PreH4 : (final_score <= 90)) (PreH5 : (class_score <= 80)) (PreH6 : (final_score > 85)) (PreH7 : (paper_count > 0)) (PreH8 : (final_score > 80)) (PreH9 : (0 <= final_score)) (PreH10 : (final_score <= 100)) (PreH11 : (0 <= class_score)) (PreH12 : (class_score <= 100)) (PreH13 : (0 <= is_cadre)) (PreH14 : (is_cadre <= 1)) (PreH15 : (0 <= is_western)) (PreH16 : (is_western <= 1)) (PreH17 : (0 <= paper_count)) (PreH18 : (paper_count <= 10)),
  (((0 + 8000 ) + 1000 ) = (scholarship (final_score) (class_score) (is_cadre) (1) (paper_count)))
.

Definition scholarship_amount_return_wit_21 :=
(
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score <= 80)) (PreH2 : (is_western = 1)) (PreH3 : (final_score > 85)) (PreH4 : (final_score > 90)) (PreH5 : (class_score <= 80)) (PreH6 : (final_score > 85)) (PreH7 : (paper_count <= 0)) (PreH8 : (final_score > 80)) (PreH9 : (0 <= final_score)) (PreH10 : (final_score <= 100)) (PreH11 : (0 <= class_score)) (PreH12 : (class_score <= 100)) (PreH13 : (0 <= is_cadre)) (PreH14 : (is_cadre <= 1)) (PreH15 : (0 <= is_western)) (PreH16 : (is_western <= 1)) (PreH17 : (0 <= paper_count)) (PreH18 : (paper_count <= 10)),
  TT && emp 
|--
  “ (((0 + 2000 ) + 1000 ) = (scholarship (final_score) (class_score) (is_cadre) (is_western) (paper_count))) ”
  &&  “ (0 <= ((0 + 2000 ) + 1000 )) ”
  &&  “ (((0 + 2000 ) + 1000 ) <= 15850) ”
  &&  emp
) \/
(
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score <= 80)) (PreH2 : (is_western = 1)) (PreH3 : (final_score > 85)) (PreH4 : (final_score > 90)) (PreH5 : (class_score <= 80)) (PreH6 : (final_score > 85)) (PreH7 : (paper_count <= 0)) (PreH8 : (final_score > 80)) (PreH9 : (0 <= final_score)) (PreH10 : (final_score <= 100)) (PreH11 : (0 <= class_score)) (PreH12 : (class_score <= 100)) (PreH13 : (0 <= is_cadre)) (PreH14 : (is_cadre <= 1)) (PreH15 : (0 <= is_western)) (PreH16 : (is_western <= 1)) (PreH17 : (0 <= paper_count)) (PreH18 : (paper_count <= 10)),
  TT && emp 
|--
  “ (((0 + 2000 ) + 1000 ) = (scholarship (final_score) (class_score) (is_cadre) (1) (paper_count))) ”
  &&  emp
).

Definition scholarship_amount_return_wit_21_split_goal_1 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score <= 80)) (PreH2 : (is_western = 1)) (PreH3 : (final_score > 85)) (PreH4 : (final_score > 90)) (PreH5 : (class_score <= 80)) (PreH6 : (final_score > 85)) (PreH7 : (paper_count <= 0)) (PreH8 : (final_score > 80)) (PreH9 : (0 <= final_score)) (PreH10 : (final_score <= 100)) (PreH11 : (0 <= class_score)) (PreH12 : (class_score <= 100)) (PreH13 : (0 <= is_cadre)) (PreH14 : (is_cadre <= 1)) (PreH15 : (0 <= is_western)) (PreH16 : (is_western <= 1)) (PreH17 : (0 <= paper_count)) (PreH18 : (paper_count <= 10)),
  (((0 + 2000 ) + 1000 ) = (scholarship (final_score) (class_score) (is_cadre) (1) (paper_count)))
.

Definition scholarship_amount_return_wit_22 :=
(
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score <= 80)) (PreH2 : (is_western = 1)) (PreH3 : (final_score > 85)) (PreH4 : (final_score > 90)) (PreH5 : (class_score <= 80)) (PreH6 : (final_score > 85)) (PreH7 : (paper_count > 0)) (PreH8 : (final_score > 80)) (PreH9 : (0 <= final_score)) (PreH10 : (final_score <= 100)) (PreH11 : (0 <= class_score)) (PreH12 : (class_score <= 100)) (PreH13 : (0 <= is_cadre)) (PreH14 : (is_cadre <= 1)) (PreH15 : (0 <= is_western)) (PreH16 : (is_western <= 1)) (PreH17 : (0 <= paper_count)) (PreH18 : (paper_count <= 10)),
  TT && emp 
|--
  “ ((((0 + 8000 ) + 2000 ) + 1000 ) = (scholarship (final_score) (class_score) (is_cadre) (is_western) (paper_count))) ”
  &&  “ (0 <= (((0 + 8000 ) + 2000 ) + 1000 )) ”
  &&  “ ((((0 + 8000 ) + 2000 ) + 1000 ) <= 15850) ”
  &&  emp
) \/
(
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score <= 80)) (PreH2 : (is_western = 1)) (PreH3 : (final_score > 85)) (PreH4 : (final_score > 90)) (PreH5 : (class_score <= 80)) (PreH6 : (final_score > 85)) (PreH7 : (paper_count > 0)) (PreH8 : (final_score > 80)) (PreH9 : (0 <= final_score)) (PreH10 : (final_score <= 100)) (PreH11 : (0 <= class_score)) (PreH12 : (class_score <= 100)) (PreH13 : (0 <= is_cadre)) (PreH14 : (is_cadre <= 1)) (PreH15 : (0 <= is_western)) (PreH16 : (is_western <= 1)) (PreH17 : (0 <= paper_count)) (PreH18 : (paper_count <= 10)),
  TT && emp 
|--
  “ ((((0 + 8000 ) + 2000 ) + 1000 ) = (scholarship (final_score) (class_score) (is_cadre) (1) (paper_count))) ”
  &&  emp
).

Definition scholarship_amount_return_wit_22_split_goal_1 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (class_score <= 80)) (PreH2 : (is_western = 1)) (PreH3 : (final_score > 85)) (PreH4 : (final_score > 90)) (PreH5 : (class_score <= 80)) (PreH6 : (final_score > 85)) (PreH7 : (paper_count > 0)) (PreH8 : (final_score > 80)) (PreH9 : (0 <= final_score)) (PreH10 : (final_score <= 100)) (PreH11 : (0 <= class_score)) (PreH12 : (class_score <= 100)) (PreH13 : (0 <= is_cadre)) (PreH14 : (is_cadre <= 1)) (PreH15 : (0 <= is_western)) (PreH16 : (is_western <= 1)) (PreH17 : (0 <= paper_count)) (PreH18 : (paper_count <= 10)),
  ((((0 + 8000 ) + 2000 ) + 1000 ) = (scholarship (final_score) (class_score) (is_cadre) (1) (paper_count)))
.

Definition scholarship_amount_return_wit_23 :=
(
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre <> 1)) (PreH2 : (class_score > 80)) (PreH3 : (is_western = 1)) (PreH4 : (final_score > 85)) (PreH5 : (final_score > 90)) (PreH6 : (class_score > 80)) (PreH7 : (final_score > 85)) (PreH8 : (paper_count > 0)) (PreH9 : (final_score > 80)) (PreH10 : (0 <= final_score)) (PreH11 : (final_score <= 100)) (PreH12 : (0 <= class_score)) (PreH13 : (class_score <= 100)) (PreH14 : (0 <= is_cadre)) (PreH15 : (is_cadre <= 1)) (PreH16 : (0 <= is_western)) (PreH17 : (is_western <= 1)) (PreH18 : (0 <= paper_count)) (PreH19 : (paper_count <= 10)),
  TT && emp 
|--
  “ (((((0 + 8000 ) + 4000 ) + 2000 ) + 1000 ) = (scholarship (final_score) (class_score) (is_cadre) (is_western) (paper_count))) ”
  &&  “ (0 <= ((((0 + 8000 ) + 4000 ) + 2000 ) + 1000 )) ”
  &&  “ (((((0 + 8000 ) + 4000 ) + 2000 ) + 1000 ) <= 15850) ”
  &&  emp
) \/
(
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre <> 1)) (PreH2 : (class_score > 80)) (PreH3 : (is_western = 1)) (PreH4 : (final_score > 85)) (PreH5 : (final_score > 90)) (PreH6 : (class_score > 80)) (PreH7 : (final_score > 85)) (PreH8 : (paper_count > 0)) (PreH9 : (final_score > 80)) (PreH10 : (0 <= final_score)) (PreH11 : (final_score <= 100)) (PreH12 : (0 <= class_score)) (PreH13 : (class_score <= 100)) (PreH14 : (0 <= is_cadre)) (PreH15 : (is_cadre <= 1)) (PreH16 : (0 <= is_western)) (PreH17 : (is_western <= 1)) (PreH18 : (0 <= paper_count)) (PreH19 : (paper_count <= 10)),
  TT && emp 
|--
  “ (((((0 + 8000 ) + 4000 ) + 2000 ) + 1000 ) = (scholarship (final_score) (class_score) (is_cadre) (1) (paper_count))) ”
  &&  emp
).

Definition scholarship_amount_return_wit_23_split_goal_1 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre <> 1)) (PreH2 : (class_score > 80)) (PreH3 : (is_western = 1)) (PreH4 : (final_score > 85)) (PreH5 : (final_score > 90)) (PreH6 : (class_score > 80)) (PreH7 : (final_score > 85)) (PreH8 : (paper_count > 0)) (PreH9 : (final_score > 80)) (PreH10 : (0 <= final_score)) (PreH11 : (final_score <= 100)) (PreH12 : (0 <= class_score)) (PreH13 : (class_score <= 100)) (PreH14 : (0 <= is_cadre)) (PreH15 : (is_cadre <= 1)) (PreH16 : (0 <= is_western)) (PreH17 : (is_western <= 1)) (PreH18 : (0 <= paper_count)) (PreH19 : (paper_count <= 10)),
  (((((0 + 8000 ) + 4000 ) + 2000 ) + 1000 ) = (scholarship (final_score) (class_score) (is_cadre) (1) (paper_count)))
.

Definition scholarship_amount_return_wit_24 :=
(
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre <> 1)) (PreH2 : (class_score > 80)) (PreH3 : (is_western = 1)) (PreH4 : (final_score > 85)) (PreH5 : (final_score > 90)) (PreH6 : (class_score > 80)) (PreH7 : (final_score > 85)) (PreH8 : (paper_count <= 0)) (PreH9 : (final_score > 80)) (PreH10 : (0 <= final_score)) (PreH11 : (final_score <= 100)) (PreH12 : (0 <= class_score)) (PreH13 : (class_score <= 100)) (PreH14 : (0 <= is_cadre)) (PreH15 : (is_cadre <= 1)) (PreH16 : (0 <= is_western)) (PreH17 : (is_western <= 1)) (PreH18 : (0 <= paper_count)) (PreH19 : (paper_count <= 10)),
  TT && emp 
|--
  “ ((((0 + 4000 ) + 2000 ) + 1000 ) = (scholarship (final_score) (class_score) (is_cadre) (is_western) (paper_count))) ”
  &&  “ (0 <= (((0 + 4000 ) + 2000 ) + 1000 )) ”
  &&  “ ((((0 + 4000 ) + 2000 ) + 1000 ) <= 15850) ”
  &&  emp
) \/
(
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre <> 1)) (PreH2 : (class_score > 80)) (PreH3 : (is_western = 1)) (PreH4 : (final_score > 85)) (PreH5 : (final_score > 90)) (PreH6 : (class_score > 80)) (PreH7 : (final_score > 85)) (PreH8 : (paper_count <= 0)) (PreH9 : (final_score > 80)) (PreH10 : (0 <= final_score)) (PreH11 : (final_score <= 100)) (PreH12 : (0 <= class_score)) (PreH13 : (class_score <= 100)) (PreH14 : (0 <= is_cadre)) (PreH15 : (is_cadre <= 1)) (PreH16 : (0 <= is_western)) (PreH17 : (is_western <= 1)) (PreH18 : (0 <= paper_count)) (PreH19 : (paper_count <= 10)),
  TT && emp 
|--
  “ ((((0 + 4000 ) + 2000 ) + 1000 ) = (scholarship (final_score) (class_score) (is_cadre) (1) (paper_count))) ”
  &&  emp
).

Definition scholarship_amount_return_wit_24_split_goal_1 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre <> 1)) (PreH2 : (class_score > 80)) (PreH3 : (is_western = 1)) (PreH4 : (final_score > 85)) (PreH5 : (final_score > 90)) (PreH6 : (class_score > 80)) (PreH7 : (final_score > 85)) (PreH8 : (paper_count <= 0)) (PreH9 : (final_score > 80)) (PreH10 : (0 <= final_score)) (PreH11 : (final_score <= 100)) (PreH12 : (0 <= class_score)) (PreH13 : (class_score <= 100)) (PreH14 : (0 <= is_cadre)) (PreH15 : (is_cadre <= 1)) (PreH16 : (0 <= is_western)) (PreH17 : (is_western <= 1)) (PreH18 : (0 <= paper_count)) (PreH19 : (paper_count <= 10)),
  ((((0 + 4000 ) + 2000 ) + 1000 ) = (scholarship (final_score) (class_score) (is_cadre) (1) (paper_count)))
.

Definition scholarship_amount_return_wit_25 :=
(
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre <> 1)) (PreH2 : (class_score > 80)) (PreH3 : (is_western = 1)) (PreH4 : (final_score > 85)) (PreH5 : (final_score <= 90)) (PreH6 : (class_score > 80)) (PreH7 : (final_score > 85)) (PreH8 : (paper_count > 0)) (PreH9 : (final_score > 80)) (PreH10 : (0 <= final_score)) (PreH11 : (final_score <= 100)) (PreH12 : (0 <= class_score)) (PreH13 : (class_score <= 100)) (PreH14 : (0 <= is_cadre)) (PreH15 : (is_cadre <= 1)) (PreH16 : (0 <= is_western)) (PreH17 : (is_western <= 1)) (PreH18 : (0 <= paper_count)) (PreH19 : (paper_count <= 10)),
  TT && emp 
|--
  “ ((((0 + 8000 ) + 4000 ) + 1000 ) = (scholarship (final_score) (class_score) (is_cadre) (is_western) (paper_count))) ”
  &&  “ (0 <= (((0 + 8000 ) + 4000 ) + 1000 )) ”
  &&  “ ((((0 + 8000 ) + 4000 ) + 1000 ) <= 15850) ”
  &&  emp
) \/
(
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre <> 1)) (PreH2 : (class_score > 80)) (PreH3 : (is_western = 1)) (PreH4 : (final_score > 85)) (PreH5 : (final_score <= 90)) (PreH6 : (class_score > 80)) (PreH7 : (final_score > 85)) (PreH8 : (paper_count > 0)) (PreH9 : (final_score > 80)) (PreH10 : (0 <= final_score)) (PreH11 : (final_score <= 100)) (PreH12 : (0 <= class_score)) (PreH13 : (class_score <= 100)) (PreH14 : (0 <= is_cadre)) (PreH15 : (is_cadre <= 1)) (PreH16 : (0 <= is_western)) (PreH17 : (is_western <= 1)) (PreH18 : (0 <= paper_count)) (PreH19 : (paper_count <= 10)),
  TT && emp 
|--
  “ ((((0 + 8000 ) + 4000 ) + 1000 ) = (scholarship (final_score) (class_score) (is_cadre) (1) (paper_count))) ”
  &&  emp
).

Definition scholarship_amount_return_wit_25_split_goal_1 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre <> 1)) (PreH2 : (class_score > 80)) (PreH3 : (is_western = 1)) (PreH4 : (final_score > 85)) (PreH5 : (final_score <= 90)) (PreH6 : (class_score > 80)) (PreH7 : (final_score > 85)) (PreH8 : (paper_count > 0)) (PreH9 : (final_score > 80)) (PreH10 : (0 <= final_score)) (PreH11 : (final_score <= 100)) (PreH12 : (0 <= class_score)) (PreH13 : (class_score <= 100)) (PreH14 : (0 <= is_cadre)) (PreH15 : (is_cadre <= 1)) (PreH16 : (0 <= is_western)) (PreH17 : (is_western <= 1)) (PreH18 : (0 <= paper_count)) (PreH19 : (paper_count <= 10)),
  ((((0 + 8000 ) + 4000 ) + 1000 ) = (scholarship (final_score) (class_score) (is_cadre) (1) (paper_count)))
.

Definition scholarship_amount_return_wit_26 :=
(
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre <> 1)) (PreH2 : (class_score > 80)) (PreH3 : (is_western = 1)) (PreH4 : (final_score > 85)) (PreH5 : (final_score <= 90)) (PreH6 : (class_score > 80)) (PreH7 : (final_score > 85)) (PreH8 : (paper_count <= 0)) (PreH9 : (final_score > 80)) (PreH10 : (0 <= final_score)) (PreH11 : (final_score <= 100)) (PreH12 : (0 <= class_score)) (PreH13 : (class_score <= 100)) (PreH14 : (0 <= is_cadre)) (PreH15 : (is_cadre <= 1)) (PreH16 : (0 <= is_western)) (PreH17 : (is_western <= 1)) (PreH18 : (0 <= paper_count)) (PreH19 : (paper_count <= 10)),
  TT && emp 
|--
  “ (((0 + 4000 ) + 1000 ) = (scholarship (final_score) (class_score) (is_cadre) (is_western) (paper_count))) ”
  &&  “ (0 <= ((0 + 4000 ) + 1000 )) ”
  &&  “ (((0 + 4000 ) + 1000 ) <= 15850) ”
  &&  emp
) \/
(
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre <> 1)) (PreH2 : (class_score > 80)) (PreH3 : (is_western = 1)) (PreH4 : (final_score > 85)) (PreH5 : (final_score <= 90)) (PreH6 : (class_score > 80)) (PreH7 : (final_score > 85)) (PreH8 : (paper_count <= 0)) (PreH9 : (final_score > 80)) (PreH10 : (0 <= final_score)) (PreH11 : (final_score <= 100)) (PreH12 : (0 <= class_score)) (PreH13 : (class_score <= 100)) (PreH14 : (0 <= is_cadre)) (PreH15 : (is_cadre <= 1)) (PreH16 : (0 <= is_western)) (PreH17 : (is_western <= 1)) (PreH18 : (0 <= paper_count)) (PreH19 : (paper_count <= 10)),
  TT && emp 
|--
  “ (((0 + 4000 ) + 1000 ) = (scholarship (final_score) (class_score) (is_cadre) (1) (paper_count))) ”
  &&  emp
).

Definition scholarship_amount_return_wit_26_split_goal_1 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre <> 1)) (PreH2 : (class_score > 80)) (PreH3 : (is_western = 1)) (PreH4 : (final_score > 85)) (PreH5 : (final_score <= 90)) (PreH6 : (class_score > 80)) (PreH7 : (final_score > 85)) (PreH8 : (paper_count <= 0)) (PreH9 : (final_score > 80)) (PreH10 : (0 <= final_score)) (PreH11 : (final_score <= 100)) (PreH12 : (0 <= class_score)) (PreH13 : (class_score <= 100)) (PreH14 : (0 <= is_cadre)) (PreH15 : (is_cadre <= 1)) (PreH16 : (0 <= is_western)) (PreH17 : (is_western <= 1)) (PreH18 : (0 <= paper_count)) (PreH19 : (paper_count <= 10)),
  (((0 + 4000 ) + 1000 ) = (scholarship (final_score) (class_score) (is_cadre) (1) (paper_count)))
.

Definition scholarship_amount_return_wit_27 :=
(
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre <> 1)) (PreH2 : (class_score > 80)) (PreH3 : (final_score <= 85)) (PreH4 : (final_score <= 90)) (PreH5 : (final_score <= 85)) (PreH6 : (paper_count > 0)) (PreH7 : (final_score > 80)) (PreH8 : (0 <= final_score)) (PreH9 : (final_score <= 100)) (PreH10 : (0 <= class_score)) (PreH11 : (class_score <= 100)) (PreH12 : (0 <= is_cadre)) (PreH13 : (is_cadre <= 1)) (PreH14 : (0 <= is_western)) (PreH15 : (is_western <= 1)) (PreH16 : (0 <= paper_count)) (PreH17 : (paper_count <= 10)),
  TT && emp 
|--
  “ ((0 + 8000 ) = (scholarship (final_score) (class_score) (is_cadre) (is_western) (paper_count))) ”
  &&  “ (0 <= (0 + 8000 )) ”
  &&  “ ((0 + 8000 ) <= 15850) ”
  &&  emp
) \/
(
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre <> 1)) (PreH2 : (class_score > 80)) (PreH3 : (final_score <= 85)) (PreH4 : (final_score <= 90)) (PreH5 : (final_score <= 85)) (PreH6 : (paper_count > 0)) (PreH7 : (final_score > 80)) (PreH8 : (0 <= final_score)) (PreH9 : (final_score <= 100)) (PreH10 : (0 <= class_score)) (PreH11 : (class_score <= 100)) (PreH12 : (0 <= is_cadre)) (PreH13 : (is_cadre <= 1)) (PreH14 : (0 <= is_western)) (PreH15 : (is_western <= 1)) (PreH16 : (0 <= paper_count)) (PreH17 : (paper_count <= 10)),
  TT && emp 
|--
  “ ((0 + 8000 ) = (scholarship (final_score) (class_score) (is_cadre) (is_western) (paper_count))) ”
  &&  emp
).

Definition scholarship_amount_return_wit_27_split_goal_1 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre <> 1)) (PreH2 : (class_score > 80)) (PreH3 : (final_score <= 85)) (PreH4 : (final_score <= 90)) (PreH5 : (final_score <= 85)) (PreH6 : (paper_count > 0)) (PreH7 : (final_score > 80)) (PreH8 : (0 <= final_score)) (PreH9 : (final_score <= 100)) (PreH10 : (0 <= class_score)) (PreH11 : (class_score <= 100)) (PreH12 : (0 <= is_cadre)) (PreH13 : (is_cadre <= 1)) (PreH14 : (0 <= is_western)) (PreH15 : (is_western <= 1)) (PreH16 : (0 <= paper_count)) (PreH17 : (paper_count <= 10)),
  ((0 + 8000 ) = (scholarship (final_score) (class_score) (is_cadre) (is_western) (paper_count)))
.

Definition scholarship_amount_return_wit_28 :=
(
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre <> 1)) (PreH2 : (class_score > 80)) (PreH3 : (final_score <= 85)) (PreH4 : (final_score <= 90)) (PreH5 : (final_score <= 85)) (PreH6 : (final_score <= 80)) (PreH7 : (0 <= final_score)) (PreH8 : (final_score <= 100)) (PreH9 : (0 <= class_score)) (PreH10 : (class_score <= 100)) (PreH11 : (0 <= is_cadre)) (PreH12 : (is_cadre <= 1)) (PreH13 : (0 <= is_western)) (PreH14 : (is_western <= 1)) (PreH15 : (0 <= paper_count)) (PreH16 : (paper_count <= 10)),
  TT && emp 
|--
  “ (0 = (scholarship (final_score) (class_score) (is_cadre) (is_western) (paper_count))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 15850) ”
  &&  emp
) \/
(
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre <> 1)) (PreH2 : (class_score > 80)) (PreH3 : (final_score <= 85)) (PreH4 : (final_score <= 90)) (PreH5 : (final_score <= 85)) (PreH6 : (final_score <= 80)) (PreH7 : (0 <= final_score)) (PreH8 : (final_score <= 100)) (PreH9 : (0 <= class_score)) (PreH10 : (class_score <= 100)) (PreH11 : (0 <= is_cadre)) (PreH12 : (is_cadre <= 1)) (PreH13 : (0 <= is_western)) (PreH14 : (is_western <= 1)) (PreH15 : (0 <= paper_count)) (PreH16 : (paper_count <= 10)),
  TT && emp 
|--
  “ (0 = (scholarship (final_score) (class_score) (is_cadre) (is_western) (paper_count))) ”
  &&  emp
).

Definition scholarship_amount_return_wit_28_split_goal_1 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre <> 1)) (PreH2 : (class_score > 80)) (PreH3 : (final_score <= 85)) (PreH4 : (final_score <= 90)) (PreH5 : (final_score <= 85)) (PreH6 : (final_score <= 80)) (PreH7 : (0 <= final_score)) (PreH8 : (final_score <= 100)) (PreH9 : (0 <= class_score)) (PreH10 : (class_score <= 100)) (PreH11 : (0 <= is_cadre)) (PreH12 : (is_cadre <= 1)) (PreH13 : (0 <= is_western)) (PreH14 : (is_western <= 1)) (PreH15 : (0 <= paper_count)) (PreH16 : (paper_count <= 10)),
  (0 = (scholarship (final_score) (class_score) (is_cadre) (is_western) (paper_count)))
.

Definition scholarship_amount_return_wit_29 :=
(
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre <> 1)) (PreH2 : (class_score > 80)) (PreH3 : (final_score <= 85)) (PreH4 : (final_score <= 90)) (PreH5 : (final_score <= 85)) (PreH6 : (paper_count <= 0)) (PreH7 : (final_score > 80)) (PreH8 : (0 <= final_score)) (PreH9 : (final_score <= 100)) (PreH10 : (0 <= class_score)) (PreH11 : (class_score <= 100)) (PreH12 : (0 <= is_cadre)) (PreH13 : (is_cadre <= 1)) (PreH14 : (0 <= is_western)) (PreH15 : (is_western <= 1)) (PreH16 : (0 <= paper_count)) (PreH17 : (paper_count <= 10)),
  TT && emp 
|--
  “ (0 = (scholarship (final_score) (class_score) (is_cadre) (is_western) (paper_count))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 15850) ”
  &&  emp
) \/
(
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre <> 1)) (PreH2 : (class_score > 80)) (PreH3 : (final_score <= 85)) (PreH4 : (final_score <= 90)) (PreH5 : (final_score <= 85)) (PreH6 : (paper_count <= 0)) (PreH7 : (final_score > 80)) (PreH8 : (0 <= final_score)) (PreH9 : (final_score <= 100)) (PreH10 : (0 <= class_score)) (PreH11 : (class_score <= 100)) (PreH12 : (0 <= is_cadre)) (PreH13 : (is_cadre <= 1)) (PreH14 : (0 <= is_western)) (PreH15 : (is_western <= 1)) (PreH16 : (0 <= paper_count)) (PreH17 : (paper_count <= 10)),
  TT && emp 
|--
  “ (0 = (scholarship (final_score) (class_score) (is_cadre) (is_western) (paper_count))) ”
  &&  emp
).

Definition scholarship_amount_return_wit_29_split_goal_1 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre <> 1)) (PreH2 : (class_score > 80)) (PreH3 : (final_score <= 85)) (PreH4 : (final_score <= 90)) (PreH5 : (final_score <= 85)) (PreH6 : (paper_count <= 0)) (PreH7 : (final_score > 80)) (PreH8 : (0 <= final_score)) (PreH9 : (final_score <= 100)) (PreH10 : (0 <= class_score)) (PreH11 : (class_score <= 100)) (PreH12 : (0 <= is_cadre)) (PreH13 : (is_cadre <= 1)) (PreH14 : (0 <= is_western)) (PreH15 : (is_western <= 1)) (PreH16 : (0 <= paper_count)) (PreH17 : (paper_count <= 10)),
  (0 = (scholarship (final_score) (class_score) (is_cadre) (is_western) (paper_count)))
.

Definition scholarship_amount_return_wit_30 :=
(
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre <> 1)) (PreH2 : (class_score > 80)) (PreH3 : (is_western <> 1)) (PreH4 : (final_score > 85)) (PreH5 : (final_score > 90)) (PreH6 : (class_score > 80)) (PreH7 : (final_score > 85)) (PreH8 : (paper_count > 0)) (PreH9 : (final_score > 80)) (PreH10 : (0 <= final_score)) (PreH11 : (final_score <= 100)) (PreH12 : (0 <= class_score)) (PreH13 : (class_score <= 100)) (PreH14 : (0 <= is_cadre)) (PreH15 : (is_cadre <= 1)) (PreH16 : (0 <= is_western)) (PreH17 : (is_western <= 1)) (PreH18 : (0 <= paper_count)) (PreH19 : (paper_count <= 10)),
  TT && emp 
|--
  “ ((((0 + 8000 ) + 4000 ) + 2000 ) = (scholarship (final_score) (class_score) (is_cadre) (is_western) (paper_count))) ”
  &&  “ (0 <= (((0 + 8000 ) + 4000 ) + 2000 )) ”
  &&  “ ((((0 + 8000 ) + 4000 ) + 2000 ) <= 15850) ”
  &&  emp
) \/
(
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre <> 1)) (PreH2 : (class_score > 80)) (PreH3 : (is_western <> 1)) (PreH4 : (final_score > 85)) (PreH5 : (final_score > 90)) (PreH6 : (class_score > 80)) (PreH7 : (final_score > 85)) (PreH8 : (paper_count > 0)) (PreH9 : (final_score > 80)) (PreH10 : (0 <= final_score)) (PreH11 : (final_score <= 100)) (PreH12 : (0 <= class_score)) (PreH13 : (class_score <= 100)) (PreH14 : (0 <= is_cadre)) (PreH15 : (is_cadre <= 1)) (PreH16 : (0 <= is_western)) (PreH17 : (is_western <= 1)) (PreH18 : (0 <= paper_count)) (PreH19 : (paper_count <= 10)),
  TT && emp 
|--
  “ ((((0 + 8000 ) + 4000 ) + 2000 ) = (scholarship (final_score) (class_score) (is_cadre) (is_western) (paper_count))) ”
  &&  emp
).

Definition scholarship_amount_return_wit_30_split_goal_1 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre <> 1)) (PreH2 : (class_score > 80)) (PreH3 : (is_western <> 1)) (PreH4 : (final_score > 85)) (PreH5 : (final_score > 90)) (PreH6 : (class_score > 80)) (PreH7 : (final_score > 85)) (PreH8 : (paper_count > 0)) (PreH9 : (final_score > 80)) (PreH10 : (0 <= final_score)) (PreH11 : (final_score <= 100)) (PreH12 : (0 <= class_score)) (PreH13 : (class_score <= 100)) (PreH14 : (0 <= is_cadre)) (PreH15 : (is_cadre <= 1)) (PreH16 : (0 <= is_western)) (PreH17 : (is_western <= 1)) (PreH18 : (0 <= paper_count)) (PreH19 : (paper_count <= 10)),
  ((((0 + 8000 ) + 4000 ) + 2000 ) = (scholarship (final_score) (class_score) (is_cadre) (is_western) (paper_count)))
.

Definition scholarship_amount_return_wit_31 :=
(
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre <> 1)) (PreH2 : (class_score > 80)) (PreH3 : (is_western <> 1)) (PreH4 : (final_score > 85)) (PreH5 : (final_score > 90)) (PreH6 : (class_score > 80)) (PreH7 : (final_score > 85)) (PreH8 : (paper_count <= 0)) (PreH9 : (final_score > 80)) (PreH10 : (0 <= final_score)) (PreH11 : (final_score <= 100)) (PreH12 : (0 <= class_score)) (PreH13 : (class_score <= 100)) (PreH14 : (0 <= is_cadre)) (PreH15 : (is_cadre <= 1)) (PreH16 : (0 <= is_western)) (PreH17 : (is_western <= 1)) (PreH18 : (0 <= paper_count)) (PreH19 : (paper_count <= 10)),
  TT && emp 
|--
  “ (((0 + 4000 ) + 2000 ) = (scholarship (final_score) (class_score) (is_cadre) (is_western) (paper_count))) ”
  &&  “ (0 <= ((0 + 4000 ) + 2000 )) ”
  &&  “ (((0 + 4000 ) + 2000 ) <= 15850) ”
  &&  emp
) \/
(
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre <> 1)) (PreH2 : (class_score > 80)) (PreH3 : (is_western <> 1)) (PreH4 : (final_score > 85)) (PreH5 : (final_score > 90)) (PreH6 : (class_score > 80)) (PreH7 : (final_score > 85)) (PreH8 : (paper_count <= 0)) (PreH9 : (final_score > 80)) (PreH10 : (0 <= final_score)) (PreH11 : (final_score <= 100)) (PreH12 : (0 <= class_score)) (PreH13 : (class_score <= 100)) (PreH14 : (0 <= is_cadre)) (PreH15 : (is_cadre <= 1)) (PreH16 : (0 <= is_western)) (PreH17 : (is_western <= 1)) (PreH18 : (0 <= paper_count)) (PreH19 : (paper_count <= 10)),
  TT && emp 
|--
  “ (((0 + 4000 ) + 2000 ) = (scholarship (final_score) (class_score) (is_cadre) (is_western) (paper_count))) ”
  &&  emp
).

Definition scholarship_amount_return_wit_31_split_goal_1 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre <> 1)) (PreH2 : (class_score > 80)) (PreH3 : (is_western <> 1)) (PreH4 : (final_score > 85)) (PreH5 : (final_score > 90)) (PreH6 : (class_score > 80)) (PreH7 : (final_score > 85)) (PreH8 : (paper_count <= 0)) (PreH9 : (final_score > 80)) (PreH10 : (0 <= final_score)) (PreH11 : (final_score <= 100)) (PreH12 : (0 <= class_score)) (PreH13 : (class_score <= 100)) (PreH14 : (0 <= is_cadre)) (PreH15 : (is_cadre <= 1)) (PreH16 : (0 <= is_western)) (PreH17 : (is_western <= 1)) (PreH18 : (0 <= paper_count)) (PreH19 : (paper_count <= 10)),
  (((0 + 4000 ) + 2000 ) = (scholarship (final_score) (class_score) (is_cadre) (is_western) (paper_count)))
.

Definition scholarship_amount_return_wit_32 :=
(
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre <> 1)) (PreH2 : (class_score > 80)) (PreH3 : (is_western <> 1)) (PreH4 : (final_score > 85)) (PreH5 : (final_score <= 90)) (PreH6 : (class_score > 80)) (PreH7 : (final_score > 85)) (PreH8 : (paper_count > 0)) (PreH9 : (final_score > 80)) (PreH10 : (0 <= final_score)) (PreH11 : (final_score <= 100)) (PreH12 : (0 <= class_score)) (PreH13 : (class_score <= 100)) (PreH14 : (0 <= is_cadre)) (PreH15 : (is_cadre <= 1)) (PreH16 : (0 <= is_western)) (PreH17 : (is_western <= 1)) (PreH18 : (0 <= paper_count)) (PreH19 : (paper_count <= 10)),
  TT && emp 
|--
  “ (((0 + 8000 ) + 4000 ) = (scholarship (final_score) (class_score) (is_cadre) (is_western) (paper_count))) ”
  &&  “ (0 <= ((0 + 8000 ) + 4000 )) ”
  &&  “ (((0 + 8000 ) + 4000 ) <= 15850) ”
  &&  emp
) \/
(
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre <> 1)) (PreH2 : (class_score > 80)) (PreH3 : (is_western <> 1)) (PreH4 : (final_score > 85)) (PreH5 : (final_score <= 90)) (PreH6 : (class_score > 80)) (PreH7 : (final_score > 85)) (PreH8 : (paper_count > 0)) (PreH9 : (final_score > 80)) (PreH10 : (0 <= final_score)) (PreH11 : (final_score <= 100)) (PreH12 : (0 <= class_score)) (PreH13 : (class_score <= 100)) (PreH14 : (0 <= is_cadre)) (PreH15 : (is_cadre <= 1)) (PreH16 : (0 <= is_western)) (PreH17 : (is_western <= 1)) (PreH18 : (0 <= paper_count)) (PreH19 : (paper_count <= 10)),
  TT && emp 
|--
  “ (((0 + 8000 ) + 4000 ) = (scholarship (final_score) (class_score) (is_cadre) (is_western) (paper_count))) ”
  &&  emp
).

Definition scholarship_amount_return_wit_32_split_goal_1 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre <> 1)) (PreH2 : (class_score > 80)) (PreH3 : (is_western <> 1)) (PreH4 : (final_score > 85)) (PreH5 : (final_score <= 90)) (PreH6 : (class_score > 80)) (PreH7 : (final_score > 85)) (PreH8 : (paper_count > 0)) (PreH9 : (final_score > 80)) (PreH10 : (0 <= final_score)) (PreH11 : (final_score <= 100)) (PreH12 : (0 <= class_score)) (PreH13 : (class_score <= 100)) (PreH14 : (0 <= is_cadre)) (PreH15 : (is_cadre <= 1)) (PreH16 : (0 <= is_western)) (PreH17 : (is_western <= 1)) (PreH18 : (0 <= paper_count)) (PreH19 : (paper_count <= 10)),
  (((0 + 8000 ) + 4000 ) = (scholarship (final_score) (class_score) (is_cadre) (is_western) (paper_count)))
.

Definition scholarship_amount_return_wit_33 :=
(
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre <> 1)) (PreH2 : (class_score > 80)) (PreH3 : (is_western <> 1)) (PreH4 : (final_score > 85)) (PreH5 : (final_score <= 90)) (PreH6 : (class_score > 80)) (PreH7 : (final_score > 85)) (PreH8 : (paper_count <= 0)) (PreH9 : (final_score > 80)) (PreH10 : (0 <= final_score)) (PreH11 : (final_score <= 100)) (PreH12 : (0 <= class_score)) (PreH13 : (class_score <= 100)) (PreH14 : (0 <= is_cadre)) (PreH15 : (is_cadre <= 1)) (PreH16 : (0 <= is_western)) (PreH17 : (is_western <= 1)) (PreH18 : (0 <= paper_count)) (PreH19 : (paper_count <= 10)),
  TT && emp 
|--
  “ ((0 + 4000 ) = (scholarship (final_score) (class_score) (is_cadre) (is_western) (paper_count))) ”
  &&  “ (0 <= (0 + 4000 )) ”
  &&  “ ((0 + 4000 ) <= 15850) ”
  &&  emp
) \/
(
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre <> 1)) (PreH2 : (class_score > 80)) (PreH3 : (is_western <> 1)) (PreH4 : (final_score > 85)) (PreH5 : (final_score <= 90)) (PreH6 : (class_score > 80)) (PreH7 : (final_score > 85)) (PreH8 : (paper_count <= 0)) (PreH9 : (final_score > 80)) (PreH10 : (0 <= final_score)) (PreH11 : (final_score <= 100)) (PreH12 : (0 <= class_score)) (PreH13 : (class_score <= 100)) (PreH14 : (0 <= is_cadre)) (PreH15 : (is_cadre <= 1)) (PreH16 : (0 <= is_western)) (PreH17 : (is_western <= 1)) (PreH18 : (0 <= paper_count)) (PreH19 : (paper_count <= 10)),
  TT && emp 
|--
  “ ((0 + 4000 ) = (scholarship (final_score) (class_score) (is_cadre) (is_western) (paper_count))) ”
  &&  emp
).

Definition scholarship_amount_return_wit_33_split_goal_1 :=
forall (final_score: Z) (class_score: Z) (is_cadre: Z) (is_western: Z) (paper_count: Z)  (PreH1 : (is_cadre <> 1)) (PreH2 : (class_score > 80)) (PreH3 : (is_western <> 1)) (PreH4 : (final_score > 85)) (PreH5 : (final_score <= 90)) (PreH6 : (class_score > 80)) (PreH7 : (final_score > 85)) (PreH8 : (paper_count <= 0)) (PreH9 : (final_score > 80)) (PreH10 : (0 <= final_score)) (PreH11 : (final_score <= 100)) (PreH12 : (0 <= class_score)) (PreH13 : (class_score <= 100)) (PreH14 : (0 <= is_cadre)) (PreH15 : (is_cadre <= 1)) (PreH16 : (0 <= is_western)) (PreH17 : (is_western <= 1)) (PreH18 : (0 <= paper_count)) (PreH19 : (paper_count <= 10)),
  ((0 + 4000 ) = (scholarship (final_score) (class_score) (is_cadre) (is_western) (paper_count)))
.

(*----- Function scholarship_summary -----*)

Definition scholarship_summary_safety_wit_1 :=
forall (rows: (@list (@list Z))) (count: Z) (records: Z) (highest: Z) (total: Z) (winner: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= count)) (PreH2 : (count <= 100)) (PreH3 : (((@Zlength (@list Z)) (rows)) = count)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10)))) (PreH5 : (0 <= winner)) (PreH6 : (winner < count)) (PreH7 : (0 < (scholarship ((Znth 0 (Znth winner rows inhabitant) 0)) ((Znth 1 (Znth winner rows inhabitant) 0)) ((Znth 2 (Znth winner rows inhabitant) 0)) ((Znth 3 (Znth winner rows inhabitant) 0)) ((Znth 4 (Znth winner rows inhabitant) 0))))),
  ((( &( "best_index" ) )) # Int  |->_)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "records" ) )) # Ptr  |-> records)
  **  ((( &( "highest" ) )) # Ptr  |-> highest)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  (IntArray2.full records count 5 rows )
  **  ((highest) # Int  |->_)
  **  ((total) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition scholarship_summary_safety_wit_2 :=
forall (rows: (@list (@list Z))) (count: Z) (records: Z) (highest: Z) (total: Z) (winner: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= count)) (PreH2 : (count <= 100)) (PreH3 : (((@Zlength (@list Z)) (rows)) = count)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10)))) (PreH5 : (0 <= winner)) (PreH6 : (winner < count)) (PreH7 : (0 < (scholarship ((Znth 0 (Znth winner rows inhabitant) 0)) ((Znth 1 (Znth winner rows inhabitant) 0)) ((Znth 2 (Znth winner rows inhabitant) 0)) ((Znth 3 (Znth winner rows inhabitant) 0)) ((Znth 4 (Znth winner rows inhabitant) 0))))),
  ((( &( "best_amount" ) )) # Int  |->_)
  **  ((( &( "best_index" ) )) # Int  |-> 0)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "records" ) )) # Ptr  |-> records)
  **  ((( &( "highest" ) )) # Ptr  |-> highest)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  (IntArray2.full records count 5 rows )
  **  ((highest) # Int  |->_)
  **  ((total) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition scholarship_summary_safety_wit_3 :=
forall (rows: (@list (@list Z))) (count: Z) (records: Z) (highest: Z) (total: Z) (winner: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= count)) (PreH2 : (count <= 100)) (PreH3 : (((@Zlength (@list Z)) (rows)) = count)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10)))) (PreH5 : (0 <= winner)) (PreH6 : (winner < count)) (PreH7 : (0 < (scholarship ((Znth 0 (Znth winner rows inhabitant) 0)) ((Znth 1 (Znth winner rows inhabitant) 0)) ((Znth 2 (Znth winner rows inhabitant) 0)) ((Znth 3 (Znth winner rows inhabitant) 0)) ((Znth 4 (Znth winner rows inhabitant) 0))))),
  ((( &( "total_amount" ) )) # Int  |->_)
  **  ((( &( "best_amount" ) )) # Int  |-> 0)
  **  ((( &( "best_index" ) )) # Int  |-> 0)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "records" ) )) # Ptr  |-> records)
  **  ((( &( "highest" ) )) # Ptr  |-> highest)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  (IntArray2.full records count 5 rows )
  **  ((highest) # Int  |->_)
  **  ((total) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition scholarship_summary_safety_wit_4 :=
forall (rows: (@list (@list Z))) (count: Z) (records: Z) (highest: Z) (total: Z) (winner: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= count)) (PreH2 : (count <= 100)) (PreH3 : (((@Zlength (@list Z)) (rows)) = count)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10)))) (PreH5 : (0 <= winner)) (PreH6 : (winner < count)) (PreH7 : (0 < (scholarship ((Znth 0 (Znth winner rows inhabitant) 0)) ((Znth 1 (Znth winner rows inhabitant) 0)) ((Znth 2 (Znth winner rows inhabitant) 0)) ((Znth 3 (Znth winner rows inhabitant) 0)) ((Znth 4 (Znth winner rows inhabitant) 0))))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "total_amount" ) )) # Int  |-> 0)
  **  ((( &( "best_amount" ) )) # Int  |-> 0)
  **  ((( &( "best_index" ) )) # Int  |-> 0)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "records" ) )) # Ptr  |-> records)
  **  ((( &( "highest" ) )) # Ptr  |-> highest)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  (IntArray2.full records count 5 rows )
  **  ((highest) # Int  |->_)
  **  ((total) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition scholarship_summary_safety_wit_5 :=
forall (rows: (@list (@list Z))) (count: Z) (records: Z) (highest: Z) (total: Z) (i: Z) (best_amount: Z) (total_amount: Z) (best_index: Z)  `(Inhabited (@list Z)) (PreH1 : (i >= count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100)) (PreH4 : (((@Zlength (@list Z)) (rows)) = count)) (PreH5 : (0 <= i)) (PreH6 : (i <= count)) (PreH7 : (0 <= best_amount)) (PreH8 : (best_amount <= 15850)) (PreH9 : (0 <= total_amount)) (PreH10 : (total_amount <= (i * 15850 ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10)))) (PreH12 : (i = 0)) (PreH13 : (best_index = 0)) (PreH14 : (best_amount = 0)) (PreH15 : (total_amount = 0)),
  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "records" ) )) # Ptr  |-> records)
  **  ((( &( "highest" ) )) # Ptr  |-> highest)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_amount" ) )) # Int  |-> best_amount)
  **  ((( &( "total_amount" ) )) # Int  |-> total_amount)
  **  ((( &( "best_index" ) )) # Int  |-> best_index)
  **  (IntArray2.full records count 5 rows )
  **  ((highest) # Int  |->_)
  **  ((total) # Int  |->_)
|--
  “ False ”
.

Definition scholarship_summary_safety_wit_6 :=
forall (rows: (@list (@list Z))) (count: Z) (records: Z) (highest: Z) (total: Z) (i: Z) (best_amount: Z) (total_amount: Z) (best_index: Z)  `(Inhabited (@list Z)) (PreH1 : (i < count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100)) (PreH4 : (((@Zlength (@list Z)) (rows)) = count)) (PreH5 : (0 <= i)) (PreH6 : (i <= count)) (PreH7 : (0 <= best_amount)) (PreH8 : (best_amount <= 15850)) (PreH9 : (0 <= total_amount)) (PreH10 : (total_amount <= (i * 15850 ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10)))) (PreH12 : (i = 0)) (PreH13 : (best_index = 0)) (PreH14 : (best_amount = 0)) (PreH15 : (total_amount = 0)),
  ((( &( "amount" ) )) # Int  |->_)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "records" ) )) # Ptr  |-> records)
  **  ((( &( "highest" ) )) # Ptr  |-> highest)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_amount" ) )) # Int  |-> best_amount)
  **  ((( &( "total_amount" ) )) # Int  |-> total_amount)
  **  ((( &( "best_index" ) )) # Int  |-> best_index)
  **  (IntArray2.full records count 5 rows )
  **  ((highest) # Int  |->_)
  **  ((total) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition scholarship_summary_safety_wit_7 :=
forall (rows: (@list (@list Z))) (count: Z) (records: Z) (highest: Z) (total: Z) (i: Z) (best_amount: Z) (total_amount: Z) (best_index: Z)  `(Inhabited (@list Z)) (PreH1 : (i < count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100)) (PreH4 : (((@Zlength (@list Z)) (rows)) = count)) (PreH5 : (0 <= i)) (PreH6 : (i <= count)) (PreH7 : (0 <= best_amount)) (PreH8 : (best_amount <= 15850)) (PreH9 : (0 <= total_amount)) (PreH10 : (total_amount <= (i * 15850 ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10)))) (PreH12 : (i = 0)) (PreH13 : (best_index = 0)) (PreH14 : (best_amount = 0)) (PreH15 : (total_amount = 0)),
  (IntArray2.full records count 5 rows )
  **  ((( &( "amount" ) )) # Int  |->_)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "records" ) )) # Ptr  |-> records)
  **  ((( &( "highest" ) )) # Ptr  |-> highest)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_amount" ) )) # Int  |-> best_amount)
  **  ((( &( "total_amount" ) )) # Int  |-> total_amount)
  **  ((( &( "best_index" ) )) # Int  |-> best_index)
  **  ((highest) # Int  |->_)
  **  ((total) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition scholarship_summary_safety_wit_8 :=
forall (rows: (@list (@list Z))) (count: Z) (records: Z) (highest: Z) (total: Z) (i: Z) (best_amount: Z) (total_amount: Z) (best_index: Z)  `(Inhabited (@list Z)) (PreH1 : (i < count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100)) (PreH4 : (((@Zlength (@list Z)) (rows)) = count)) (PreH5 : (0 <= i)) (PreH6 : (i <= count)) (PreH7 : (0 <= best_amount)) (PreH8 : (best_amount <= 15850)) (PreH9 : (0 <= total_amount)) (PreH10 : (total_amount <= (i * 15850 ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10)))) (PreH12 : (i = 0)) (PreH13 : (best_index = 0)) (PreH14 : (best_amount = 0)) (PreH15 : (total_amount = 0)),
  (IntArray2.full records count 5 rows )
  **  ((( &( "amount" ) )) # Int  |->_)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "records" ) )) # Ptr  |-> records)
  **  ((( &( "highest" ) )) # Ptr  |-> highest)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_amount" ) )) # Int  |-> best_amount)
  **  ((( &( "total_amount" ) )) # Int  |-> total_amount)
  **  ((( &( "best_index" ) )) # Int  |-> best_index)
  **  ((highest) # Int  |->_)
  **  ((total) # Int  |->_)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition scholarship_summary_safety_wit_9 :=
forall (rows: (@list (@list Z))) (count: Z) (records: Z) (highest: Z) (total: Z) (i: Z) (best_amount: Z) (total_amount: Z) (best_index: Z)  `(Inhabited (@list Z)) (PreH1 : (i < count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100)) (PreH4 : (((@Zlength (@list Z)) (rows)) = count)) (PreH5 : (0 <= i)) (PreH6 : (i <= count)) (PreH7 : (0 <= best_amount)) (PreH8 : (best_amount <= 15850)) (PreH9 : (0 <= total_amount)) (PreH10 : (total_amount <= (i * 15850 ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10)))) (PreH12 : (i = 0)) (PreH13 : (best_index = 0)) (PreH14 : (best_amount = 0)) (PreH15 : (total_amount = 0)),
  (IntArray2.full records count 5 rows )
  **  ((( &( "amount" ) )) # Int  |->_)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "records" ) )) # Ptr  |-> records)
  **  ((( &( "highest" ) )) # Ptr  |-> highest)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_amount" ) )) # Int  |-> best_amount)
  **  ((( &( "total_amount" ) )) # Int  |-> total_amount)
  **  ((( &( "best_index" ) )) # Int  |-> best_index)
  **  ((highest) # Int  |->_)
  **  ((total) # Int  |->_)
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition scholarship_summary_safety_wit_10 :=
forall (rows: (@list (@list Z))) (count: Z) (records: Z) (highest: Z) (total: Z) (i: Z) (best_amount: Z) (total_amount: Z) (best_index: Z)  `(Inhabited (@list Z)) (PreH1 : (i < count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100)) (PreH4 : (((@Zlength (@list Z)) (rows)) = count)) (PreH5 : (0 <= i)) (PreH6 : (i <= count)) (PreH7 : (0 <= best_amount)) (PreH8 : (best_amount <= 15850)) (PreH9 : (0 <= total_amount)) (PreH10 : (total_amount <= (i * 15850 ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10)))) (PreH12 : (i = 0)) (PreH13 : (best_index = 0)) (PreH14 : (best_amount = 0)) (PreH15 : (total_amount = 0)),
  (IntArray2.full records count 5 rows )
  **  ((( &( "amount" ) )) # Int  |->_)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "records" ) )) # Ptr  |-> records)
  **  ((( &( "highest" ) )) # Ptr  |-> highest)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_amount" ) )) # Int  |-> best_amount)
  **  ((( &( "total_amount" ) )) # Int  |-> total_amount)
  **  ((( &( "best_index" ) )) # Int  |-> best_index)
  **  ((highest) # Int  |->_)
  **  ((total) # Int  |->_)
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition scholarship_summary_safety_wit_11 :=
forall (rows: (@list (@list Z))) (count: Z) (records: Z) (highest: Z) (total: Z) (i: Z) (best_amount: Z) (total_amount: Z) (best_index: Z)  `(Inhabited (@list Z)) (PreH1 : (i < count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100)) (PreH4 : (((@Zlength (@list Z)) (rows)) = count)) (PreH5 : (0 <= i)) (PreH6 : (i <= count)) (PreH7 : (0 <= best_amount)) (PreH8 : (best_amount <= 15850)) (PreH9 : (0 <= total_amount)) (PreH10 : (total_amount <= (i * 15850 ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10)))) (PreH12 : (0 < i)) (PreH13 : (ScholarshipSummary rows i best_index best_amount total_amount )),
  ((( &( "amount" ) )) # Int  |->_)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "records" ) )) # Ptr  |-> records)
  **  ((( &( "highest" ) )) # Ptr  |-> highest)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_amount" ) )) # Int  |-> best_amount)
  **  ((( &( "total_amount" ) )) # Int  |-> total_amount)
  **  ((( &( "best_index" ) )) # Int  |-> best_index)
  **  (IntArray2.full records count 5 rows )
  **  ((highest) # Int  |->_)
  **  ((total) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition scholarship_summary_safety_wit_12 :=
forall (rows: (@list (@list Z))) (count: Z) (records: Z) (highest: Z) (total: Z) (i: Z) (best_amount: Z) (total_amount: Z) (best_index: Z)  `(Inhabited (@list Z)) (PreH1 : (i < count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100)) (PreH4 : (((@Zlength (@list Z)) (rows)) = count)) (PreH5 : (0 <= i)) (PreH6 : (i <= count)) (PreH7 : (0 <= best_amount)) (PreH8 : (best_amount <= 15850)) (PreH9 : (0 <= total_amount)) (PreH10 : (total_amount <= (i * 15850 ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10)))) (PreH12 : (0 < i)) (PreH13 : (ScholarshipSummary rows i best_index best_amount total_amount )),
  (IntArray2.full records count 5 rows )
  **  ((( &( "amount" ) )) # Int  |->_)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "records" ) )) # Ptr  |-> records)
  **  ((( &( "highest" ) )) # Ptr  |-> highest)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_amount" ) )) # Int  |-> best_amount)
  **  ((( &( "total_amount" ) )) # Int  |-> total_amount)
  **  ((( &( "best_index" ) )) # Int  |-> best_index)
  **  ((highest) # Int  |->_)
  **  ((total) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition scholarship_summary_safety_wit_13 :=
forall (rows: (@list (@list Z))) (count: Z) (records: Z) (highest: Z) (total: Z) (i: Z) (best_amount: Z) (total_amount: Z) (best_index: Z)  `(Inhabited (@list Z)) (PreH1 : (i < count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100)) (PreH4 : (((@Zlength (@list Z)) (rows)) = count)) (PreH5 : (0 <= i)) (PreH6 : (i <= count)) (PreH7 : (0 <= best_amount)) (PreH8 : (best_amount <= 15850)) (PreH9 : (0 <= total_amount)) (PreH10 : (total_amount <= (i * 15850 ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10)))) (PreH12 : (0 < i)) (PreH13 : (ScholarshipSummary rows i best_index best_amount total_amount )),
  (IntArray2.full records count 5 rows )
  **  ((( &( "amount" ) )) # Int  |->_)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "records" ) )) # Ptr  |-> records)
  **  ((( &( "highest" ) )) # Ptr  |-> highest)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_amount" ) )) # Int  |-> best_amount)
  **  ((( &( "total_amount" ) )) # Int  |-> total_amount)
  **  ((( &( "best_index" ) )) # Int  |-> best_index)
  **  ((highest) # Int  |->_)
  **  ((total) # Int  |->_)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition scholarship_summary_safety_wit_14 :=
forall (rows: (@list (@list Z))) (count: Z) (records: Z) (highest: Z) (total: Z) (i: Z) (best_amount: Z) (total_amount: Z) (best_index: Z)  `(Inhabited (@list Z)) (PreH1 : (i < count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100)) (PreH4 : (((@Zlength (@list Z)) (rows)) = count)) (PreH5 : (0 <= i)) (PreH6 : (i <= count)) (PreH7 : (0 <= best_amount)) (PreH8 : (best_amount <= 15850)) (PreH9 : (0 <= total_amount)) (PreH10 : (total_amount <= (i * 15850 ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10)))) (PreH12 : (0 < i)) (PreH13 : (ScholarshipSummary rows i best_index best_amount total_amount )),
  (IntArray2.full records count 5 rows )
  **  ((( &( "amount" ) )) # Int  |->_)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "records" ) )) # Ptr  |-> records)
  **  ((( &( "highest" ) )) # Ptr  |-> highest)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_amount" ) )) # Int  |-> best_amount)
  **  ((( &( "total_amount" ) )) # Int  |-> total_amount)
  **  ((( &( "best_index" ) )) # Int  |-> best_index)
  **  ((highest) # Int  |->_)
  **  ((total) # Int  |->_)
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition scholarship_summary_safety_wit_15 :=
forall (rows: (@list (@list Z))) (count: Z) (records: Z) (highest: Z) (total: Z) (i: Z) (best_amount: Z) (total_amount: Z) (best_index: Z)  `(Inhabited (@list Z)) (PreH1 : (i < count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100)) (PreH4 : (((@Zlength (@list Z)) (rows)) = count)) (PreH5 : (0 <= i)) (PreH6 : (i <= count)) (PreH7 : (0 <= best_amount)) (PreH8 : (best_amount <= 15850)) (PreH9 : (0 <= total_amount)) (PreH10 : (total_amount <= (i * 15850 ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10)))) (PreH12 : (0 < i)) (PreH13 : (ScholarshipSummary rows i best_index best_amount total_amount )),
  (IntArray2.full records count 5 rows )
  **  ((( &( "amount" ) )) # Int  |->_)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "records" ) )) # Ptr  |-> records)
  **  ((( &( "highest" ) )) # Ptr  |-> highest)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_amount" ) )) # Int  |-> best_amount)
  **  ((( &( "total_amount" ) )) # Int  |-> total_amount)
  **  ((( &( "best_index" ) )) # Int  |-> best_index)
  **  ((highest) # Int  |->_)
  **  ((total) # Int  |->_)
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition scholarship_summary_safety_wit_16 :=
forall (rows: (@list (@list Z))) (count: Z) (records: Z) (highest: Z) (total: Z) (i: Z) (best_amount: Z) (total_amount: Z) (best_index: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval > best_amount)) (PreH2 : (retval = (scholarship (((@Znth Z) (0) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (1) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (2) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (3) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (4) ((Znth i rows inhabitant)) (0)))))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 15850)) (PreH5 : (i < count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 100)) (PreH8 : (((@Zlength (@list Z)) (rows)) = count)) (PreH9 : (0 <= i)) (PreH10 : (i <= count)) (PreH11 : (0 <= best_amount)) (PreH12 : (best_amount <= 15850)) (PreH13 : (0 <= total_amount)) (PreH14 : (total_amount <= (i * 15850 ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10)))) (PreH16 : (i = 0)) (PreH17 : (best_index = 0)) (PreH18 : (best_amount = 0)) (PreH19 : (total_amount = 0)),
  (IntArray2.full records count 5 rows )
  **  ((( &( "amount" ) )) # Int  |-> retval)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "records" ) )) # Ptr  |-> records)
  **  ((( &( "highest" ) )) # Ptr  |-> highest)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_amount" ) )) # Int  |-> retval)
  **  ((( &( "total_amount" ) )) # Int  |-> total_amount)
  **  ((( &( "best_index" ) )) # Int  |-> i)
  **  ((highest) # Int  |->_)
  **  ((total) # Int  |->_)
|--
  “ ((total_amount + retval ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (total_amount + retval )) ”
.

Definition scholarship_summary_safety_wit_17 :=
forall (rows: (@list (@list Z))) (count: Z) (records: Z) (highest: Z) (total: Z) (i: Z) (best_amount: Z) (total_amount: Z) (best_index: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval > best_amount)) (PreH2 : (retval = (scholarship (((@Znth Z) (0) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (1) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (2) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (3) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (4) ((Znth i rows inhabitant)) (0)))))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 15850)) (PreH5 : (i < count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 100)) (PreH8 : (((@Zlength (@list Z)) (rows)) = count)) (PreH9 : (0 <= i)) (PreH10 : (i <= count)) (PreH11 : (0 <= best_amount)) (PreH12 : (best_amount <= 15850)) (PreH13 : (0 <= total_amount)) (PreH14 : (total_amount <= (i * 15850 ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10)))) (PreH16 : (0 < i)) (PreH17 : (ScholarshipSummary rows i best_index best_amount total_amount )),
  (IntArray2.full records count 5 rows )
  **  ((( &( "amount" ) )) # Int  |-> retval)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "records" ) )) # Ptr  |-> records)
  **  ((( &( "highest" ) )) # Ptr  |-> highest)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_amount" ) )) # Int  |-> retval)
  **  ((( &( "total_amount" ) )) # Int  |-> total_amount)
  **  ((( &( "best_index" ) )) # Int  |-> i)
  **  ((highest) # Int  |->_)
  **  ((total) # Int  |->_)
|--
  “ ((total_amount + retval ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (total_amount + retval )) ”
.

Definition scholarship_summary_safety_wit_18 :=
forall (rows: (@list (@list Z))) (count: Z) (records: Z) (highest: Z) (total: Z) (i: Z) (best_amount: Z) (total_amount: Z) (best_index: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval <= best_amount)) (PreH2 : (retval = (scholarship (((@Znth Z) (0) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (1) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (2) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (3) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (4) ((Znth i rows inhabitant)) (0)))))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 15850)) (PreH5 : (i < count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 100)) (PreH8 : (((@Zlength (@list Z)) (rows)) = count)) (PreH9 : (0 <= i)) (PreH10 : (i <= count)) (PreH11 : (0 <= best_amount)) (PreH12 : (best_amount <= 15850)) (PreH13 : (0 <= total_amount)) (PreH14 : (total_amount <= (i * 15850 ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10)))) (PreH16 : (i = 0)) (PreH17 : (best_index = 0)) (PreH18 : (best_amount = 0)) (PreH19 : (total_amount = 0)),
  (IntArray2.full records count 5 rows )
  **  ((( &( "amount" ) )) # Int  |-> retval)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "records" ) )) # Ptr  |-> records)
  **  ((( &( "highest" ) )) # Ptr  |-> highest)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_amount" ) )) # Int  |-> best_amount)
  **  ((( &( "total_amount" ) )) # Int  |-> total_amount)
  **  ((( &( "best_index" ) )) # Int  |-> best_index)
  **  ((highest) # Int  |->_)
  **  ((total) # Int  |->_)
|--
  “ ((total_amount + retval ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (total_amount + retval )) ”
.

Definition scholarship_summary_safety_wit_19 :=
forall (rows: (@list (@list Z))) (count: Z) (records: Z) (highest: Z) (total: Z) (i: Z) (best_amount: Z) (total_amount: Z) (best_index: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval <= best_amount)) (PreH2 : (retval = (scholarship (((@Znth Z) (0) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (1) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (2) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (3) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (4) ((Znth i rows inhabitant)) (0)))))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 15850)) (PreH5 : (i < count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 100)) (PreH8 : (((@Zlength (@list Z)) (rows)) = count)) (PreH9 : (0 <= i)) (PreH10 : (i <= count)) (PreH11 : (0 <= best_amount)) (PreH12 : (best_amount <= 15850)) (PreH13 : (0 <= total_amount)) (PreH14 : (total_amount <= (i * 15850 ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10)))) (PreH16 : (0 < i)) (PreH17 : (ScholarshipSummary rows i best_index best_amount total_amount )),
  (IntArray2.full records count 5 rows )
  **  ((( &( "amount" ) )) # Int  |-> retval)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "records" ) )) # Ptr  |-> records)
  **  ((( &( "highest" ) )) # Ptr  |-> highest)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_amount" ) )) # Int  |-> best_amount)
  **  ((( &( "total_amount" ) )) # Int  |-> total_amount)
  **  ((( &( "best_index" ) )) # Int  |-> best_index)
  **  ((highest) # Int  |->_)
  **  ((total) # Int  |->_)
|--
  “ ((total_amount + retval ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (total_amount + retval )) ”
.

Definition scholarship_summary_safety_wit_20 :=
forall (rows: (@list (@list Z))) (count: Z) (records: Z) (highest: Z) (total: Z) (i: Z) (best_amount: Z) (total_amount: Z) (best_index: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval > best_amount)) (PreH2 : (retval = (scholarship (((@Znth Z) (0) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (1) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (2) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (3) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (4) ((Znth i rows inhabitant)) (0)))))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 15850)) (PreH5 : (i < count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 100)) (PreH8 : (((@Zlength (@list Z)) (rows)) = count)) (PreH9 : (0 <= i)) (PreH10 : (i <= count)) (PreH11 : (0 <= best_amount)) (PreH12 : (best_amount <= 15850)) (PreH13 : (0 <= total_amount)) (PreH14 : (total_amount <= (i * 15850 ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10)))) (PreH16 : (i = 0)) (PreH17 : (best_index = 0)) (PreH18 : (best_amount = 0)) (PreH19 : (total_amount = 0)),
  (IntArray2.full records count 5 rows )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "records" ) )) # Ptr  |-> records)
  **  ((( &( "highest" ) )) # Ptr  |-> highest)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_amount" ) )) # Int  |-> retval)
  **  ((( &( "total_amount" ) )) # Int  |-> (total_amount + retval ))
  **  ((( &( "best_index" ) )) # Int  |-> i)
  **  ((highest) # Int  |->_)
  **  ((total) # Int  |->_)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition scholarship_summary_safety_wit_21 :=
forall (rows: (@list (@list Z))) (count: Z) (records: Z) (highest: Z) (total: Z) (i: Z) (best_amount: Z) (total_amount: Z) (best_index: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval > best_amount)) (PreH2 : (retval = (scholarship (((@Znth Z) (0) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (1) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (2) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (3) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (4) ((Znth i rows inhabitant)) (0)))))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 15850)) (PreH5 : (i < count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 100)) (PreH8 : (((@Zlength (@list Z)) (rows)) = count)) (PreH9 : (0 <= i)) (PreH10 : (i <= count)) (PreH11 : (0 <= best_amount)) (PreH12 : (best_amount <= 15850)) (PreH13 : (0 <= total_amount)) (PreH14 : (total_amount <= (i * 15850 ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10)))) (PreH16 : (i = 0)) (PreH17 : (best_index = 0)) (PreH18 : (best_amount = 0)) (PreH19 : (total_amount = 0)),
  (IntArray2.full records count 5 rows )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "records" ) )) # Ptr  |-> records)
  **  ((( &( "highest" ) )) # Ptr  |-> highest)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_amount" ) )) # Int  |-> retval)
  **  ((( &( "total_amount" ) )) # Int  |-> (total_amount + retval ))
  **  ((( &( "best_index" ) )) # Int  |-> i)
  **  ((highest) # Int  |->_)
  **  ((total) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition scholarship_summary_safety_wit_22 :=
forall (rows: (@list (@list Z))) (count: Z) (records: Z) (highest: Z) (total: Z) (i: Z) (best_amount: Z) (total_amount: Z) (best_index: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval > best_amount)) (PreH2 : (retval = (scholarship (((@Znth Z) (0) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (1) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (2) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (3) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (4) ((Znth i rows inhabitant)) (0)))))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 15850)) (PreH5 : (i < count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 100)) (PreH8 : (((@Zlength (@list Z)) (rows)) = count)) (PreH9 : (0 <= i)) (PreH10 : (i <= count)) (PreH11 : (0 <= best_amount)) (PreH12 : (best_amount <= 15850)) (PreH13 : (0 <= total_amount)) (PreH14 : (total_amount <= (i * 15850 ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10)))) (PreH16 : (0 < i)) (PreH17 : (ScholarshipSummary rows i best_index best_amount total_amount )),
  (IntArray2.full records count 5 rows )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "records" ) )) # Ptr  |-> records)
  **  ((( &( "highest" ) )) # Ptr  |-> highest)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_amount" ) )) # Int  |-> retval)
  **  ((( &( "total_amount" ) )) # Int  |-> (total_amount + retval ))
  **  ((( &( "best_index" ) )) # Int  |-> i)
  **  ((highest) # Int  |->_)
  **  ((total) # Int  |->_)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition scholarship_summary_safety_wit_23 :=
forall (rows: (@list (@list Z))) (count: Z) (records: Z) (highest: Z) (total: Z) (i: Z) (best_amount: Z) (total_amount: Z) (best_index: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval > best_amount)) (PreH2 : (retval = (scholarship (((@Znth Z) (0) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (1) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (2) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (3) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (4) ((Znth i rows inhabitant)) (0)))))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 15850)) (PreH5 : (i < count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 100)) (PreH8 : (((@Zlength (@list Z)) (rows)) = count)) (PreH9 : (0 <= i)) (PreH10 : (i <= count)) (PreH11 : (0 <= best_amount)) (PreH12 : (best_amount <= 15850)) (PreH13 : (0 <= total_amount)) (PreH14 : (total_amount <= (i * 15850 ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10)))) (PreH16 : (0 < i)) (PreH17 : (ScholarshipSummary rows i best_index best_amount total_amount )),
  (IntArray2.full records count 5 rows )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "records" ) )) # Ptr  |-> records)
  **  ((( &( "highest" ) )) # Ptr  |-> highest)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_amount" ) )) # Int  |-> retval)
  **  ((( &( "total_amount" ) )) # Int  |-> (total_amount + retval ))
  **  ((( &( "best_index" ) )) # Int  |-> i)
  **  ((highest) # Int  |->_)
  **  ((total) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition scholarship_summary_safety_wit_24 :=
forall (rows: (@list (@list Z))) (count: Z) (records: Z) (highest: Z) (total: Z) (i: Z) (best_amount: Z) (total_amount: Z) (best_index: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval <= best_amount)) (PreH2 : (retval = (scholarship (((@Znth Z) (0) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (1) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (2) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (3) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (4) ((Znth i rows inhabitant)) (0)))))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 15850)) (PreH5 : (i < count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 100)) (PreH8 : (((@Zlength (@list Z)) (rows)) = count)) (PreH9 : (0 <= i)) (PreH10 : (i <= count)) (PreH11 : (0 <= best_amount)) (PreH12 : (best_amount <= 15850)) (PreH13 : (0 <= total_amount)) (PreH14 : (total_amount <= (i * 15850 ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10)))) (PreH16 : (i = 0)) (PreH17 : (best_index = 0)) (PreH18 : (best_amount = 0)) (PreH19 : (total_amount = 0)),
  (IntArray2.full records count 5 rows )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "records" ) )) # Ptr  |-> records)
  **  ((( &( "highest" ) )) # Ptr  |-> highest)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_amount" ) )) # Int  |-> best_amount)
  **  ((( &( "total_amount" ) )) # Int  |-> (total_amount + retval ))
  **  ((( &( "best_index" ) )) # Int  |-> best_index)
  **  ((highest) # Int  |->_)
  **  ((total) # Int  |->_)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition scholarship_summary_safety_wit_25 :=
forall (rows: (@list (@list Z))) (count: Z) (records: Z) (highest: Z) (total: Z) (i: Z) (best_amount: Z) (total_amount: Z) (best_index: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval <= best_amount)) (PreH2 : (retval = (scholarship (((@Znth Z) (0) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (1) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (2) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (3) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (4) ((Znth i rows inhabitant)) (0)))))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 15850)) (PreH5 : (i < count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 100)) (PreH8 : (((@Zlength (@list Z)) (rows)) = count)) (PreH9 : (0 <= i)) (PreH10 : (i <= count)) (PreH11 : (0 <= best_amount)) (PreH12 : (best_amount <= 15850)) (PreH13 : (0 <= total_amount)) (PreH14 : (total_amount <= (i * 15850 ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10)))) (PreH16 : (i = 0)) (PreH17 : (best_index = 0)) (PreH18 : (best_amount = 0)) (PreH19 : (total_amount = 0)),
  (IntArray2.full records count 5 rows )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "records" ) )) # Ptr  |-> records)
  **  ((( &( "highest" ) )) # Ptr  |-> highest)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_amount" ) )) # Int  |-> best_amount)
  **  ((( &( "total_amount" ) )) # Int  |-> (total_amount + retval ))
  **  ((( &( "best_index" ) )) # Int  |-> best_index)
  **  ((highest) # Int  |->_)
  **  ((total) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition scholarship_summary_safety_wit_26 :=
forall (rows: (@list (@list Z))) (count: Z) (records: Z) (highest: Z) (total: Z) (i: Z) (best_amount: Z) (total_amount: Z) (best_index: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval <= best_amount)) (PreH2 : (retval = (scholarship (((@Znth Z) (0) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (1) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (2) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (3) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (4) ((Znth i rows inhabitant)) (0)))))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 15850)) (PreH5 : (i < count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 100)) (PreH8 : (((@Zlength (@list Z)) (rows)) = count)) (PreH9 : (0 <= i)) (PreH10 : (i <= count)) (PreH11 : (0 <= best_amount)) (PreH12 : (best_amount <= 15850)) (PreH13 : (0 <= total_amount)) (PreH14 : (total_amount <= (i * 15850 ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10)))) (PreH16 : (0 < i)) (PreH17 : (ScholarshipSummary rows i best_index best_amount total_amount )),
  (IntArray2.full records count 5 rows )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "records" ) )) # Ptr  |-> records)
  **  ((( &( "highest" ) )) # Ptr  |-> highest)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_amount" ) )) # Int  |-> best_amount)
  **  ((( &( "total_amount" ) )) # Int  |-> (total_amount + retval ))
  **  ((( &( "best_index" ) )) # Int  |-> best_index)
  **  ((highest) # Int  |->_)
  **  ((total) # Int  |->_)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition scholarship_summary_safety_wit_27 :=
forall (rows: (@list (@list Z))) (count: Z) (records: Z) (highest: Z) (total: Z) (i: Z) (best_amount: Z) (total_amount: Z) (best_index: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval <= best_amount)) (PreH2 : (retval = (scholarship (((@Znth Z) (0) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (1) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (2) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (3) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (4) ((Znth i rows inhabitant)) (0)))))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 15850)) (PreH5 : (i < count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 100)) (PreH8 : (((@Zlength (@list Z)) (rows)) = count)) (PreH9 : (0 <= i)) (PreH10 : (i <= count)) (PreH11 : (0 <= best_amount)) (PreH12 : (best_amount <= 15850)) (PreH13 : (0 <= total_amount)) (PreH14 : (total_amount <= (i * 15850 ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10)))) (PreH16 : (0 < i)) (PreH17 : (ScholarshipSummary rows i best_index best_amount total_amount )),
  (IntArray2.full records count 5 rows )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "records" ) )) # Ptr  |-> records)
  **  ((( &( "highest" ) )) # Ptr  |-> highest)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_amount" ) )) # Int  |-> best_amount)
  **  ((( &( "total_amount" ) )) # Int  |-> (total_amount + retval ))
  **  ((( &( "best_index" ) )) # Int  |-> best_index)
  **  ((highest) # Int  |->_)
  **  ((total) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition scholarship_summary_entail_wit_1 :=
forall (rows: (@list (@list Z))) (count: Z) (records: Z) (highest: Z) (total: Z) (winner: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= count)) (PreH2 : (count <= 100)) (PreH3 : (((@Zlength (@list Z)) (rows)) = count)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10)))) (PreH5 : (0 <= winner)) (PreH6 : (winner < count)) (PreH7 : (0 < (scholarship ((Znth 0 (Znth winner rows inhabitant) 0)) ((Znth 1 (Znth winner rows inhabitant) 0)) ((Znth 2 (Znth winner rows inhabitant) 0)) ((Znth 3 (Znth winner rows inhabitant) 0)) ((Znth 4 (Znth winner rows inhabitant) 0))))),
  (IntArray2.full records count 5 rows )
  **  ((highest) # Int  |->_)
  **  ((total) # Int  |->_)
|--
  “ (1 <= count) ”
  &&  “ (count <= 100) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= count) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 15850) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (0 * 15850 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10))) ”
  &&  “ (0 = 0) ”
  &&  “ (0 = 0) ”
  &&  “ (0 = 0) ”
  &&  “ (0 = 0) ”
  &&  (IntArray2.full records count 5 rows )
  **  ((highest) # Int  |->_)
  **  ((total) # Int  |->_)
.

Definition scholarship_summary_entail_wit_2_1 :=
(
forall (rows: (@list (@list Z))) (count: Z) (records: Z) (highest: Z) (total: Z) (i: Z) (best_amount: Z) (total_amount: Z) (best_index: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval > best_amount)) (PreH2 : (retval = (scholarship (((@Znth Z) (0) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (1) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (2) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (3) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (4) ((Znth i rows inhabitant)) (0)))))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 15850)) (PreH5 : (i < count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 100)) (PreH8 : (((@Zlength (@list Z)) (rows)) = count)) (PreH9 : (0 <= i)) (PreH10 : (i <= count)) (PreH11 : (0 <= best_amount)) (PreH12 : (best_amount <= 15850)) (PreH13 : (0 <= total_amount)) (PreH14 : (total_amount <= (i * 15850 ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10)))) (PreH16 : (i = 0)) (PreH17 : (best_index = 0)) (PreH18 : (best_amount = 0)) (PreH19 : (total_amount = 0)),
  (IntArray2.full records count 5 rows )
  **  ((highest) # Int  |->_)
  **  ((total) # Int  |->_)
|--
  “ (1 <= count) ”
  &&  “ (count <= 100) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= count) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 15850) ”
  &&  “ (0 <= (total_amount + retval )) ”
  &&  “ ((total_amount + retval ) <= ((i + 1 ) * 15850 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10))) ”
  &&  “ (0 < (i + 1 )) ”
  &&  “ (ScholarshipSummary rows (i + 1 ) i retval (total_amount + retval ) ) ”
  &&  (IntArray2.full records count 5 rows )
  **  ((highest) # Int  |->_)
  **  ((total) # Int  |->_)
) \/
(
forall (rows: (@list (@list Z))) (count: Z) (i: Z) (best_amount: Z) (total_amount: Z) (best_index: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval > best_amount)) (PreH2 : (retval = (scholarship (((@Znth Z) (0) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (1) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (2) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (3) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (4) ((Znth i rows inhabitant)) (0)))))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 15850)) (PreH5 : (i < count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 100)) (PreH8 : (((@Zlength (@list Z)) (rows)) = count)) (PreH9 : (0 <= i)) (PreH10 : (i <= count)) (PreH11 : (0 <= best_amount)) (PreH12 : (best_amount <= 15850)) (PreH13 : (0 <= total_amount)) (PreH14 : (total_amount <= (i * 15850 ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10)))) (PreH16 : (i = 0)) (PreH17 : (best_index = 0)) (PreH18 : (best_amount = 0)) (PreH19 : (total_amount = 0)),
  TT && emp 
|--
  “ (ScholarshipSummary rows (0 + 1 ) 0 retval (0 + retval ) ) ”
  &&  emp
).

Definition scholarship_summary_entail_wit_2_1_split_goal_1 :=
forall (rows: (@list (@list Z))) (count: Z) (i: Z) (best_amount: Z) (total_amount: Z) (best_index: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval > best_amount)) (PreH2 : (retval = (scholarship (((@Znth Z) (0) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (1) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (2) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (3) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (4) ((Znth i rows inhabitant)) (0)))))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 15850)) (PreH5 : (i < count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 100)) (PreH8 : (((@Zlength (@list Z)) (rows)) = count)) (PreH9 : (0 <= i)) (PreH10 : (i <= count)) (PreH11 : (0 <= best_amount)) (PreH12 : (best_amount <= 15850)) (PreH13 : (0 <= total_amount)) (PreH14 : (total_amount <= (i * 15850 ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10)))) (PreH16 : (i = 0)) (PreH17 : (best_index = 0)) (PreH18 : (best_amount = 0)) (PreH19 : (total_amount = 0)),
  (ScholarshipSummary rows (0 + 1 ) 0 retval (0 + retval ) )
.

Definition scholarship_summary_entail_wit_2_2 :=
(
forall (rows: (@list (@list Z))) (count: Z) (records: Z) (highest: Z) (total: Z) (i: Z) (best_amount: Z) (total_amount: Z) (best_index: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval > best_amount)) (PreH2 : (retval = (scholarship (((@Znth Z) (0) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (1) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (2) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (3) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (4) ((Znth i rows inhabitant)) (0)))))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 15850)) (PreH5 : (i < count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 100)) (PreH8 : (((@Zlength (@list Z)) (rows)) = count)) (PreH9 : (0 <= i)) (PreH10 : (i <= count)) (PreH11 : (0 <= best_amount)) (PreH12 : (best_amount <= 15850)) (PreH13 : (0 <= total_amount)) (PreH14 : (total_amount <= (i * 15850 ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10)))) (PreH16 : (0 < i)) (PreH17 : (ScholarshipSummary rows i best_index best_amount total_amount )),
  (IntArray2.full records count 5 rows )
  **  ((highest) # Int  |->_)
  **  ((total) # Int  |->_)
|--
  “ (1 <= count) ”
  &&  “ (count <= 100) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= count) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 15850) ”
  &&  “ (0 <= (total_amount + retval )) ”
  &&  “ ((total_amount + retval ) <= ((i + 1 ) * 15850 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10))) ”
  &&  “ (0 < (i + 1 )) ”
  &&  “ (ScholarshipSummary rows (i + 1 ) i retval (total_amount + retval ) ) ”
  &&  (IntArray2.full records count 5 rows )
  **  ((highest) # Int  |->_)
  **  ((total) # Int  |->_)
) \/
(
forall (rows: (@list (@list Z))) (count: Z) (i: Z) (best_amount: Z) (total_amount: Z) (best_index: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval > best_amount)) (PreH2 : (retval = (scholarship (((@Znth Z) (0) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (1) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (2) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (3) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (4) ((Znth i rows inhabitant)) (0)))))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 15850)) (PreH5 : (i < count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 100)) (PreH8 : (((@Zlength (@list Z)) (rows)) = count)) (PreH9 : (0 <= i)) (PreH10 : (i <= count)) (PreH11 : (0 <= best_amount)) (PreH12 : (best_amount <= 15850)) (PreH13 : (0 <= total_amount)) (PreH14 : (total_amount <= (i * 15850 ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10)))) (PreH16 : (0 < i)) (PreH17 : (ScholarshipSummary rows i best_index best_amount total_amount )),
  TT && emp 
|--
  “ (ScholarshipSummary rows (i + 1 ) i retval (total_amount + retval ) ) ”
  &&  emp
).

Definition scholarship_summary_entail_wit_2_2_split_goal_1 :=
forall (rows: (@list (@list Z))) (count: Z) (i: Z) (best_amount: Z) (total_amount: Z) (best_index: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval > best_amount)) (PreH2 : (retval = (scholarship (((@Znth Z) (0) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (1) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (2) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (3) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (4) ((Znth i rows inhabitant)) (0)))))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 15850)) (PreH5 : (i < count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 100)) (PreH8 : (((@Zlength (@list Z)) (rows)) = count)) (PreH9 : (0 <= i)) (PreH10 : (i <= count)) (PreH11 : (0 <= best_amount)) (PreH12 : (best_amount <= 15850)) (PreH13 : (0 <= total_amount)) (PreH14 : (total_amount <= (i * 15850 ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10)))) (PreH16 : (0 < i)) (PreH17 : (ScholarshipSummary rows i best_index best_amount total_amount )),
  (ScholarshipSummary rows (i + 1 ) i retval (total_amount + retval ) )
.

Definition scholarship_summary_entail_wit_2_3 :=
(
forall (rows: (@list (@list Z))) (count: Z) (records: Z) (highest: Z) (total: Z) (i: Z) (best_amount: Z) (total_amount: Z) (best_index: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval <= best_amount)) (PreH2 : (retval = (scholarship (((@Znth Z) (0) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (1) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (2) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (3) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (4) ((Znth i rows inhabitant)) (0)))))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 15850)) (PreH5 : (i < count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 100)) (PreH8 : (((@Zlength (@list Z)) (rows)) = count)) (PreH9 : (0 <= i)) (PreH10 : (i <= count)) (PreH11 : (0 <= best_amount)) (PreH12 : (best_amount <= 15850)) (PreH13 : (0 <= total_amount)) (PreH14 : (total_amount <= (i * 15850 ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10)))) (PreH16 : (i = 0)) (PreH17 : (best_index = 0)) (PreH18 : (best_amount = 0)) (PreH19 : (total_amount = 0)),
  (IntArray2.full records count 5 rows )
  **  ((highest) # Int  |->_)
  **  ((total) # Int  |->_)
|--
  “ (1 <= count) ”
  &&  “ (count <= 100) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= count) ”
  &&  “ (0 <= best_amount) ”
  &&  “ (best_amount <= 15850) ”
  &&  “ (0 <= (total_amount + retval )) ”
  &&  “ ((total_amount + retval ) <= ((i + 1 ) * 15850 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10))) ”
  &&  “ (0 < (i + 1 )) ”
  &&  “ (ScholarshipSummary rows (i + 1 ) best_index best_amount (total_amount + retval ) ) ”
  &&  (IntArray2.full records count 5 rows )
  **  ((highest) # Int  |->_)
  **  ((total) # Int  |->_)
) \/
(
forall (rows: (@list (@list Z))) (count: Z) (i: Z) (best_amount: Z) (total_amount: Z) (best_index: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval <= best_amount)) (PreH2 : (retval = (scholarship (((@Znth Z) (0) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (1) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (2) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (3) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (4) ((Znth i rows inhabitant)) (0)))))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 15850)) (PreH5 : (i < count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 100)) (PreH8 : (((@Zlength (@list Z)) (rows)) = count)) (PreH9 : (0 <= i)) (PreH10 : (i <= count)) (PreH11 : (0 <= best_amount)) (PreH12 : (best_amount <= 15850)) (PreH13 : (0 <= total_amount)) (PreH14 : (total_amount <= (i * 15850 ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10)))) (PreH16 : (i = 0)) (PreH17 : (best_index = 0)) (PreH18 : (best_amount = 0)) (PreH19 : (total_amount = 0)),
  TT && emp 
|--
  “ (ScholarshipSummary rows (0 + 1 ) 0 0 (0 + retval ) ) ”
  &&  emp
).

Definition scholarship_summary_entail_wit_2_3_split_goal_1 :=
forall (rows: (@list (@list Z))) (count: Z) (i: Z) (best_amount: Z) (total_amount: Z) (best_index: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval <= best_amount)) (PreH2 : (retval = (scholarship (((@Znth Z) (0) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (1) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (2) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (3) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (4) ((Znth i rows inhabitant)) (0)))))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 15850)) (PreH5 : (i < count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 100)) (PreH8 : (((@Zlength (@list Z)) (rows)) = count)) (PreH9 : (0 <= i)) (PreH10 : (i <= count)) (PreH11 : (0 <= best_amount)) (PreH12 : (best_amount <= 15850)) (PreH13 : (0 <= total_amount)) (PreH14 : (total_amount <= (i * 15850 ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10)))) (PreH16 : (i = 0)) (PreH17 : (best_index = 0)) (PreH18 : (best_amount = 0)) (PreH19 : (total_amount = 0)),
  (ScholarshipSummary rows (0 + 1 ) 0 0 (0 + retval ) )
.

Definition scholarship_summary_entail_wit_2_4 :=
(
forall (rows: (@list (@list Z))) (count: Z) (records: Z) (highest: Z) (total: Z) (i: Z) (best_amount: Z) (total_amount: Z) (best_index: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval <= best_amount)) (PreH2 : (retval = (scholarship (((@Znth Z) (0) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (1) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (2) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (3) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (4) ((Znth i rows inhabitant)) (0)))))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 15850)) (PreH5 : (i < count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 100)) (PreH8 : (((@Zlength (@list Z)) (rows)) = count)) (PreH9 : (0 <= i)) (PreH10 : (i <= count)) (PreH11 : (0 <= best_amount)) (PreH12 : (best_amount <= 15850)) (PreH13 : (0 <= total_amount)) (PreH14 : (total_amount <= (i * 15850 ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10)))) (PreH16 : (0 < i)) (PreH17 : (ScholarshipSummary rows i best_index best_amount total_amount )),
  (IntArray2.full records count 5 rows )
  **  ((highest) # Int  |->_)
  **  ((total) # Int  |->_)
|--
  “ (1 <= count) ”
  &&  “ (count <= 100) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= count) ”
  &&  “ (0 <= best_amount) ”
  &&  “ (best_amount <= 15850) ”
  &&  “ (0 <= (total_amount + retval )) ”
  &&  “ ((total_amount + retval ) <= ((i + 1 ) * 15850 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10))) ”
  &&  “ (0 < (i + 1 )) ”
  &&  “ (ScholarshipSummary rows (i + 1 ) best_index best_amount (total_amount + retval ) ) ”
  &&  (IntArray2.full records count 5 rows )
  **  ((highest) # Int  |->_)
  **  ((total) # Int  |->_)
) \/
(
forall (rows: (@list (@list Z))) (count: Z) (i: Z) (best_amount: Z) (total_amount: Z) (best_index: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval <= best_amount)) (PreH2 : (retval = (scholarship (((@Znth Z) (0) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (1) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (2) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (3) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (4) ((Znth i rows inhabitant)) (0)))))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 15850)) (PreH5 : (i < count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 100)) (PreH8 : (((@Zlength (@list Z)) (rows)) = count)) (PreH9 : (0 <= i)) (PreH10 : (i <= count)) (PreH11 : (0 <= best_amount)) (PreH12 : (best_amount <= 15850)) (PreH13 : (0 <= total_amount)) (PreH14 : (total_amount <= (i * 15850 ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10)))) (PreH16 : (0 < i)) (PreH17 : (ScholarshipSummary rows i best_index best_amount total_amount )),
  TT && emp 
|--
  “ (ScholarshipSummary rows (i + 1 ) best_index best_amount (total_amount + retval ) ) ”
  &&  emp
).

Definition scholarship_summary_entail_wit_2_4_split_goal_1 :=
forall (rows: (@list (@list Z))) (count: Z) (i: Z) (best_amount: Z) (total_amount: Z) (best_index: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval <= best_amount)) (PreH2 : (retval = (scholarship (((@Znth Z) (0) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (1) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (2) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (3) ((Znth i rows inhabitant)) (0))) (((@Znth Z) (4) ((Znth i rows inhabitant)) (0)))))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 15850)) (PreH5 : (i < count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 100)) (PreH8 : (((@Zlength (@list Z)) (rows)) = count)) (PreH9 : (0 <= i)) (PreH10 : (i <= count)) (PreH11 : (0 <= best_amount)) (PreH12 : (best_amount <= 15850)) (PreH13 : (0 <= total_amount)) (PreH14 : (total_amount <= (i * 15850 ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10)))) (PreH16 : (0 < i)) (PreH17 : (ScholarshipSummary rows i best_index best_amount total_amount )),
  (ScholarshipSummary rows (i + 1 ) best_index best_amount (total_amount + retval ) )
.

Definition scholarship_summary_return_wit_1 :=
(
forall (rows: (@list (@list Z))) (count: Z) (records: Z) (highest: Z) (total: Z) (i: Z) (best_amount: Z) (total_amount: Z) (best_index: Z)  `(Inhabited (@list Z)) (PreH1 : (i >= count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100)) (PreH4 : (((@Zlength (@list Z)) (rows)) = count)) (PreH5 : (0 <= i)) (PreH6 : (i <= count)) (PreH7 : (0 <= best_amount)) (PreH8 : (best_amount <= 15850)) (PreH9 : (0 <= total_amount)) (PreH10 : (total_amount <= (i * 15850 ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10)))) (PreH12 : (0 < i)) (PreH13 : (ScholarshipSummary rows i best_index best_amount total_amount )),
  (IntArray2.full records count 5 rows )
  **  ((highest) # Int  |-> best_amount)
  **  ((total) # Int  |-> total_amount)
|--
  EX (highest_award: Z)  (total_award: Z) ,
  “ (ScholarshipSummary rows count best_index highest_award total_award ) ”
  &&  (IntArray2.full records count 5 rows )
  **  ((highest) # Int  |-> highest_award)
  **  ((total) # Int  |-> total_award)
) \/
(
forall (rows: (@list (@list Z))) (count: Z) (i: Z) (best_amount: Z) (total_amount: Z) (best_index: Z)  `(Inhabited (@list Z)) (PreH1 : (i >= count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100)) (PreH4 : (((@Zlength (@list Z)) (rows)) = count)) (PreH5 : (0 <= i)) (PreH6 : (i <= count)) (PreH7 : (0 <= best_amount)) (PreH8 : (best_amount <= 15850)) (PreH9 : (0 <= total_amount)) (PreH10 : (total_amount <= (i * 15850 ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10)))) (PreH12 : (0 < i)) (PreH13 : (ScholarshipSummary rows i best_index best_amount total_amount )),
  TT && emp 
|--
  “ (ScholarshipSummary rows count best_index best_amount total_amount ) ”
  &&  emp
).

Definition scholarship_summary_return_wit_1_split_goal_1 :=
forall (rows: (@list (@list Z))) (count: Z) (i: Z) (best_amount: Z) (total_amount: Z) (best_index: Z)  `(Inhabited (@list Z)) (PreH1 : (i >= count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100)) (PreH4 : (((@Zlength (@list Z)) (rows)) = count)) (PreH5 : (0 <= i)) (PreH6 : (i <= count)) (PreH7 : (0 <= best_amount)) (PreH8 : (best_amount <= 15850)) (PreH9 : (0 <= total_amount)) (PreH10 : (total_amount <= (i * 15850 ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10)))) (PreH12 : (0 < i)) (PreH13 : (ScholarshipSummary rows i best_index best_amount total_amount )),
  (ScholarshipSummary rows count best_index best_amount total_amount )
.

Definition scholarship_summary_partial_solve_wit_1 :=
forall (rows: (@list (@list Z))) (count: Z) (records: Z) (highest: Z) (total: Z) (i: Z) (best_amount: Z) (total_amount: Z) (best_index: Z)  `(Inhabited (@list Z)) (PreH1 : (i < count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100)) (PreH4 : (((@Zlength (@list Z)) (rows)) = count)) (PreH5 : (0 <= i)) (PreH6 : (i <= count)) (PreH7 : (0 <= best_amount)) (PreH8 : (best_amount <= 15850)) (PreH9 : (0 <= total_amount)) (PreH10 : (total_amount <= (i * 15850 ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10)))) (PreH12 : (i = 0)) (PreH13 : (best_index = 0)) (PreH14 : (best_amount = 0)) (PreH15 : (total_amount = 0)),
  (IntArray2.full records count 5 rows )
  **  ((highest) # Int  |->_)
  **  ((total) # Int  |->_)
|--
  “ (i < count) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 100) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= count) ”
  &&  “ (0 <= best_amount) ”
  &&  “ (best_amount <= 15850) ”
  &&  “ (0 <= total_amount) ”
  &&  “ (total_amount <= (i * 15850 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10))) ”
  &&  “ (i = 0) ”
  &&  “ (best_index = 0) ”
  &&  “ (best_amount = 0) ”
  &&  “ (total_amount = 0) ”
  &&  ((((records + (i * (5 * sizeof(INT)))) + (0 * sizeof(INT)))) # Int  |-> ((@Znth Z) (0) ((Znth i rows inhabitant)) (0)))
  **  (IntArray.missing_i (records + (i * (5 * sizeof(INT)))) 0 0 5 (Znth i rows inhabitant) )
  **  (IntArray2.missing_i records i 0 count 5 rows )
  **  ((highest) # Int  |->_)
  **  ((total) # Int  |->_)
.

Definition scholarship_summary_partial_solve_wit_2 :=
forall (rows: (@list (@list Z))) (count: Z) (records: Z) (highest: Z) (total: Z) (i: Z) (best_amount: Z) (total_amount: Z) (best_index: Z)  `(Inhabited (@list Z)) (PreH1 : (i < count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100)) (PreH4 : (((@Zlength (@list Z)) (rows)) = count)) (PreH5 : (0 <= i)) (PreH6 : (i <= count)) (PreH7 : (0 <= best_amount)) (PreH8 : (best_amount <= 15850)) (PreH9 : (0 <= total_amount)) (PreH10 : (total_amount <= (i * 15850 ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10)))) (PreH12 : (i = 0)) (PreH13 : (best_index = 0)) (PreH14 : (best_amount = 0)) (PreH15 : (total_amount = 0)),
  (IntArray2.full records count 5 rows )
  **  ((highest) # Int  |->_)
  **  ((total) # Int  |->_)
|--
  “ (i < count) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 100) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= count) ”
  &&  “ (0 <= best_amount) ”
  &&  “ (best_amount <= 15850) ”
  &&  “ (0 <= total_amount) ”
  &&  “ (total_amount <= (i * 15850 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10))) ”
  &&  “ (i = 0) ”
  &&  “ (best_index = 0) ”
  &&  “ (best_amount = 0) ”
  &&  “ (total_amount = 0) ”
  &&  ((((records + (i * (5 * sizeof(INT)))) + (1 * sizeof(INT)))) # Int  |-> ((@Znth Z) (1) ((Znth i rows inhabitant)) (0)))
  **  (IntArray.missing_i (records + (i * (5 * sizeof(INT)))) 1 0 5 (Znth i rows inhabitant) )
  **  (IntArray2.missing_i records i 0 count 5 rows )
  **  ((highest) # Int  |->_)
  **  ((total) # Int  |->_)
.

Definition scholarship_summary_partial_solve_wit_3 :=
forall (rows: (@list (@list Z))) (count: Z) (records: Z) (highest: Z) (total: Z) (i: Z) (best_amount: Z) (total_amount: Z) (best_index: Z)  `(Inhabited (@list Z)) (PreH1 : (i < count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100)) (PreH4 : (((@Zlength (@list Z)) (rows)) = count)) (PreH5 : (0 <= i)) (PreH6 : (i <= count)) (PreH7 : (0 <= best_amount)) (PreH8 : (best_amount <= 15850)) (PreH9 : (0 <= total_amount)) (PreH10 : (total_amount <= (i * 15850 ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10)))) (PreH12 : (i = 0)) (PreH13 : (best_index = 0)) (PreH14 : (best_amount = 0)) (PreH15 : (total_amount = 0)),
  (IntArray2.full records count 5 rows )
  **  ((highest) # Int  |->_)
  **  ((total) # Int  |->_)
|--
  “ (i < count) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 100) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= count) ”
  &&  “ (0 <= best_amount) ”
  &&  “ (best_amount <= 15850) ”
  &&  “ (0 <= total_amount) ”
  &&  “ (total_amount <= (i * 15850 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10))) ”
  &&  “ (i = 0) ”
  &&  “ (best_index = 0) ”
  &&  “ (best_amount = 0) ”
  &&  “ (total_amount = 0) ”
  &&  ((((records + (i * (5 * sizeof(INT)))) + (2 * sizeof(INT)))) # Int  |-> ((@Znth Z) (2) ((Znth i rows inhabitant)) (0)))
  **  (IntArray.missing_i (records + (i * (5 * sizeof(INT)))) 2 0 5 (Znth i rows inhabitant) )
  **  (IntArray2.missing_i records i 0 count 5 rows )
  **  ((highest) # Int  |->_)
  **  ((total) # Int  |->_)
.

Definition scholarship_summary_partial_solve_wit_4 :=
forall (rows: (@list (@list Z))) (count: Z) (records: Z) (highest: Z) (total: Z) (i: Z) (best_amount: Z) (total_amount: Z) (best_index: Z)  `(Inhabited (@list Z)) (PreH1 : (i < count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100)) (PreH4 : (((@Zlength (@list Z)) (rows)) = count)) (PreH5 : (0 <= i)) (PreH6 : (i <= count)) (PreH7 : (0 <= best_amount)) (PreH8 : (best_amount <= 15850)) (PreH9 : (0 <= total_amount)) (PreH10 : (total_amount <= (i * 15850 ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10)))) (PreH12 : (i = 0)) (PreH13 : (best_index = 0)) (PreH14 : (best_amount = 0)) (PreH15 : (total_amount = 0)),
  (IntArray2.full records count 5 rows )
  **  ((highest) # Int  |->_)
  **  ((total) # Int  |->_)
|--
  “ (i < count) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 100) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= count) ”
  &&  “ (0 <= best_amount) ”
  &&  “ (best_amount <= 15850) ”
  &&  “ (0 <= total_amount) ”
  &&  “ (total_amount <= (i * 15850 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10))) ”
  &&  “ (i = 0) ”
  &&  “ (best_index = 0) ”
  &&  “ (best_amount = 0) ”
  &&  “ (total_amount = 0) ”
  &&  ((((records + (i * (5 * sizeof(INT)))) + (3 * sizeof(INT)))) # Int  |-> ((@Znth Z) (3) ((Znth i rows inhabitant)) (0)))
  **  (IntArray.missing_i (records + (i * (5 * sizeof(INT)))) 3 0 5 (Znth i rows inhabitant) )
  **  (IntArray2.missing_i records i 0 count 5 rows )
  **  ((highest) # Int  |->_)
  **  ((total) # Int  |->_)
.

Definition scholarship_summary_partial_solve_wit_5 :=
forall (rows: (@list (@list Z))) (count: Z) (records: Z) (highest: Z) (total: Z) (i: Z) (best_amount: Z) (total_amount: Z) (best_index: Z)  `(Inhabited (@list Z)) (PreH1 : (i < count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100)) (PreH4 : (((@Zlength (@list Z)) (rows)) = count)) (PreH5 : (0 <= i)) (PreH6 : (i <= count)) (PreH7 : (0 <= best_amount)) (PreH8 : (best_amount <= 15850)) (PreH9 : (0 <= total_amount)) (PreH10 : (total_amount <= (i * 15850 ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10)))) (PreH12 : (i = 0)) (PreH13 : (best_index = 0)) (PreH14 : (best_amount = 0)) (PreH15 : (total_amount = 0)),
  (IntArray2.full records count 5 rows )
  **  ((highest) # Int  |->_)
  **  ((total) # Int  |->_)
|--
  “ (i < count) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 100) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= count) ”
  &&  “ (0 <= best_amount) ”
  &&  “ (best_amount <= 15850) ”
  &&  “ (0 <= total_amount) ”
  &&  “ (total_amount <= (i * 15850 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10))) ”
  &&  “ (i = 0) ”
  &&  “ (best_index = 0) ”
  &&  “ (best_amount = 0) ”
  &&  “ (total_amount = 0) ”
  &&  ((((records + (i * (5 * sizeof(INT)))) + (4 * sizeof(INT)))) # Int  |-> ((@Znth Z) (4) ((Znth i rows inhabitant)) (0)))
  **  (IntArray.missing_i (records + (i * (5 * sizeof(INT)))) 4 0 5 (Znth i rows inhabitant) )
  **  (IntArray2.missing_i records i 0 count 5 rows )
  **  ((highest) # Int  |->_)
  **  ((total) # Int  |->_)
.

Definition scholarship_summary_partial_solve_wit_6 :=
forall (rows: (@list (@list Z))) (count: Z) (records: Z) (highest: Z) (total: Z) (i: Z) (best_amount: Z) (total_amount: Z) (best_index: Z)  `(Inhabited (@list Z)) (PreH1 : (i < count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100)) (PreH4 : (((@Zlength (@list Z)) (rows)) = count)) (PreH5 : (0 <= i)) (PreH6 : (i <= count)) (PreH7 : (0 <= best_amount)) (PreH8 : (best_amount <= 15850)) (PreH9 : (0 <= total_amount)) (PreH10 : (total_amount <= (i * 15850 ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10)))) (PreH12 : (i = 0)) (PreH13 : (best_index = 0)) (PreH14 : (best_amount = 0)) (PreH15 : (total_amount = 0)),
  (IntArray2.full records count 5 rows )
  **  ((highest) # Int  |->_)
  **  ((total) # Int  |->_)
|--
  “ (0 <= ((@Znth Z) (0) ((Znth i rows inhabitant)) (0))) ”
  &&  “ (((@Znth Z) (0) ((Znth i rows inhabitant)) (0)) <= 100) ”
  &&  “ (0 <= ((@Znth Z) (1) ((Znth i rows inhabitant)) (0))) ”
  &&  “ (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) <= 100) ”
  &&  “ (0 <= ((@Znth Z) (2) ((Znth i rows inhabitant)) (0))) ”
  &&  “ (((@Znth Z) (2) ((Znth i rows inhabitant)) (0)) <= 1) ”
  &&  “ (0 <= ((@Znth Z) (3) ((Znth i rows inhabitant)) (0))) ”
  &&  “ (((@Znth Z) (3) ((Znth i rows inhabitant)) (0)) <= 1) ”
  &&  “ (0 <= ((@Znth Z) (4) ((Znth i rows inhabitant)) (0))) ”
  &&  “ (((@Znth Z) (4) ((Znth i rows inhabitant)) (0)) <= 10) ”
  &&  “ (i < count) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 100) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= count) ”
  &&  “ (0 <= best_amount) ”
  &&  “ (best_amount <= 15850) ”
  &&  “ (0 <= total_amount) ”
  &&  “ (total_amount <= (i * 15850 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10))) ”
  &&  “ (i = 0) ”
  &&  “ (best_index = 0) ”
  &&  “ (best_amount = 0) ”
  &&  “ (total_amount = 0) ”
  &&  (IntArray2.full records count 5 rows )
  **  ((highest) # Int  |->_)
  **  ((total) # Int  |->_)
.

Definition scholarship_summary_partial_solve_wit_7 :=
forall (rows: (@list (@list Z))) (count: Z) (records: Z) (highest: Z) (total: Z) (i: Z) (best_amount: Z) (total_amount: Z) (best_index: Z)  `(Inhabited (@list Z)) (PreH1 : (i < count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100)) (PreH4 : (((@Zlength (@list Z)) (rows)) = count)) (PreH5 : (0 <= i)) (PreH6 : (i <= count)) (PreH7 : (0 <= best_amount)) (PreH8 : (best_amount <= 15850)) (PreH9 : (0 <= total_amount)) (PreH10 : (total_amount <= (i * 15850 ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10)))) (PreH12 : (0 < i)) (PreH13 : (ScholarshipSummary rows i best_index best_amount total_amount )),
  (IntArray2.full records count 5 rows )
  **  ((highest) # Int  |->_)
  **  ((total) # Int  |->_)
|--
  “ (i < count) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 100) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= count) ”
  &&  “ (0 <= best_amount) ”
  &&  “ (best_amount <= 15850) ”
  &&  “ (0 <= total_amount) ”
  &&  “ (total_amount <= (i * 15850 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10))) ”
  &&  “ (0 < i) ”
  &&  “ (ScholarshipSummary rows i best_index best_amount total_amount ) ”
  &&  ((((records + (i * (5 * sizeof(INT)))) + (0 * sizeof(INT)))) # Int  |-> ((@Znth Z) (0) ((Znth i rows inhabitant)) (0)))
  **  (IntArray.missing_i (records + (i * (5 * sizeof(INT)))) 0 0 5 (Znth i rows inhabitant) )
  **  (IntArray2.missing_i records i 0 count 5 rows )
  **  ((highest) # Int  |->_)
  **  ((total) # Int  |->_)
.

Definition scholarship_summary_partial_solve_wit_8 :=
forall (rows: (@list (@list Z))) (count: Z) (records: Z) (highest: Z) (total: Z) (i: Z) (best_amount: Z) (total_amount: Z) (best_index: Z)  `(Inhabited (@list Z)) (PreH1 : (i < count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100)) (PreH4 : (((@Zlength (@list Z)) (rows)) = count)) (PreH5 : (0 <= i)) (PreH6 : (i <= count)) (PreH7 : (0 <= best_amount)) (PreH8 : (best_amount <= 15850)) (PreH9 : (0 <= total_amount)) (PreH10 : (total_amount <= (i * 15850 ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10)))) (PreH12 : (0 < i)) (PreH13 : (ScholarshipSummary rows i best_index best_amount total_amount )),
  (IntArray2.full records count 5 rows )
  **  ((highest) # Int  |->_)
  **  ((total) # Int  |->_)
|--
  “ (i < count) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 100) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= count) ”
  &&  “ (0 <= best_amount) ”
  &&  “ (best_amount <= 15850) ”
  &&  “ (0 <= total_amount) ”
  &&  “ (total_amount <= (i * 15850 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10))) ”
  &&  “ (0 < i) ”
  &&  “ (ScholarshipSummary rows i best_index best_amount total_amount ) ”
  &&  ((((records + (i * (5 * sizeof(INT)))) + (1 * sizeof(INT)))) # Int  |-> ((@Znth Z) (1) ((Znth i rows inhabitant)) (0)))
  **  (IntArray.missing_i (records + (i * (5 * sizeof(INT)))) 1 0 5 (Znth i rows inhabitant) )
  **  (IntArray2.missing_i records i 0 count 5 rows )
  **  ((highest) # Int  |->_)
  **  ((total) # Int  |->_)
.

Definition scholarship_summary_partial_solve_wit_9 :=
forall (rows: (@list (@list Z))) (count: Z) (records: Z) (highest: Z) (total: Z) (i: Z) (best_amount: Z) (total_amount: Z) (best_index: Z)  `(Inhabited (@list Z)) (PreH1 : (i < count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100)) (PreH4 : (((@Zlength (@list Z)) (rows)) = count)) (PreH5 : (0 <= i)) (PreH6 : (i <= count)) (PreH7 : (0 <= best_amount)) (PreH8 : (best_amount <= 15850)) (PreH9 : (0 <= total_amount)) (PreH10 : (total_amount <= (i * 15850 ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10)))) (PreH12 : (0 < i)) (PreH13 : (ScholarshipSummary rows i best_index best_amount total_amount )),
  (IntArray2.full records count 5 rows )
  **  ((highest) # Int  |->_)
  **  ((total) # Int  |->_)
|--
  “ (i < count) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 100) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= count) ”
  &&  “ (0 <= best_amount) ”
  &&  “ (best_amount <= 15850) ”
  &&  “ (0 <= total_amount) ”
  &&  “ (total_amount <= (i * 15850 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10))) ”
  &&  “ (0 < i) ”
  &&  “ (ScholarshipSummary rows i best_index best_amount total_amount ) ”
  &&  ((((records + (i * (5 * sizeof(INT)))) + (2 * sizeof(INT)))) # Int  |-> ((@Znth Z) (2) ((Znth i rows inhabitant)) (0)))
  **  (IntArray.missing_i (records + (i * (5 * sizeof(INT)))) 2 0 5 (Znth i rows inhabitant) )
  **  (IntArray2.missing_i records i 0 count 5 rows )
  **  ((highest) # Int  |->_)
  **  ((total) # Int  |->_)
.

Definition scholarship_summary_partial_solve_wit_10 :=
forall (rows: (@list (@list Z))) (count: Z) (records: Z) (highest: Z) (total: Z) (i: Z) (best_amount: Z) (total_amount: Z) (best_index: Z)  `(Inhabited (@list Z)) (PreH1 : (i < count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100)) (PreH4 : (((@Zlength (@list Z)) (rows)) = count)) (PreH5 : (0 <= i)) (PreH6 : (i <= count)) (PreH7 : (0 <= best_amount)) (PreH8 : (best_amount <= 15850)) (PreH9 : (0 <= total_amount)) (PreH10 : (total_amount <= (i * 15850 ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10)))) (PreH12 : (0 < i)) (PreH13 : (ScholarshipSummary rows i best_index best_amount total_amount )),
  (IntArray2.full records count 5 rows )
  **  ((highest) # Int  |->_)
  **  ((total) # Int  |->_)
|--
  “ (i < count) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 100) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= count) ”
  &&  “ (0 <= best_amount) ”
  &&  “ (best_amount <= 15850) ”
  &&  “ (0 <= total_amount) ”
  &&  “ (total_amount <= (i * 15850 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10))) ”
  &&  “ (0 < i) ”
  &&  “ (ScholarshipSummary rows i best_index best_amount total_amount ) ”
  &&  ((((records + (i * (5 * sizeof(INT)))) + (3 * sizeof(INT)))) # Int  |-> ((@Znth Z) (3) ((Znth i rows inhabitant)) (0)))
  **  (IntArray.missing_i (records + (i * (5 * sizeof(INT)))) 3 0 5 (Znth i rows inhabitant) )
  **  (IntArray2.missing_i records i 0 count 5 rows )
  **  ((highest) # Int  |->_)
  **  ((total) # Int  |->_)
.

Definition scholarship_summary_partial_solve_wit_11 :=
forall (rows: (@list (@list Z))) (count: Z) (records: Z) (highest: Z) (total: Z) (i: Z) (best_amount: Z) (total_amount: Z) (best_index: Z)  `(Inhabited (@list Z)) (PreH1 : (i < count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100)) (PreH4 : (((@Zlength (@list Z)) (rows)) = count)) (PreH5 : (0 <= i)) (PreH6 : (i <= count)) (PreH7 : (0 <= best_amount)) (PreH8 : (best_amount <= 15850)) (PreH9 : (0 <= total_amount)) (PreH10 : (total_amount <= (i * 15850 ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10)))) (PreH12 : (0 < i)) (PreH13 : (ScholarshipSummary rows i best_index best_amount total_amount )),
  (IntArray2.full records count 5 rows )
  **  ((highest) # Int  |->_)
  **  ((total) # Int  |->_)
|--
  “ (i < count) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 100) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= count) ”
  &&  “ (0 <= best_amount) ”
  &&  “ (best_amount <= 15850) ”
  &&  “ (0 <= total_amount) ”
  &&  “ (total_amount <= (i * 15850 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10))) ”
  &&  “ (0 < i) ”
  &&  “ (ScholarshipSummary rows i best_index best_amount total_amount ) ”
  &&  ((((records + (i * (5 * sizeof(INT)))) + (4 * sizeof(INT)))) # Int  |-> ((@Znth Z) (4) ((Znth i rows inhabitant)) (0)))
  **  (IntArray.missing_i (records + (i * (5 * sizeof(INT)))) 4 0 5 (Znth i rows inhabitant) )
  **  (IntArray2.missing_i records i 0 count 5 rows )
  **  ((highest) # Int  |->_)
  **  ((total) # Int  |->_)
.

Definition scholarship_summary_partial_solve_wit_12 :=
forall (rows: (@list (@list Z))) (count: Z) (records: Z) (highest: Z) (total: Z) (i: Z) (best_amount: Z) (total_amount: Z) (best_index: Z)  `(Inhabited (@list Z)) (PreH1 : (i < count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100)) (PreH4 : (((@Zlength (@list Z)) (rows)) = count)) (PreH5 : (0 <= i)) (PreH6 : (i <= count)) (PreH7 : (0 <= best_amount)) (PreH8 : (best_amount <= 15850)) (PreH9 : (0 <= total_amount)) (PreH10 : (total_amount <= (i * 15850 ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10)))) (PreH12 : (0 < i)) (PreH13 : (ScholarshipSummary rows i best_index best_amount total_amount )),
  (IntArray2.full records count 5 rows )
  **  ((highest) # Int  |->_)
  **  ((total) # Int  |->_)
|--
  “ (0 <= ((@Znth Z) (0) ((Znth i rows inhabitant)) (0))) ”
  &&  “ (((@Znth Z) (0) ((Znth i rows inhabitant)) (0)) <= 100) ”
  &&  “ (0 <= ((@Znth Z) (1) ((Znth i rows inhabitant)) (0))) ”
  &&  “ (((@Znth Z) (1) ((Znth i rows inhabitant)) (0)) <= 100) ”
  &&  “ (0 <= ((@Znth Z) (2) ((Znth i rows inhabitant)) (0))) ”
  &&  “ (((@Znth Z) (2) ((Znth i rows inhabitant)) (0)) <= 1) ”
  &&  “ (0 <= ((@Znth Z) (3) ((Znth i rows inhabitant)) (0))) ”
  &&  “ (((@Znth Z) (3) ((Znth i rows inhabitant)) (0)) <= 1) ”
  &&  “ (0 <= ((@Znth Z) (4) ((Znth i rows inhabitant)) (0))) ”
  &&  “ (((@Znth Z) (4) ((Znth i rows inhabitant)) (0)) <= 10) ”
  &&  “ (i < count) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 100) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= count) ”
  &&  “ (0 <= best_amount) ”
  &&  “ (best_amount <= 15850) ”
  &&  “ (0 <= total_amount) ”
  &&  “ (total_amount <= (i * 15850 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10))) ”
  &&  “ (0 < i) ”
  &&  “ (ScholarshipSummary rows i best_index best_amount total_amount ) ”
  &&  (IntArray2.full records count 5 rows )
  **  ((highest) # Int  |->_)
  **  ((total) # Int  |->_)
.

Module Type VC_Correct.

Include array2_Strategy_Correct.

Axiom proof_of_scholarship_amount_safety_wit_1 : scholarship_amount_safety_wit_1.
Axiom proof_of_scholarship_amount_safety_wit_2 : scholarship_amount_safety_wit_2.
Axiom proof_of_scholarship_amount_safety_wit_3 : scholarship_amount_safety_wit_3.
Axiom proof_of_scholarship_amount_safety_wit_4 : scholarship_amount_safety_wit_4.
Axiom proof_of_scholarship_amount_safety_wit_5 : scholarship_amount_safety_wit_5.
Axiom proof_of_scholarship_amount_safety_wit_6 : scholarship_amount_safety_wit_6.
Axiom proof_of_scholarship_amount_safety_wit_7 : scholarship_amount_safety_wit_7.
Axiom proof_of_scholarship_amount_safety_wit_8 : scholarship_amount_safety_wit_8.
Axiom proof_of_scholarship_amount_safety_wit_9 : scholarship_amount_safety_wit_9.
Axiom proof_of_scholarship_amount_safety_wit_10 : scholarship_amount_safety_wit_10.
Axiom proof_of_scholarship_amount_safety_wit_11 : scholarship_amount_safety_wit_11.
Axiom proof_of_scholarship_amount_safety_wit_12 : scholarship_amount_safety_wit_12.
Axiom proof_of_scholarship_amount_safety_wit_13 : scholarship_amount_safety_wit_13.
Axiom proof_of_scholarship_amount_safety_wit_14 : scholarship_amount_safety_wit_14.
Axiom proof_of_scholarship_amount_safety_wit_15 : scholarship_amount_safety_wit_15.
Axiom proof_of_scholarship_amount_safety_wit_16 : scholarship_amount_safety_wit_16.
Axiom proof_of_scholarship_amount_safety_wit_17 : scholarship_amount_safety_wit_17.
Axiom proof_of_scholarship_amount_safety_wit_18 : scholarship_amount_safety_wit_18.
Axiom proof_of_scholarship_amount_safety_wit_19 : scholarship_amount_safety_wit_19.
Axiom proof_of_scholarship_amount_safety_wit_20 : scholarship_amount_safety_wit_20.
Axiom proof_of_scholarship_amount_safety_wit_21 : scholarship_amount_safety_wit_21.
Axiom proof_of_scholarship_amount_safety_wit_22 : scholarship_amount_safety_wit_22.
Axiom proof_of_scholarship_amount_safety_wit_23 : scholarship_amount_safety_wit_23.
Axiom proof_of_scholarship_amount_safety_wit_24 : scholarship_amount_safety_wit_24.
Axiom proof_of_scholarship_amount_safety_wit_25 : scholarship_amount_safety_wit_25.
Axiom proof_of_scholarship_amount_safety_wit_26 : scholarship_amount_safety_wit_26.
Axiom proof_of_scholarship_amount_safety_wit_27 : scholarship_amount_safety_wit_27.
Axiom proof_of_scholarship_amount_safety_wit_28 : scholarship_amount_safety_wit_28.
Axiom proof_of_scholarship_amount_safety_wit_29 : scholarship_amount_safety_wit_29.
Axiom proof_of_scholarship_amount_safety_wit_30 : scholarship_amount_safety_wit_30.
Axiom proof_of_scholarship_amount_safety_wit_31 : scholarship_amount_safety_wit_31.
Axiom proof_of_scholarship_amount_safety_wit_32 : scholarship_amount_safety_wit_32.
Axiom proof_of_scholarship_amount_safety_wit_33 : scholarship_amount_safety_wit_33.
Axiom proof_of_scholarship_amount_safety_wit_34 : scholarship_amount_safety_wit_34.
Axiom proof_of_scholarship_amount_safety_wit_35 : scholarship_amount_safety_wit_35.
Axiom proof_of_scholarship_amount_safety_wit_36 : scholarship_amount_safety_wit_36.
Axiom proof_of_scholarship_amount_safety_wit_37 : scholarship_amount_safety_wit_37.
Axiom proof_of_scholarship_amount_safety_wit_38 : scholarship_amount_safety_wit_38.
Axiom proof_of_scholarship_amount_safety_wit_39 : scholarship_amount_safety_wit_39.
Axiom proof_of_scholarship_amount_safety_wit_40 : scholarship_amount_safety_wit_40.
Axiom proof_of_scholarship_amount_safety_wit_41 : scholarship_amount_safety_wit_41.
Axiom proof_of_scholarship_amount_safety_wit_42 : scholarship_amount_safety_wit_42.
Axiom proof_of_scholarship_amount_safety_wit_43 : scholarship_amount_safety_wit_43.
Axiom proof_of_scholarship_amount_safety_wit_44 : scholarship_amount_safety_wit_44.
Axiom proof_of_scholarship_amount_safety_wit_45 : scholarship_amount_safety_wit_45.
Axiom proof_of_scholarship_amount_safety_wit_46 : scholarship_amount_safety_wit_46.
Axiom proof_of_scholarship_amount_safety_wit_47 : scholarship_amount_safety_wit_47.
Axiom proof_of_scholarship_amount_safety_wit_48 : scholarship_amount_safety_wit_48.
Axiom proof_of_scholarship_amount_safety_wit_49 : scholarship_amount_safety_wit_49.
Axiom proof_of_scholarship_amount_safety_wit_50 : scholarship_amount_safety_wit_50.
Axiom proof_of_scholarship_amount_safety_wit_51 : scholarship_amount_safety_wit_51.
Axiom proof_of_scholarship_amount_safety_wit_52 : scholarship_amount_safety_wit_52.
Axiom proof_of_scholarship_amount_safety_wit_53 : scholarship_amount_safety_wit_53.
Axiom proof_of_scholarship_amount_safety_wit_54 : scholarship_amount_safety_wit_54.
Axiom proof_of_scholarship_amount_safety_wit_55 : scholarship_amount_safety_wit_55.
Axiom proof_of_scholarship_amount_safety_wit_56 : scholarship_amount_safety_wit_56.
Axiom proof_of_scholarship_amount_safety_wit_57 : scholarship_amount_safety_wit_57.
Axiom proof_of_scholarship_amount_safety_wit_58 : scholarship_amount_safety_wit_58.
Axiom proof_of_scholarship_amount_safety_wit_59 : scholarship_amount_safety_wit_59.
Axiom proof_of_scholarship_amount_safety_wit_60 : scholarship_amount_safety_wit_60.
Axiom proof_of_scholarship_amount_safety_wit_61 : scholarship_amount_safety_wit_61.
Axiom proof_of_scholarship_amount_safety_wit_62 : scholarship_amount_safety_wit_62.
Axiom proof_of_scholarship_amount_safety_wit_63 : scholarship_amount_safety_wit_63.
Axiom proof_of_scholarship_amount_safety_wit_64 : scholarship_amount_safety_wit_64.
Axiom proof_of_scholarship_amount_safety_wit_65 : scholarship_amount_safety_wit_65.
Axiom proof_of_scholarship_amount_safety_wit_66 : scholarship_amount_safety_wit_66.
Axiom proof_of_scholarship_amount_safety_wit_67 : scholarship_amount_safety_wit_67.
Axiom proof_of_scholarship_amount_safety_wit_68 : scholarship_amount_safety_wit_68.
Axiom proof_of_scholarship_amount_safety_wit_69 : scholarship_amount_safety_wit_69.
Axiom proof_of_scholarship_amount_safety_wit_70 : scholarship_amount_safety_wit_70.
Axiom proof_of_scholarship_amount_safety_wit_71 : scholarship_amount_safety_wit_71.
Axiom proof_of_scholarship_amount_safety_wit_72 : scholarship_amount_safety_wit_72.
Axiom proof_of_scholarship_amount_safety_wit_73 : scholarship_amount_safety_wit_73.
Axiom proof_of_scholarship_amount_safety_wit_74 : scholarship_amount_safety_wit_74.
Axiom proof_of_scholarship_amount_safety_wit_75 : scholarship_amount_safety_wit_75.
Axiom proof_of_scholarship_amount_safety_wit_76 : scholarship_amount_safety_wit_76.
Axiom proof_of_scholarship_amount_safety_wit_77 : scholarship_amount_safety_wit_77.
Axiom proof_of_scholarship_amount_safety_wit_78 : scholarship_amount_safety_wit_78.
Axiom proof_of_scholarship_amount_safety_wit_79 : scholarship_amount_safety_wit_79.
Axiom proof_of_scholarship_amount_safety_wit_80 : scholarship_amount_safety_wit_80.
Axiom proof_of_scholarship_amount_safety_wit_81 : scholarship_amount_safety_wit_81.
Axiom proof_of_scholarship_amount_safety_wit_82 : scholarship_amount_safety_wit_82.
Axiom proof_of_scholarship_amount_safety_wit_83 : scholarship_amount_safety_wit_83.
Axiom proof_of_scholarship_amount_safety_wit_84 : scholarship_amount_safety_wit_84.
Axiom proof_of_scholarship_amount_safety_wit_85 : scholarship_amount_safety_wit_85.
Axiom proof_of_scholarship_amount_safety_wit_86 : scholarship_amount_safety_wit_86.
Axiom proof_of_scholarship_amount_safety_wit_87 : scholarship_amount_safety_wit_87.
Axiom proof_of_scholarship_amount_safety_wit_88 : scholarship_amount_safety_wit_88.
Axiom proof_of_scholarship_amount_safety_wit_89 : scholarship_amount_safety_wit_89.
Axiom proof_of_scholarship_amount_safety_wit_90 : scholarship_amount_safety_wit_90.
Axiom proof_of_scholarship_amount_safety_wit_91 : scholarship_amount_safety_wit_91.
Axiom proof_of_scholarship_amount_safety_wit_92 : scholarship_amount_safety_wit_92.
Axiom proof_of_scholarship_amount_safety_wit_93 : scholarship_amount_safety_wit_93.
Axiom proof_of_scholarship_amount_safety_wit_94 : scholarship_amount_safety_wit_94.
Axiom proof_of_scholarship_amount_safety_wit_95 : scholarship_amount_safety_wit_95.
Axiom proof_of_scholarship_amount_safety_wit_96 : scholarship_amount_safety_wit_96.
Axiom proof_of_scholarship_amount_safety_wit_97 : scholarship_amount_safety_wit_97.
Axiom proof_of_scholarship_amount_safety_wit_98 : scholarship_amount_safety_wit_98.
Axiom proof_of_scholarship_amount_safety_wit_99 : scholarship_amount_safety_wit_99.
Axiom proof_of_scholarship_amount_safety_wit_100 : scholarship_amount_safety_wit_100.
Axiom proof_of_scholarship_amount_safety_wit_101 : scholarship_amount_safety_wit_101.
Axiom proof_of_scholarship_amount_safety_wit_102 : scholarship_amount_safety_wit_102.
Axiom proof_of_scholarship_amount_safety_wit_103 : scholarship_amount_safety_wit_103.
Axiom proof_of_scholarship_amount_safety_wit_104 : scholarship_amount_safety_wit_104.
Axiom proof_of_scholarship_amount_safety_wit_105 : scholarship_amount_safety_wit_105.
Axiom proof_of_scholarship_amount_safety_wit_106 : scholarship_amount_safety_wit_106.
Axiom proof_of_scholarship_amount_safety_wit_107 : scholarship_amount_safety_wit_107.
Axiom proof_of_scholarship_amount_safety_wit_108 : scholarship_amount_safety_wit_108.
Axiom proof_of_scholarship_amount_safety_wit_109 : scholarship_amount_safety_wit_109.
Axiom proof_of_scholarship_amount_safety_wit_110 : scholarship_amount_safety_wit_110.
Axiom proof_of_scholarship_amount_safety_wit_111 : scholarship_amount_safety_wit_111.
Axiom proof_of_scholarship_amount_safety_wit_112 : scholarship_amount_safety_wit_112.
Axiom proof_of_scholarship_amount_safety_wit_113 : scholarship_amount_safety_wit_113.
Axiom proof_of_scholarship_amount_safety_wit_114 : scholarship_amount_safety_wit_114.
Axiom proof_of_scholarship_amount_safety_wit_115 : scholarship_amount_safety_wit_115.
Axiom proof_of_scholarship_amount_safety_wit_116 : scholarship_amount_safety_wit_116.
Axiom proof_of_scholarship_amount_safety_wit_117 : scholarship_amount_safety_wit_117.
Axiom proof_of_scholarship_amount_safety_wit_118 : scholarship_amount_safety_wit_118.
Axiom proof_of_scholarship_amount_safety_wit_119 : scholarship_amount_safety_wit_119.
Axiom proof_of_scholarship_amount_safety_wit_120 : scholarship_amount_safety_wit_120.
Axiom proof_of_scholarship_amount_safety_wit_121 : scholarship_amount_safety_wit_121.
Axiom proof_of_scholarship_amount_safety_wit_122 : scholarship_amount_safety_wit_122.
Axiom proof_of_scholarship_amount_safety_wit_123 : scholarship_amount_safety_wit_123.
Axiom proof_of_scholarship_amount_safety_wit_124 : scholarship_amount_safety_wit_124.
Axiom proof_of_scholarship_amount_safety_wit_125 : scholarship_amount_safety_wit_125.
Axiom proof_of_scholarship_amount_safety_wit_126 : scholarship_amount_safety_wit_126.
Axiom proof_of_scholarship_amount_safety_wit_127 : scholarship_amount_safety_wit_127.
Axiom proof_of_scholarship_amount_safety_wit_128 : scholarship_amount_safety_wit_128.
Axiom proof_of_scholarship_amount_safety_wit_129 : scholarship_amount_safety_wit_129.
Axiom proof_of_scholarship_amount_safety_wit_130 : scholarship_amount_safety_wit_130.
Axiom proof_of_scholarship_amount_safety_wit_131 : scholarship_amount_safety_wit_131.
Axiom proof_of_scholarship_amount_safety_wit_132 : scholarship_amount_safety_wit_132.
Axiom proof_of_scholarship_amount_safety_wit_133 : scholarship_amount_safety_wit_133.
Axiom proof_of_scholarship_amount_safety_wit_134 : scholarship_amount_safety_wit_134.
Axiom proof_of_scholarship_amount_safety_wit_135 : scholarship_amount_safety_wit_135.
Axiom proof_of_scholarship_amount_safety_wit_136 : scholarship_amount_safety_wit_136.
Axiom proof_of_scholarship_amount_safety_wit_137 : scholarship_amount_safety_wit_137.
Axiom proof_of_scholarship_amount_safety_wit_138 : scholarship_amount_safety_wit_138.
Axiom proof_of_scholarship_amount_safety_wit_139 : scholarship_amount_safety_wit_139.
Axiom proof_of_scholarship_amount_safety_wit_140 : scholarship_amount_safety_wit_140.
Axiom proof_of_scholarship_amount_safety_wit_141 : scholarship_amount_safety_wit_141.
Axiom proof_of_scholarship_amount_safety_wit_142 : scholarship_amount_safety_wit_142.
Axiom proof_of_scholarship_amount_safety_wit_143 : scholarship_amount_safety_wit_143.
Axiom proof_of_scholarship_amount_safety_wit_144 : scholarship_amount_safety_wit_144.
Axiom proof_of_scholarship_amount_safety_wit_145 : scholarship_amount_safety_wit_145.
Axiom proof_of_scholarship_amount_safety_wit_146 : scholarship_amount_safety_wit_146.
Axiom proof_of_scholarship_amount_safety_wit_147 : scholarship_amount_safety_wit_147.
Axiom proof_of_scholarship_amount_return_wit_1 : scholarship_amount_return_wit_1.
Axiom proof_of_scholarship_amount_return_wit_2 : scholarship_amount_return_wit_2.
Axiom proof_of_scholarship_amount_return_wit_3 : scholarship_amount_return_wit_3.
Axiom proof_of_scholarship_amount_return_wit_4 : scholarship_amount_return_wit_4.
Axiom proof_of_scholarship_amount_return_wit_5 : scholarship_amount_return_wit_5.
Axiom proof_of_scholarship_amount_return_wit_6 : scholarship_amount_return_wit_6.
Axiom proof_of_scholarship_amount_return_wit_7 : scholarship_amount_return_wit_7.
Axiom proof_of_scholarship_amount_return_wit_8 : scholarship_amount_return_wit_8.
Axiom proof_of_scholarship_amount_return_wit_9 : scholarship_amount_return_wit_9.
Axiom proof_of_scholarship_amount_return_wit_10 : scholarship_amount_return_wit_10.
Axiom proof_of_scholarship_amount_return_wit_11 : scholarship_amount_return_wit_11.
Axiom proof_of_scholarship_amount_return_wit_12 : scholarship_amount_return_wit_12.
Axiom proof_of_scholarship_amount_return_wit_13 : scholarship_amount_return_wit_13.
Axiom proof_of_scholarship_amount_return_wit_14 : scholarship_amount_return_wit_14.
Axiom proof_of_scholarship_amount_return_wit_15 : scholarship_amount_return_wit_15.
Axiom proof_of_scholarship_amount_return_wit_16 : scholarship_amount_return_wit_16.
Axiom proof_of_scholarship_amount_return_wit_17 : scholarship_amount_return_wit_17.
Axiom proof_of_scholarship_amount_return_wit_18 : scholarship_amount_return_wit_18.
Axiom proof_of_scholarship_amount_return_wit_19 : scholarship_amount_return_wit_19.
Axiom proof_of_scholarship_amount_return_wit_20 : scholarship_amount_return_wit_20.
Axiom proof_of_scholarship_amount_return_wit_21 : scholarship_amount_return_wit_21.
Axiom proof_of_scholarship_amount_return_wit_22 : scholarship_amount_return_wit_22.
Axiom proof_of_scholarship_amount_return_wit_23 : scholarship_amount_return_wit_23.
Axiom proof_of_scholarship_amount_return_wit_24 : scholarship_amount_return_wit_24.
Axiom proof_of_scholarship_amount_return_wit_25 : scholarship_amount_return_wit_25.
Axiom proof_of_scholarship_amount_return_wit_26 : scholarship_amount_return_wit_26.
Axiom proof_of_scholarship_amount_return_wit_27 : scholarship_amount_return_wit_27.
Axiom proof_of_scholarship_amount_return_wit_28 : scholarship_amount_return_wit_28.
Axiom proof_of_scholarship_amount_return_wit_29 : scholarship_amount_return_wit_29.
Axiom proof_of_scholarship_amount_return_wit_30 : scholarship_amount_return_wit_30.
Axiom proof_of_scholarship_amount_return_wit_31 : scholarship_amount_return_wit_31.
Axiom proof_of_scholarship_amount_return_wit_32 : scholarship_amount_return_wit_32.
Axiom proof_of_scholarship_amount_return_wit_33 : scholarship_amount_return_wit_33.
Axiom proof_of_scholarship_summary_safety_wit_1 : scholarship_summary_safety_wit_1.
Axiom proof_of_scholarship_summary_safety_wit_2 : scholarship_summary_safety_wit_2.
Axiom proof_of_scholarship_summary_safety_wit_3 : scholarship_summary_safety_wit_3.
Axiom proof_of_scholarship_summary_safety_wit_4 : scholarship_summary_safety_wit_4.
Axiom proof_of_scholarship_summary_safety_wit_5 : scholarship_summary_safety_wit_5.
Axiom proof_of_scholarship_summary_safety_wit_6 : scholarship_summary_safety_wit_6.
Axiom proof_of_scholarship_summary_safety_wit_7 : scholarship_summary_safety_wit_7.
Axiom proof_of_scholarship_summary_safety_wit_8 : scholarship_summary_safety_wit_8.
Axiom proof_of_scholarship_summary_safety_wit_9 : scholarship_summary_safety_wit_9.
Axiom proof_of_scholarship_summary_safety_wit_10 : scholarship_summary_safety_wit_10.
Axiom proof_of_scholarship_summary_safety_wit_11 : scholarship_summary_safety_wit_11.
Axiom proof_of_scholarship_summary_safety_wit_12 : scholarship_summary_safety_wit_12.
Axiom proof_of_scholarship_summary_safety_wit_13 : scholarship_summary_safety_wit_13.
Axiom proof_of_scholarship_summary_safety_wit_14 : scholarship_summary_safety_wit_14.
Axiom proof_of_scholarship_summary_safety_wit_15 : scholarship_summary_safety_wit_15.
Axiom proof_of_scholarship_summary_safety_wit_16 : scholarship_summary_safety_wit_16.
Axiom proof_of_scholarship_summary_safety_wit_17 : scholarship_summary_safety_wit_17.
Axiom proof_of_scholarship_summary_safety_wit_18 : scholarship_summary_safety_wit_18.
Axiom proof_of_scholarship_summary_safety_wit_19 : scholarship_summary_safety_wit_19.
Axiom proof_of_scholarship_summary_safety_wit_20 : scholarship_summary_safety_wit_20.
Axiom proof_of_scholarship_summary_safety_wit_21 : scholarship_summary_safety_wit_21.
Axiom proof_of_scholarship_summary_safety_wit_22 : scholarship_summary_safety_wit_22.
Axiom proof_of_scholarship_summary_safety_wit_23 : scholarship_summary_safety_wit_23.
Axiom proof_of_scholarship_summary_safety_wit_24 : scholarship_summary_safety_wit_24.
Axiom proof_of_scholarship_summary_safety_wit_25 : scholarship_summary_safety_wit_25.
Axiom proof_of_scholarship_summary_safety_wit_26 : scholarship_summary_safety_wit_26.
Axiom proof_of_scholarship_summary_safety_wit_27 : scholarship_summary_safety_wit_27.
Axiom proof_of_scholarship_summary_entail_wit_1 : scholarship_summary_entail_wit_1.
Axiom proof_of_scholarship_summary_entail_wit_2_1 : scholarship_summary_entail_wit_2_1.
Axiom proof_of_scholarship_summary_entail_wit_2_2 : scholarship_summary_entail_wit_2_2.
Axiom proof_of_scholarship_summary_entail_wit_2_3 : scholarship_summary_entail_wit_2_3.
Axiom proof_of_scholarship_summary_entail_wit_2_4 : scholarship_summary_entail_wit_2_4.
Axiom proof_of_scholarship_summary_return_wit_1 : scholarship_summary_return_wit_1.
Axiom proof_of_scholarship_summary_partial_solve_wit_1 : scholarship_summary_partial_solve_wit_1.
Axiom proof_of_scholarship_summary_partial_solve_wit_2 : scholarship_summary_partial_solve_wit_2.
Axiom proof_of_scholarship_summary_partial_solve_wit_3 : scholarship_summary_partial_solve_wit_3.
Axiom proof_of_scholarship_summary_partial_solve_wit_4 : scholarship_summary_partial_solve_wit_4.
Axiom proof_of_scholarship_summary_partial_solve_wit_5 : scholarship_summary_partial_solve_wit_5.
Axiom proof_of_scholarship_summary_partial_solve_wit_6 : scholarship_summary_partial_solve_wit_6.
Axiom proof_of_scholarship_summary_partial_solve_wit_7 : scholarship_summary_partial_solve_wit_7.
Axiom proof_of_scholarship_summary_partial_solve_wit_8 : scholarship_summary_partial_solve_wit_8.
Axiom proof_of_scholarship_summary_partial_solve_wit_9 : scholarship_summary_partial_solve_wit_9.
Axiom proof_of_scholarship_summary_partial_solve_wit_10 : scholarship_summary_partial_solve_wit_10.
Axiom proof_of_scholarship_summary_partial_solve_wit_11 : scholarship_summary_partial_solve_wit_11.
Axiom proof_of_scholarship_summary_partial_solve_wit_12 : scholarship_summary_partial_solve_wit_12.

End VC_Correct.
